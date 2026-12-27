import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s41413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 8707863110767084290118) (lf 57349)) (node (lf 88253503491431971867082756) (lf 6862972507520915324956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 10737836064) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 720652912099065868) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 113811198697607) (lf 3260747) (lf 113811198697607) (lf 113811198697607)) (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 1112510067527876678) (lf 5167947789) (lf 5167947789)) (node (lf 9150634525732254580904) (lf 8117306060842591354894) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10330573028832560988180) (lf 3441023) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105564995961000) (lf 7896161321232462676012) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553853078) (lf 130851816718356) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 999880487445594132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18144022454287) (lf 15301959780) (lf 18144022454287) (lf 18144022454287)) (node (lf 3959857181) (lf 8265042170506912530496) (lf 3959857181) (lf 3959857181)) (node (lf 9298167940976811278492) (lf 140750776959046) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180253) (lf 9445732852826087604256) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204359) (lf 3162395) (lf 1044957166320730192) (lf 1204359)) (node (lf 99517413499013) (lf 7379535384781250838556) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 655411) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 999876089398984716) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 3020201997) (lf 9372080983420424912926) (lf 3020201997) (lf 3020201997)) (node (lf 7449862223) (lf 1112516666208354398) (lf 7449862223) (lf 7449862223)) (node (lf 13429788191944845590604) (lf 1152999578522910734) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10404369013426501148690) (lf 900805696709787676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098977826827436180) (lf 9298276000423524368428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769369) (lf 96767761055776) (lf 66526963769369) (lf 66526963769369)) (node (lf 16443416757) (lf 792718201376342042) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076311) (lf 7379508360984463310872) (lf 122606218076311) (lf 122606218076311)) (node (lf 11658900736126495391772) (lf 123158724870216) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 123710025097375) (lf 129757136912476) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358985951) (lf 891809487940780080) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 109961632350236) (lf 11342766215) (lf 11342766215)) (node (lf 1900745) (lf 16577839214) (lf 1900745) (lf 1900745)) (node (lf 128108608413863) (lf 999876089399148556) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83418980840616371454885892) (lf 3457383) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719375) (lf 9298167911833444024360) (lf 3288719375) (lf 3288719375)) (node (lf 6107603027) (lf 122055186694156) (lf 6107603027) (lf 6107603027)) (node (lf 9298226494919463764140) (lf 1062927584633487374) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15944730714125) (lf 900827139132686376) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 9298023803242437673012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 120957285662756) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 1071941381092147226) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362346527) (lf 9150548914451132366872) (lf 4362346527) (lf 4362346527)) (node (lf 17114325167) (lf 9150593983432754987092) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329689) (lf 7305550241306580729868) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023808609) (lf 1071953475720118320) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1171595) (lf 3440961) (lf 1171595) (lf 1171595)) (node (lf 128104447402149) (lf 9371954881531346681884) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794255) (lf 98416223453204) (lf 1794255) (lf 1794255)) (node (lf 66527500738601) (lf 8117234003248553295886) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 1071961176731410574) (lf 7379535393577343860780) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 127552879132686) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372022478413690945710) (lf 6493992585651732906004) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397525) (lf 1008916277022687304) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 7822320309438543102010) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983244) (lf 13288128580) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816747) (lf 891800692518862880) (lf 17114816747) (lf 17114816747))) (node (node (lf 864779649745649816) (lf 8412471988117571960860) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869299194036617376) (lf 138555109113976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106390194929469984315408416) (lf 8559955859918876213260) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 141304224751809) (lf 1044956066809086020) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 9445795924111591833670) (lf 155655)) (node (lf 95119098552483) (lf 95667980976156) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 11006271524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 8781370831999322030092) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 927837191354310794) (lf 3211601) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7315267629) (lf 7379535385880762466334) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 12013207632) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 7305703364793423233038) (lf 7449976939) (lf 7449976939))) (node (node (lf 828750302635278484) (lf 3309953) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1532083) (lf 8265105209906579554348) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 96767358402586) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566549) (lf 1153002877057892372) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 16912572540) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389091357) (lf 123158187999296) (lf 8389091357) (lf 8389091357)) (node (lf 69825498701915) (lf 15570108496) (lf 69825498701915) (lf 69825498701915)) (node (lf 139104664527069) (lf 8781442902787499622436) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3293467) (lf 1062977062656868432) (lf 1335435)) (node (lf 6641602578041397330052) (lf 102265050841116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852103) (lf 1466456) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 8191246158425383026700) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10403094675) (lf 3293533) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 9297933724652820332584) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1153057309863182440) (lf 16040714439) (lf 16040714439)) (node (lf 110016824868412175078228012) (lf 8191246159524894654478) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 102814874558611) (lf 963877533110681628) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 109962840309806) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 10738139168) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 8560081968405024210970) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 9298023787849274884120) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 8486529204579442917448) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 129757271130206) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 1044931877553078320) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 8412670146501176623132) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 1112477078286237708) (lf 745551) (lf 745551)) (node (lf 9076870068535266394278) (lf 8560280119092047478796) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 140746884644876) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538450182222) (lf 9445723835731228196878) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51129237069837) (lf 810742495423397932) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825541145) (lf 8265042163909842763828) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 130852890460196) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 8191345245313766752282) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6510092321) (lf 7895918118056491204636) (lf 6510092321) (lf 6510092321)) (node (lf 4362477601) (lf 9298185957018279116896) (lf 4362477601) (lf 4362477601)) (node (lf 70925010329633) (lf 8190993956846249820172) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 8781650074967428808752) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9887797121271134789636) (lf 3227973) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 128105521160357) (lf 9298185919634883772444) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925315) (lf 135800021516314) (lf 1925315) (lf 1925315)) (node (lf 13282128667113555558440) (lf 693632413309550606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 3288719405) (lf 7379562415175108132908) (lf 3288719405) (lf 3288719405)) (node (lf 134154714497172) (lf 84672327663636) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007267) (lf 8117360107336654782484) (lf 2007267) (lf 2007267))) (node (node (lf 121506572230805) (lf 13423370312) (lf 121506572230805) (lf 121506572230805)) (node (lf 1007675) (lf 9298059835337991585850) (lf 1007675) (lf 1007675)) (node (lf 105181121531399715324264476) (lf 14898937924) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16846119099) (lf 8781541979780278698016) (lf 16846119099) (lf 16846119099))) (node (node (lf 1008911880453062808) (lf 9297915703657241051164) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 16577036300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345474209) (lf 5903651734897633214476) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564759124410560) (lf 999907975236288582) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 129749620555856) (lf 548899)) (node (lf 125905692565667) (lf 7084360458003596869660) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520135) (lf 12013928496) (lf 127007083520135) (lf 127007083520135)) (node (lf 59930162274341) (lf 9445471633052583362572) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5435940877) (lf 3342673) (lf 5435940877) (lf 5435940877)) (node (lf 368653) (lf 8265006123018195828766) (lf 368653) (lf 368653)) (node (lf 1695823) (lf 127555362160720) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 8560081961807954444302) (lf 15906726115) (lf 15906726115))) (node (node (lf 101165808427158) (lf 756690508633669660) (lf 101165808427158) (lf 101165808427158)) (node (lf 3557072917) (lf 9150593961442522431532) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882121) (lf 10335485978) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 8781650059574266019860) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014166282395) (lf 7379400274593406222360) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362444829) (lf 138551351017536) (lf 4362444829) (lf 4362444829)) (node (lf 69825364451415) (lf 14764703832) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054703836) (lf 90165859713060) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 1153052355081388112) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7379562406379015110684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 16577691740) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365639) (lf 9445624755439914237964) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7748434236364146507923) (lf 3244383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96768634421388) (lf 7379535391378320605224) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714383) (lf 87970325725196) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590605) (lf 999877188910710798) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8043618172539944263818) (lf 10470121500) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564851) (lf 7379535397975390371892) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 129753110380576) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 999883785980379162) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104918) (lf 8412616101106624823320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 126457259802696) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918370892693662) (lf 130857453863016) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106302) (lf 8560181059691454447664) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 8265105201110486532124) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1112510063635562508) (lf 876635) (lf 876635)) (node (lf 1908841) (lf 8781650055176219508748) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015240155279) (lf 6862999537914772619308) (lf 105015240155279) (lf 105015240155279)) (node (lf 1744981) (lf 90169483231246) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 6493947549655459119124) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129505521685) (lf 1008900880973979692) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 9298167918430513791028) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057755) (lf 11811815472) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 6493992592248802672672) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954589) (lf 9150296715071022415900) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 139653010145376) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010313297) (lf 5682263784414951669772) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421270592) (lf 120952453726276) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 918828891447050372) (lf 3162439) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1044936280432255142) (lf 136349911810076) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634058124478226382986) (lf 1071955127940530202) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835915977) (lf 6051252710184853962766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671546503) (lf 3506553) (lf 10671546503) (lf 10671546503)) (node (lf 4362477609) (lf 9298023798844391161900) (lf 4362477609) (lf 4362477609)) (node (lf 52232775721031) (lf 9932668948) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 81369229721620) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682637) (lf 1117009265149542484) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451705688242) (lf 9298167921729048674362) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103322218709) (lf 17180917828) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 1044923081460154400) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 811043) (lf 7084324429206577840156) (lf 811043) (lf 811043)) (node (lf 1630403) (lf 16577052686) (lf 1630403) (lf 1630403)) (node (lf 140752589668512) (lf 8117261023746805940236) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157563659344150720) (lf 1153030364848586822) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1044956066809086032) (lf 1204357)) (node (lf 125905692598437) (lf 8412526031313100505116) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 974916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681061) (lf 8707655913298387664908) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 3288604685) (lf 3408215) (lf 3288604685) (lf 3288604685)) (node (lf 59926672416805) (lf 9298167906335885885470) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465167) (lf 135804584968280) (lf 5436465167) (lf 5436465167)) (node (lf 1126030764565946594) (lf 999877188910612494) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10404224882845128286226) (lf 878297595318222876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 126455380754476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287332377) (lf 129752707727386) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549845) (lf 8117288053041151606810) (lf 16980549845) (lf 16980549845))) (node (node (lf 105014166282383) (lf 7822194189957278826520) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389042221) (lf 9298113886230101524552) (lf 8389042221) (lf 8389042221)) (node (lf 105785658228184424664121374) (lf 15972810840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 1071946878650286116) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1153043558988234840) (lf 4630618117)) (node (lf 2751782919) (lf 9371810766343270563868) (lf 2751782919) (lf 2751782919)) (node (lf 1646790) (lf 16577790056) (lf 1646790) (lf 1646790)) (node (lf 131407277777123) (lf 1062926485121794060) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 129753983254668) (lf 8486403086197690269736) (lf 129753983254668) (lf 129753983254668)) (node (lf 6510223439) (lf 108861046964236) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413930598604) (lf 1152999578523009038) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 18143888236565) (lf 1134992877333479452) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564823) (lf 102266661453876) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 11006410788) (lf 14967087323) (lf 14967087323)) (node (lf 113643749955258445950943320) (lf 990876586591518746) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1318945) (lf 8265096191712208519192) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 139651399532616) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051153) (lf 140753461313646) (lf 53332690051153) (lf 53332690051153)) (node (lf 2105473) (lf 1044931877553176624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3277117) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 8412724189696705167388) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794253) (lf 1153057303689166860) (lf 1794253) (lf 1794253)) (node (lf 66527500755017) (lf 5682263785514463297550) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7822230220957885309074) (lf 3309935) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131404458745999) (lf 8264952087519248678956) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 9530114062) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144045712696983726) (lf 6493974571253223391252) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 900827140340645946) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 7379562422871689527354) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 127555160834096) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 792721501253402656) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893785) (lf 6862945485923151052828) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 666609716033650700) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002305) (lf 130849266335812) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 3154370575) (lf 3293511) (lf 3154370575) (lf 3154370575)) (node (lf 1342104577880981538) (lf 9372062967922403770396) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7315529805) (lf 16576544836) (lf 7315529805) (lf 7315529805)) (node (lf 128108474212521) (lf 720654011610693646) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 8265042159511796252716) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 120956211920916) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 891794095449096212) (lf 2056371) (lf 2056371))) (node (node (lf 990879889489084556) (lf 15033983072) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362559533) (lf 126456320278586) (lf 4362559533) (lf 4362559533)) (node (lf 139103053652125) (lf 122059079008326) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389501021) (lf 999887084515426336) (lf 8389501021) (lf 8389501021))) (node (node (lf 1017911383462019235) (lf 8412490002516081475612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681115943860034904130) (lf 10335182874) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 6051252709085342334988) (lf 15772475619) (lf 15772475619)) (node (lf 3318163) (lf 8707854103567829532742) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8781650087062056714310) (lf 155653)) (node (lf 88255274378863047984037892) (lf 7822203199355556839452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 12013797408) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520133) (lf 8117288045344570212364) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 783713206178758790) (lf 3293515) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288703013) (lf 7895981169550786134046) (lf 3288703013) (lf 3288703013)) (node (lf 7315628109) (lf 1112516664597741638) (lf 7315628109) (lf 7315628109)) (node (lf 1117020816129196200) (lf 8560027918612425900046) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10330573028833030774806) (lf 3506559) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 105564995944616) (lf 8265096202707324796972) (lf 105564995944616) (lf 105564995944616)) (node (lf 9076798001593970114710) (lf 140747421515796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 1044916484390387732) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165851) (lf 15302418532) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389091381) (lf 109964048269376) (lf 8389091381) (lf 8389091381)) (node (lf 9298154428528259072156) (lf 720976) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719085) (lf 792723698934480932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1062971565098647632) (lf 1335431)) (node (lf 125906229502117) (lf 7822257242551085383708) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 1466448) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008067021611234) (lf 1044912086343778316) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1812111379) (lf 3195229) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 6862963506918730334248) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 1112518865902731368) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 891790796914212878) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87421711769747) (lf 900827138327379996) (lf 87421711769747) (lf 87421711769747)) (node (lf 466983) (lf 9372062976718496792620) (lf 466983) (lf 466983)) (node (lf 66526426767385) (lf 10737975328) (lf 66526426767385) (lf 66526426767385)) (node (lf 9298276040562678857908) (lf 792718202181648410) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 7379535382582227583000) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126495326236) (lf 9150593976835685220424) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 140202699612375) (lf 130856648556636) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 96762392510512) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 9150485866255372320796) (lf 15503532199) (lf 15503532199)) (node (lf 647245) (lf 17181335680) (lf 647245) (lf 647245)) (node (lf 131407143526599) (lf 1044912086343942156) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840616371656237060) (lf 3309929) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449485359) (lf 8486529186987256873000) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 127552744914956) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413527748780) (lf 1152999578523074574) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1946378261) (lf 954855489308098600) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 9371810779537410097204) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 122056797306916) (lf 16846151899) (lf 16846151899)) (node (lf 136905641238713) (lf 1153006175592775706) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6509830175) (lf 9150593950447406153752) (lf 6509830175) (lf 6509830175)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018337) (lf 639588118269378572) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023808577) (lf 8191345257408394657840) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1269899) (lf 3547567) (lf 1269899) (lf 1269899)) (node (lf 128104984289447) (lf 8486529180390187106332) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925327) (lf 135800021352474) (lf 1925327) (lf 1925327)) (node (lf 57731139051561) (lf 8191020979543525720078) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1677910023) (lf 3424627) (lf 1677910023) (lf 1677910023)) (node (lf 8781505959783715618958) (lf 8264979109117012951084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 129751902421006) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 738671708118220820) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 1026930679290298440) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 7896107285733515526202) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105180088500219139439820828) (lf 655428) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17114816731) (lf 891800693055733792) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008894837821505688) (lf 8486258964412544385052) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231119024) (lf 139654620758136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490653) (lf 8707529812508821061644) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224555201) (lf 1071978764487606340) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 120952453791824) (lf 286727)) (node (lf 99517145063587) (lf 9150368772665060474908) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486189767) (lf 12013830180) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971941) (lf 9445453618654073847820) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 368677) (lf 102265185058846) (lf 368677) (lf 368677)) (node (lf 14832738445) (lf 16576610384) (lf 14832738445) (lf 14832738445)) (node (lf 893035) (lf 792711605111881742) (lf 893035) (lf 893035))) (node (node (lf 87971199107220) (lf 900803497686532120) (lf 87971199107220) (lf 87971199107220)) (node (lf 1466531) (lf 9150548925446248644652) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 10335322138) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564565) (lf 8191345242015231868948) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572064459407374) (lf 17046790270) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362510381) (lf 9298167925027583557696) (lf 4362510381) (lf 4362510381)) (node (lf 69825498701911) (lf 15838576720) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606975724) (lf 90165322743844) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3326235) (lf 1153049056546455632) (lf 1597579)) (node (lf 8412526040113757855906) (lf 9150422815860589019164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874311) (lf 14764703795) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 8560181039900245147660) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577765) (lf 6862972514117985091624) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893165199) (lf 78074720927756) (lf 13893165199) (lf 13893165199)) (node (lf 13429788191944442740780) (lf 8707754993589701623822) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 102815008776339) (lf 1008892087766876188) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 8265096203806836424750) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 120957017227296) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 8781442897289941483546) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 7822320290746845429784) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 125357748158536) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 130856782774366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824383) (lf 1071953475719954480) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543626759) (lf 3326251) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 116558702215196) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 1112485874379390988) (lf 876623) (lf 876623)) (node (lf 9076843046387410583718) (lf 8781641047976964751372) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136283283) (lf 3260781) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468943) (lf 9150620980841263448104) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 81373390077966) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 8781650056275731136526) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6241361947) (lf 837764098019508268) (lf 6241361947) (lf 6241361947)) (node (lf 8120639529) (lf 109963242962996) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 140748495257636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 8707854079378573721626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87046201075363972919820312) (lf 8264852999531353325596) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8657575985) (lf 9298194964217533874272) (lf 8657575985) (lf 8657575985)) (node (lf 53332555800657) (lf 8559928838321111941132) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889394241) (lf 108857020432452) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 95118293049477) (lf 3260741) (lf 95118293049477) (lf 95118293049477)) (node (lf 128105521225897) (lf 9371972895929856196636) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925339) (lf 1112510064575086618) (lf 1925339) (lf 1925339)) (node (lf 136904835916005) (lf 693632413846421518) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 8265006130714777223212) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269653364884) (lf 87970862596116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 8191147083631627206676) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230797) (lf 1117002668079775816) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341787) (lf 116560715481146) (lf 4228341787) (lf 4228341787)) (node (lf 123709890978005) (lf 15570108484) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 87966836457504) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1335331) (lf 6420241642551826022428) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 9529876494) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 140752589668572) (lf 6493947545257412608012) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482770506747171569856) (lf 1044943972181082182) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 130849266401360) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 7379508363183486566428) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 16577331248) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328208785445) (lf 7305703363693911605260) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3288604687) (lf 3391829) (lf 3288604687) (lf 3288604687)) (node (lf 892973) (lf 9298023791147809767454) (lf 892973) (lf 892973)) (node (lf 5436465223) (lf 135805256138832) (lf 5436465223) (lf 5436465223)) (node (lf 16846266603) (lf 78070694838286) (lf 16846266603) (lf 16846266603))) (node (node (lf 101165808427156) (lf 878294296783290396) (lf 101165808427156) (lf 101165808427156)) (node (lf 101716973625493) (lf 9298167914032467279916) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 120956614574106) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114389) (lf 9445732846229017837588) (lf 16712114389) (lf 16712114389))) (node (node (lf 122606352326811) (lf 7822122132363240767512) (lf 122606352326811) (lf 122606352326811)) (node (lf 8389140525) (lf 139650862661696) (lf 8389140525) (lf 8389140525)) (node (lf 69825364418591) (lf 14898937944) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609204256988) (lf 990882084149657636) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1089541) (lf 3178789) (lf 999920069864292440) (lf 1089541)) (node (lf 8412526040113757855876) (lf 7896071240443822080028) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57730333745221) (lf 14899634270) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 990868890010124300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 129754184655012) (lf 102265856147496) (lf 129754184655012) (lf 129754184655012)) (node (lf 1071978770998018190) (lf 90169349013516) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104127590573) (lf 1044913185855504398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8043618171440365453450) (lf 13087506460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466535) (lf 7822257255745224917044) (lf 1466535) (lf 1466535)) (node (lf 6107586587) (lf 130852622024736) (lf 6107586587) (lf 6107586587)) (node (lf 2023639) (lf 891797393983979546) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104910) (lf 9150485864056349065240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 9371950412022486253726) (lf 140753058660456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099733975230) (lf 96762929479728) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3178813) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 117658213859356) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175328519692063703106) (lf 1112511163147206668) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66527500755045) (lf 9445732841830971326476) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 7084360466799689891884) (lf 131404458762415) (lf 131404458762415)) (node (lf 46734814781461) (lf 96766553096206) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773485231) (lf 693635711844433940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214830093) (lf 11543273516) (lf 2214830093) (lf 2214830093)) (node (lf 12416622745) (lf 9371954894725486215220) (lf 12416622745) (lf 12416622745)) (node (lf 53332555816989) (lf 11811881008) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 738678305187987488) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910169) (lf 9297870667660967264284) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 9298276029010826690656) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332555735073) (lf 5903624713299868942348) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680481138641207360) (lf 122052099571780) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 918828892453707914) (lf 3211591) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1044936280432255140) (lf 138548935098396) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 1112519960179884058) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 6493974567954688507918) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 9371810775139363586092) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151126) (lf 108861583835156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 81369766592532) (lf 2023603) (lf 2023603))) (node (node (lf 121506572181645) (lf 1135023663659057236) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004372998078618) (lf 9371954898024021098554) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 13288210502) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067565) (lf 1062937480238071840) (lf 8658067565) (lf 8658067565))) (node (node (lf 11208532131) (lf 7379472334386467536924) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 9932529684) (lf 1728707) (lf 1728707)) (node (lf 140752589652128) (lf 8191048000041778364428) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162371) (lf 999907975236354118) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 1062970465587003472) (lf 1335429)) (node (lf 99517145063557) (lf 9297969746852769595420) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 2023492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134706081112293) (lf 8781442889593360089100) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 5436088333) (lf 3211609) (lf 5436088333) (lf 5436088333)) (node (lf 3288702989) (lf 9371954882630858309662) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 135805256138840) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 1044913185855406094) (lf 1941613) (lf 1941613))) (node (node (lf 10404368998033204142098) (lf 837755301926486044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1098979476296319140) (lf 136350985551916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865689) (lf 130852219371546) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 8560009910810986151962) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326799) (lf 7895981166252251250712) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389042205) (lf 8265105225299742343240) (lf 8389042205) (lf 8389042205)) (node (lf 105785658228184424395685918) (lf 17180917848) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634747998) (lf 8191345250811324891172) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 8781650099156684619868) (lf 2483200005)) (node (lf 6912548903) (lf 7822320292945868685340) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 15839158380) (lf 15570903238) (lf 15570903238)) (node (lf 128108608643271) (lf 1071933684510752780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 9395896332) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413930598572) (lf 990869989521817614) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 18143888236557) (lf 1135014318951071772) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 9297996781644673400884) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 108862657576996) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 999883785980477466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214846489) (lf 9150539907251877609496) (lf 2214846489) (lf 2214846489)) (node (lf 12819325087) (lf 8265105231896812109908) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329693) (lf 5460875833932270125068) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 1071953475720052784) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786848227366) (lf 123155772080156) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925325) (lf 98415820800014) (lf 1925325) (lf 1925325)) (node (lf 66527500754985) (lf 6493920524759159963662) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 855780697969049742) (lf 98967589650476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995510293) (lf 9530179598) (lf 51132995510293) (lf 51132995510293)) (node (lf 1076488969238724782) (lf 720657309608706068) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129237020685) (lf 1135009370007896122) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 129754184122416) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 8781442900588476366880) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938201) (lf 7379454319987958022172) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 9298276031209849946212) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010280481) (lf 666609716570521612) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358969569) (lf 140746078945348) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 5301854223) (lf 3162443) (lf 5301854223) (lf 5301854223)) (node (lf 1342130966160048162) (lf 9372080982320913285148) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436448781) (lf 135804450734148) (lf 5436448781) (lf 5436448781)) (node (lf 1117020816129425608) (lf 8781370833098833657870) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 48930482233367) (lf 3416479) (lf 48930482233367) (lf 48930482233367)) (node (lf 864788446912544936) (lf 8486403088396713525292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 122055723565076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 990878240020267148) (lf 1117015862219309152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362559517) (lf 136351925076026) (lf 4362559517) (lf 4362559517)) (node (lf 9298167940976811344076) (lf 127556637229126) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792889672658419804) (lf 8191345248612301635616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 12013748250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 6493974566855176880140) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 8781641079862801956934) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 9445777909713082318918) (lf 286725)) (node (lf 88255274414894044026257412) (lf 8264925057125391384604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 10738393120) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930162520101) (lf 8560009903114404757516) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 927828394254614662) (lf 3342667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401453) (lf 8264916051025648255006) (lf 401453) (lf 401453)) (node (lf 6241755149) (lf 1062958375723958342) (lf 6241755149) (lf 6241755149)) (node (lf 1117020815994978472) (lf 8707601871202370748430) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 88520954929301) (lf 3178881) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 9150539918246993887276) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 87971265249306) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 1062930883168305172) (lf 8121131093) (lf 8121131093))) (node (node (lf 52229017165839) (lf 1117018065000661092) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959791645) (lf 9150485886046581620800) (lf 3959791645) (lf 3959791645)) (node (lf 9298167940976408625308) (lf 14764703824) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224719069) (lf 792723699739787300) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597575) (lf 3244315) (lf 1071978764487606352) (lf 1597575)) (node (lf 125905692565637) (lf 8264979100320919928860) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 974928) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062977070778040484) (lf 891789697402585100) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5570207763) (lf 3244381) (lf 5570207763) (lf 5570207763)) (node (lf 59926403915789) (lf 7379472340983537303592) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 1112519965414375528) (lf 7449731087) (lf 7449731087)) (node (lf 13429720636300764741676) (lf 891790797451083790) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 102815008792731) (lf 954848892238331932) (lf 102815008792731) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 9372080991117006307372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103972048137830297584173128) (lf 108862389141536) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 991351) (lf 8117360110635189665818) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 7379562404179991855128) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900732827557789724) (lf 9298167929425630068808) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 122610245099679) (lf 140752253354076) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 990888681219326000) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 9298059818845317169180) (lf 11745419427) (lf 11745419427)) (node (lf 745549) (lf 806229005090111500) (lf 745549) (lf 745549)) (node (lf 131407143297191) (lf 1152998479011446796) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 61026184060943) (lf 125355600674856) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 129751768203276) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 8191345238716696985614) (lf 1957999) (lf 1957999))) (node (node (lf 51129237069845) (lf 1008898684836642856) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639541) (lf 7822320306140008218676) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 127554355527716) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 990876586591584282) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6509830173) (lf 9371954879332323426328) (lf 6509830173) (lf 6509830173)) (node (lf 9371810785588751483038) (lf 9150593984532266614870) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010329681) (lf 639588118806249484) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023611969) (lf 8707854091473201627184) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 101716705222821) (lf 125354795368476) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695883) (lf 98416626106394) (lf 1695883) (lf 1695883)) (node (lf 66527500509225) (lf 8559955861018387841038) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838725143) (lf 3506547) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176664227982) (lf 102266124582956) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 130851414065166) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 792714902841458708) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682651) (lf 1035937878545055816) (lf 121506840682651) (lf 121506840682651)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726917660) (lf 720964) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114816699) (lf 8117459193125526880288) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079196) (lf 92369446043676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119008) (lf 139654889193596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025212065) (lf 8781316788803793485836) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303956119745) (lf 1153043558988234820) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 122052099637328) (lf 286739)) (node (lf 125905424130211) (lf 9297942725255005323292) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 11006828580) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 7305649320498383061004) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214715405) (lf 3260753) (lf 2214715405) (lf 2214715405)) (node (lf 3020201997) (lf 9297996769550045495326) (lf 3020201997) (lf 3020201997)) (node (lf 15906480269) (lf 120958292295760) (lf 15906480269) (lf 15906480269)) (node (lf 909419) (lf 8117360104038119899150) (lf 909419) (lf 909419))) (node (node (lf 828750302635278484) (lf 711654512359882780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 9371909854331165917228) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 108861986488346) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 8560280123490093989908) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521357615255) (lf 17046683715) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362510365) (lf 9371954901322555981888) (lf 4362510365) (lf 4362510365)) (node (lf 53332690001951) (lf 15972810832) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153060609606975708) (lf 999889283538518052) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1071986461069115472) (lf 1335443)) (node (lf 8412490009117514285188) (lf 9297996768450533867548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 14765416540) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 7379481348182792060968) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 81373255860236) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 78071231807502) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6862900449933387776138) (lf 1008913529384468508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 139649654702126) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 122056528871456) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 84667764604954) (lf 2040055) (lf 2040055))) (node (node (lf 7010483411371519295630) (lf 7896107267041817853976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 9150611991234194735176) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161194654) (lf 140752387571806) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140203773386943) (lf 891809488611885104) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 9150539909450900865052) (lf 15503515783) (lf 15503515783)) (node (lf 745539) (lf 98415686582284) (lf 745539) (lf 745539)) (node (lf 9076870068535266164902) (lf 9445723834631716569100) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524477583) (lf 136350717116456) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 84671925010446) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538449985582) (lf 8707908115977032499214) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143888187405) (lf 900814492802809900) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 9298059832039456702516) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 11811717168) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 9445723842328297963546) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357631641) (lf 8412426952121298173980) (lf 88521357631641) (lf 88521357631641)) (node (lf 8657575969) (lf 136354475212896) (lf 8657575969) (lf 8657575969)) (node (lf 70925010313305) (lf 8781289767206029213708) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926620958785) (lf 1044943972181000260) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 774704907278172292) (lf 3293509) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1044931881915957412) (lf 126454307012636) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1794187) (lf 1112511164086730778) (lf 1794187) (lf 1794187)) (node (lf 128108608659657) (lf 8117261024846317568014) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 4362477615) (lf 105564659515436) (lf 4362477615) (lf 4362477615)) (node (lf 134155184283796) (lf 90169885884436) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007219) (lf 8560081965106489327636) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 1117002671837872200) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001528610971) (lf 117660227125306) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218715) (lf 15838576708) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 990879885126402080) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 6641602571436743295004) (lf 303139) (lf 303139)) (node (lf 565315) (lf 12013649934) (lf 565315) (lf 565315)) (node (lf 123709958095008) (lf 693631313797922828) (lf 123709958095008) (lf 123709958095008)) (node (lf 1157564759124213952) (lf 1062958370958999622) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 140746079010896) (lf 1106053)) (node (lf 99517413531813) (lf 7822230220953321111580) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 557107) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307766132963) (lf 792710505600253964) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 5436088335) (lf 3490133) (lf 5436088335) (lf 5436088335)) (node (lf 7315234829) (lf 109961766567966) (lf 7315234829) (lf 7315234829)) (node (lf 6376005711) (lf 135805524607056) (lf 6376005711) (lf 6376005711)) (node (lf 16040943843) (lf 78071231709198) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 134702591025301) (lf 9371954890327439704108) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882073) (lf 122056126218266) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 720660608143589402) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357582479) (lf 85772107743256) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140509) (lf 8265096218100487585864) (lf 8389140509) (lf 8389140509)) (node (lf 105785658228184424664186958) (lf 15570108504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 999889283538616356) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1062970465587003480) (lf 1409392645)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 16577708126) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 999876089399083020) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693858444) (lf 9297996775047603634216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 96766418878476) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 1062927584633421838) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466519) (lf 8264979113515059462196) (lf 1466519) (lf 1466519)) (node (lf 8255135771) (lf 140748226822176) (lf 8255135771) (lf 8255135771)) (node (lf 2039929) (lf 8191246166121964421146) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 9298059816646293913624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 136352864600136) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 990888681219424304) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 9150548916650155622428) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695949) (lf 1112516660705427468) (lf 1695949) (lf 1695949)) (node (lf 57731273498697) (lf 8781695091172493295628) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6641530511650192507012) (lf 3260783) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403519221903) (lf 7379508371979579588652) (lf 131403519221903) (lf 131403519221903)) (node (lf 51133264076869) (lf 9530015758) (lf 51133264076869) (lf 51133264076869)) (node (lf 140203773452463) (lf 8117261028144852451348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521677) (lf 1135001673426501676) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 51133398294557) (lf 120958090969136) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523833435) (lf 792721499911225376) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954585) (lf 9371657643955939688476) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 126459138850916) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313249) (lf 6493920523659648335884) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002361) (lf 127550328799300) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 7527046286980775231620) (lf 3227975) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959808045) (lf 139648446742556) (lf 3959808045) (lf 3959808045)) (node (lf 5436448837) (lf 135800424103968) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899593) (lf 720654010268516366) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 7822320301741961707564) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631495) (lf 9932767252) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 990873288056537108) (lf 2056419) (lf 2056419))) (node (node (lf 720662262378037388) (lf 1117010364661170262) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 137451504287898) (lf 125356808634426) (lf 137451504287898) (lf 137451504287898)) (node (lf 139103322218653) (lf 13288276038) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067549) (lf 1071944679627030560) (lf 8658067549) (lf 8658067549))) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 12013699092) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 8559982881516640485388) (lf 6913040483) (lf 6913040483)) (node (lf 3227907) (lf 8191345269503022563398) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1071977664975962192) (lf 1597573)) (node (lf 125906229469349) (lf 9371756723147742019612) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 13289021510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 76971183210508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5436219405) (lf 3227993) (lf 5436219405) (lf 5436219405)) (node (lf 7315267629) (lf 138549069316126) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 1112511168515915868) (lf 7449731143) (lf 7449731143)) (node (lf 68726792478821) (lf 1062927584633323534) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10404369013426501156891) (lf 878304192388087836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1098979476296319124) (lf 138550008840236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769417) (lf 140747824168986) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443547861) (lf 6493992588950267789338) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 8264916047727113371672) (lf 122608365609119) (lf 122608365609119)) (node (lf 8388976669) (lf 117661166649416) (lf 8388976669) (lf 8388976669)) (node (lf 123710025195735) (lf 122060555403356) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634616894) (lf 8781650068370359042084) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 9445732885811436437596) (lf 4630683653)) (node (lf 11342766243) (lf 8265042150715703230492) (lf 11342766243) (lf 11342766243)) (node (lf 15570903238) (lf 16577822828) (lf 15570903238) (lf 15570903238)) (node (lf 131407277777095) (lf 1152998479011381260) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 9150485872852442087464) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292552) (lf 9395961868) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1067481769849749676) (lf 999877188910776334) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2214830107) (lf 1144021518205829148) (lf 2214830107) (lf 2214830107)) (node (lf 1368215) (lf 8265006135112823734324) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 11006509092) (lf 16846135515) (lf 16846135515)) (node (lf 113643749955258445950812216) (lf 1044919782925271066) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 35736342749209) (lf 9298113859841822457880) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 9150548947436481200212) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051105) (lf 5903597691702104670220) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 990888681219489840) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 891803995751956615) (lf 3326269) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10920940896786848227364) (lf 9150593952646429409308) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679499) (lf 135799216144398) (lf 1679499) (lf 1679499)) (node (lf 57731273269289) (lf 666610814739972110) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 9297969755648862617644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327135043605) (lf 120955809267726) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696787118) (lf 8117288049742616723476) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6241361941) (lf 12886040640) (lf 6241361941) (lf 6241361941)) (node (lf 12416524441) (lf 105565599039546) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 130853695766576) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 87966299488288) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 7822176177757792567324) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 136354877866086) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010214945) (lf 8117234002149041668108) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304358969537) (lf 129749620555844) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 5301985295) (lf 3195211) (lf 5301985295) (lf 5301985295)) (node (lf 1342130966965370924) (lf 6862945487022662680606) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241755205) (lf 108863664291910) (lf 6241755205) (lf 6241755205)) (node (lf 1117020816129425576) (lf 738668408778031118) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 48930482233365) (lf 3359103) (lf 48930482233365) (lf 48930482233365)) (node (lf 97318457409704) (lf 109962706092076) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951382) (lf 127553281785876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 81369766690836) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489035404) (lf 1135030260728823904) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389140539) (lf 139650460008506) (lf 8389140539) (lf 8389140539)) (node (lf 8265136760400524181660) (lf 129755660517446) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 8781641058972081029152) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528357437477) (lf 9150359765465805717532) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 10335739930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 720652910756888588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3383707) (lf 9445723866517553774662) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 8781713137456840015942) (lf 548869)) (node (lf 88255274414894044227608580) (lf 8412499009715336232988) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 16577200160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 55531981545509) (lf 8707583855704349605900) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 927837190347636870) (lf 3178833) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288702989) (lf 9371720695450234617886) (lf 3288702989) (lf 3288702989)) (node (lf 7315496973) (lf 1112518863621029958) (lf 7315496973) (lf 7315496973)) (node (lf 1925227) (lf 792711604306575374) (lf 1925227) (lf 1925227))) (node (node (lf 101715631349909) (lf 3211649) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482931) (lf 9298113870836938735660) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 90170288537626) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 1071938082557263892) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915351) (lf 16644137080) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389091373) (lf 9298059838636526469184) (lf 8389091373) (lf 8389091373)) (node (lf 1826911) (lf 14898937936) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 8117360116132747804708) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3277083) (lf 1153043558988234832) (lf 1204363)) (node (lf 125906229436549) (lf 8412553052910864777244) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 2023504) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867797004452) (lf 8117459182130410602508) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 7315234829) (lf 94569274638376) (lf 7315234829) (lf 7315234829)) (node (lf 14966972615) (lf 1153049059969204328) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845393964) (lf 8117459183229922230286) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 120407194837147) (lf 954870333855924252) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515699) (lf 105564793733166) (lf 1515699) (lf 1515699)) (node (lf 103971162662587912732344344) (lf 10738073632) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040503) (lf 8191147086930162090010) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 7822284261949826400280) (lf 122608365592731) (lf 122608365592731)) (node (lf 11658900736126092673052) (lf 9371954905720602493000) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 140202699579551) (lf 127558247841886) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 999895880608284720) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 90169886736517) (lf 3260715) (lf 90169886736517) (lf 90169886736517)) (node (lf 15503515811) (lf 8265096193911231774748) (lf 15503515811) (lf 15503515811)) (node (lf 876621) (lf 1112473779751305228) (lf 876621) (lf 876621)) (node (lf 9076870068535266394310) (lf 8191345237617185357836) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 9150611973642008690728) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 130851279847436) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324327) (lf 8560280120191559106574) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1946378253) (lf 1116985075893731368) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 7896107282434980642868) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 129753378816036) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 999883785980543002) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830169) (lf 6198817663272125448220) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 9298167937122211463254) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 8117206980551277395980) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926889590881) (lf 8781641067768174051376) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 3020136461) (lf 3195205) (lf 3020136461) (lf 3020136461)) (node (lf 128104984289445) (lf 9150611967044938924060) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 135800021450778) (lf 1794243) (lf 1794243)) (node (lf 13282196222757368004680) (lf 8707529813608332689422) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 9297996777246626889772) (lf 1450033) (lf 1450033)) (node (lf 120960574963860) (lf 140747018862606) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056437) (lf 792714903646765076) (lf 2056437) (lf 2056437))) (node (node (lf 86322065875085) (lf 13422911560) (lf 86322065875085) (lf 86322065875085)) (node (lf 483355) (lf 109963645616186) (lf 483355) (lf 483355)) (node (lf 105181121517887267174711324) (lf 14764703812) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846250171) (lf 8707755003485306273824) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079192) (lf 9150341751067296202780) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231053472) (lf 12013633548) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490593) (lf 9445399575458545303564) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124410592) (lf 990900775847329862) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 127550328864848) (lf 548883)) (node (lf 99517413499043) (lf 6862999529118679597084) (lf 99517413499043) (lf 99517413499043)) (node (lf 118210990497927) (lf 16577232932) (lf 118210990497927) (lf 118210990497927)) (node (lf 64328745918533) (lf 738667310071709708) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 3288457229) (lf 3293521) (lf 3288457229) (lf 3288457229)) (node (lf 7315234853) (lf 9371783745845017919518) (lf 7315234853) (lf 7315234853)) (node (lf 129757137707148) (lf 122057803939920) (lf 129757137707148) (lf 129757137707148)) (node (lf 16040960235) (lf 8191147080333092323342) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165338640532) (lf 878288799225069596) (lf 101165338640532) (lf 101165338640532)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 10335420442) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 9445723839029763080212) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615247) (lf 6641530511643681980440) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140533) (lf 136352327729216) (lf 8389140533) (lf 8389140533)) (node (lf 69825498701855) (lf 17180917840) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609606910172) (lf 891802891542118436) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597587) (lf 3178785) (lf 1153051255569743952) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9371783744745506291740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 14764925020) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 8781541968785162420236) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 3211615) (lf 14161240211) (lf 14161240211)) (node (lf 130303739076749) (lf 7379508369780556333096) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 84671790792716) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639725) (lf 990869989521752078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 8043492070650799079562) (lf 1035935127148740636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023609) (lf 7084387492795500675124) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 127554087092256) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 990876586591420442) (lf 2089207) (lf 2089207))) (node (node (lf 8191075032088930599054) (lf 8265042148516679974936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9298185943824139583560) (lf 8523341855) (lf 8523341855)) (node (lf 9371954918371161129118) (lf 129757942218856) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106334) (lf 891809489148756016) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 9298113862040845713436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 135799081992204) (lf 876611) (lf 876611)) (node (lf 9076870067985174806694) (lf 8560289126291302236172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190661) (lf 3342701) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403519221927) (lf 139649252048936) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 87970459942926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538181550126) (lf 9445777878926756741134) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214830101) (lf 900827139401121836) (lf 2214830101) (lf 2214830101)) (node (lf 12953526453) (lf 123157382692916) (lf 12953526453) (lf 12953526453)) (node (lf 53332555817045) (lf 108863462883376) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 8781650062872800903194) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106113677910173) (lf 86871887822876) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 138553498501216) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332555800609) (lf 9445372553860781031436) (lf 53332555800609) (lf 53332555800609)) (node (lf 14167680482238421467232) (lf 5906235460) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 918820095354028164) (lf 3342661) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1044936279962468516) (lf 9150620974244193681436) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925259) (lf 1112516661644951578) (lf 1925259) (lf 1925259)) (node (lf 128108608659625) (lf 8559982882616152113166) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 96766955749396) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8781442893991406600212) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 1008922874092453972) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466155454618) (lf 123157785346106) (lf 104466155454618) (lf 104466155454618)) (node (lf 139103053766813) (lf 15972810820) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615725) (lf 999887084515360800) (lf 8389615725) (lf 8389615725))) (node (node (lf 319523) (lf 6862963500321660567580) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9530433550) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 693631314334793740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157564758855778496) (lf 1071965570347958342) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 999920069864292432) (lf 1138821)) (node (lf 95119098552453) (lf 7896017197248293535772) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489772093634) (lf 1466436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425509) (lf 8117360102938608271372) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5436219407) (lf 3359063) (lf 5436219407) (lf 5436219407)) (node (lf 3288703013) (lf 123155906297886) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 140754065293392) (lf 7449747535) (lf 7449747535)) (node (lf 16846282987) (lf 990869989521653774) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673631771) (lf 783712106397941788) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702322458773) (lf 125355869110316) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 127553684439066) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 720660608680460314) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606352326807) (lf 6641602569237720039448) (lf 122606352326807) (lf 122606352326807)) (node (lf 3557138461) (lf 116561655005256) (lf 3557138461) (lf 3557138461)) (node (lf 105784551419033653416149022) (lf 15838576728) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023825007) (lf 1044925280483409956) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1153042459476590680) (lf 2483134469)) (node (lf 3154452519) (lf 9298023790048298139676) (lf 3154452519) (lf 3154452519)) (node (lf 15570903238) (lf 15570722920) (lf 15570903238) (lf 15570903238)) (node (lf 108203214782563847118569510) (lf 1044912086343876620) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 129754184654988) (lf 8412616109902717845544) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465225) (lf 9395798028) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1071934784022380558) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 8412553066105004310580) (lf 1564839) (lf 1564839)) (node (lf 104576584825608357357961242) (lf 96768029491236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621024345) (lf 84668301574170) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8191210140077751713934) (lf 7896161310237346398232) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 138551887888456) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051161) (lf 140753327095916) (lf 53332690051161) (lf 53332690051161)) (node (lf 9408965512754617893054) (lf 999895880608383024) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3244349) (lf 13355835527) (lf 13355835527)) (node (lf 10920940892388331929636) (lf 9371909845535072895004) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679555) (lf 1112518859728715788) (lf 1679555) (lf 1679555)) (node (lf 57731273498665) (lf 9445804899425009385484) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076821) (lf 108861181181966) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144045712696983758) (lf 8191048004439824875540) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 6241394717) (lf 900822189384204346) (lf 6241394717) (lf 6241394717)) (node (lf 12953526441) (lf 139650057355316) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 122057602613296) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523833403) (lf 792721500716531744) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 6420223628153316507676) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 9150621013826612281444) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010280529) (lf 666609715228344332) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304359002337) (lf 129749620490308) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1171471) (lf 3260743) (lf 1171471) (lf 1171471)) (node (lf 7181033507) (lf 9298275991627431346204) (lf 7181033507) (lf 7181033507)) (node (lf 6241787981) (lf 12013142084) (lf 6241787981) (lf 6241787981)) (node (lf 136904835899561) (lf 720654011073822734) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 7896107278036934131756) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 9932832788) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 999880487445495828) (lf 2056403) (lf 2056403))) (node (node (lf 990879889489084564) (lf 15033524320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362559541) (lf 9150611983537613340730) (lf 4362559541) (lf 4362559541)) (node (lf 139103053717661) (lf 120959567364166) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566573) (lf 1153009474127659040) (lf 8389566573) (lf 8389566573))) (node (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 9933086740) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 9445426597056309575692) (lf 15504023779) (lf 15504023779)) (node (lf 3293443) (lf 8560280150977884684358) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 1153042459476590672) (lf 1138823)) (node (lf 125905424130181) (lf 7084387479601361141788) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 16577511494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644005) (lf 990868890010025996) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5436219425) (lf 3490139) (lf 5436219425) (lf 5436219425)) (node (lf 59926672416781) (lf 139648580960286) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 1112516666074136668) (lf 5302181903) (lf 5302181903)) (node (lf 68726792429613) (lf 1071934784022282254) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10404369013426366930962) (lf 878307490923020316) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287234073) (lf 90170691190816) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443547829) (lf 738675006653104154) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421577519247) (lf 9150359763266782461976) (lf 87421577519247) (lf 87421577519247)) (node (lf 11658630516849915559964) (lf 9150548940839411433544) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123710025162911) (lf 127558113624156) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985967) (lf 9445777891021384646692) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 11745435815) (lf 8412616103305648078876) (lf 11745435815) (lf 11745435815)) (node (lf 15570903238) (lf 15973376110) (lf 15570903238) (lf 15570903238)) (node (lf 131407277777063) (lf 990868890010189836) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 83418980840616371656237074) (lf 3408231) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4228259887) (lf 123156577386536) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 120955675049996) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930401964) (lf 1044913185855569934) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 51129505521691) (lf 837756401438113822) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 105565196386356) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 11006574628) (lf 14832853147) (lf 14832853147)) (node (lf 113643491687329514818043960) (lf 1062934181703188506) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 53328528793625) (lf 8265105198911463276568) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 8486511196778003169364) (lf 12819226783) (lf 12819226783)) (node (lf 53332690018385) (lf 6493893502061884063756) (lf 53332690018385) (lf 53332690018385)) (node (lf 70927023841345) (lf 999895880608448560) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155211) (lf 3350935) (lf 1155211) (lf 1155211)) (node (lf 97318121824421) (lf 9298167905236374257692) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 1153057303823384590) (lf 1695939) (lf 1695939)) (node (lf 66527500738633) (lf 666610815545278478) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7822230220957885309060) (lf 3359091) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071953480082833550) (lf 7084387488397454164012) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 122055320911886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712428351662) (lf 8781370836397368541204) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6241361933) (lf 954873081494143048) (lf 6241361933) (lf 6241361933)) (node (lf 16711622825) (lf 9298023806540972556346) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 140749300564016) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 1071944679626932256) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454617) (lf 8264898035527627112476) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 139653412798566) (lf 141300197630113) (lf 141300197630113)) (node (lf 106390194929471084095537184) (lf 8191020978444014092300) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224751841) (lf 999920069864292420) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9961593105864873598982) (lf 3244363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1342130966965354530) (lf 6862963501421172195358) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315497029) (lf 990900781685899334) (lf 7315497029) (lf 7315497029)) (node (lf 1049465172316979368) (lf 738668409583337486) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092911641) (lf 3383707) (lf 48932092911641) (lf 48932092911641)) (node (lf 105564995961004) (lf 9150485875051465343020) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108003719927611542) (lf 129752305074196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 990873288056635412) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 3959857197) (lf 9298276008120105762874) (lf 3959857197) (lf 3959857197)) (node (lf 9298167940976811344028) (lf 130855172161606) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 9445723845626832846880) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528894308389) (lf 9297933718055750565916) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115943859833552900) (lf 16577151002) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 720652911562194956) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8560289158177139441734) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p41413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c29c848b02e6178c2be91810b51228e47b88a2a303138427f44b9850a12e28bfc06122ce0054042517d9196420c2b2517b86ce09f28bcc5390b5d45d629c87a322e945de29c91758bc616ba25cc4970932112c2218d7d0d4e232c46b88a70972027404f8d2519ae1244224844300c202140448021002a01540298cb91afe307460f916705b235dc1a085610aca0574268813719e6041c06b51738e321e2a8b8c1570ac945be031916d815242ea8b5c0a90a8a04ba8b4c44b0886458c8005167891601848b2c17100dd458e14e86a6a2c31ccc39785b2a2bf116422a915d8e661cbc2d4515b86661bf4324515988b611548abc63d0db519a633483fc8e871d0c380482791ae209a8aac7a30b5d454e35391518b6222a28a7c3d707ba0d028a6c45708ba452e186830b0061418e83186a6a293172c6c951478eda1a9a8a2c19b0b55450e8a191450b7e172c81e5145a286407c2db9026a28717042eb85cd202d45060138019091a01d289fc19503320d022d8c8b5119916b62d884610b5944f6231846b0b5543ae07784fc8f671cbc1de90ea86df1cbc3d9431b86120c7418d836f008a083c0548030a2770d7c1385139860e03341a9831c92370c2448d48dd91ba261a89bd09d01ad44d6031806122670cb419481b6a26317942c04885910a114a897c8671111252e404885f1121246e1dd836e8e971cb43a54917876e0f8a3a7c72d0e9d245648b891b070e245248bc389073a252a486c90d00f2245a896c2db04961b5a893c4d10af5257623684650b5e449c2d448fd92ba23f2895c8f7118d41c63969070a2530d84838512780c601841da80f3035923fe47f88fca24b1cb41af8748a24714c40c4811aa243028c08d486791ee219a88fc11b223b41943ff511b81e6446626184fea22f202442f886e901f21d4473880ea22b22b447a8886a2270efc16d5111996e443e0488cd49f633a6c0488fd49f533ee47d884231f514436121864aa20b0ecc882510b86720422884c71706ae0c1c10e831aa20f185438050e78e5a0d7c8735105847e0bdc16d51038e5a19dc3a451018e5a439a87fc6f70f1943f61e086da931725dc3e0898a912f257444b50fb82ba37c282ac3bd20a9224e39787590f5d1fee47d889282031fec0804989860e0d3c38d831c92bb23fc47448dd93121f244ae483f91ba20fa82ac06306124152475c8ed11d543e638b878c8ff71fec4784321860e0c8287bc83f11ba23ba87ac307069e0c720d9c09b21c506be0d78339036543761e190dca1e71c6c3c6481f8e36207a878c5f70c454376031806101e64372460c8dd118143be396871121da0cac3a448df8e5a1c541aa87488ffb1ff446f86e2a1db17dc32550eb8eca1eca426c7fd109a0c92874c861107b23b441e48bd91fe22f2836d06d20b9439e3878748903b34cc04d8cc686931be41a041038692096c081883f11ba2072872c7590e01438e0488ccea1c30b3c1a0481f8eb21e323fdc7fb103d437e69e84231a7143762d381b6a1b30c1c18d431f860e0c7a86ac06100be435486e809d21b14376030805f19a6436e0488cb4a1b3025c65550d78122337a201c4031ac14356030805f19b2434e65d808f1aa1434624382950d161a9a867c8ff112d43363ac87b0a19735cc864c09119ad0b8665d8cb7084632e216fc2df066e0b82863d0bf017943164cf85171331430e075810ea18307cc12750bf90d6205e46b8816a17b130c27450bb8a7e04ba3c9c191031a04cc18483710dde0d0218cc30706311e3e3c986e70f1d425e184875f06e9251e39980eb098613f24a2c30906dd250e38c87908c5725144a3851712851896396909687d71cc412385fb0c91044e31286e90c55042e089832d02150f9e1f5832907cd42e63c387f10af60d7c389874ca16f0ca419b826e97c32e3c5f087bf17c542d61ae8270a167044408790b182da42be02f804100dd42b61ac88c383a604421eac3db07aa0d02334c86d0cd21fe63fc88c2a157017c157848d008601c2854c8c910d3239c43450a786ae09c4852c33707c5428e245804102e601ba850c35b0e9d226e43388f71135106e1f8841aa13f1cb41af874e89db0d5c1ae81e689cf139c37584eca13b1b9c37b84e4a1370aa4038509581d60442139c2430c9909b6136832b04e526ee84a89bb138214144e1509986c21d3a84bc3610e9942564db89bf0a0e26e24dbc50d0a2e26da849c061010d424612585f70c91423e3888746a11b03cc2d383c309fa1bdc3d9508b91ea2102844c3ed0ffe21941fd84d100d204dc2c1508788fe18243525085900a420e46b88a6a1030fb423f8611007e0ff2424c7f9109141fe3478470a0fb00fc1f683fd040a41ee4368837916a20da83cc5410e0141de3c48700908723dc42150758a8a11c2839c68d058609ea838c70f0e9541be01f82530c1a080a836c6e3113223ec470487191ea21c2835c68b0d4941a642088f50ffd419e3178afa901723d4405506591ea2082831c8cd116a201a830c803106b239c41a505f8c161a9245cc8bb1171417625f84f2a0b712b436f50598e62090c1a05057877a41563b28372a0a712c40455051841a087c018504f86b20764086504d8496193a825cbdd0cae2b32824c6551769411e1218648a08b03ac27e504384d6098c1a0504180b2107a81fc209042e00c239cc7250e71) (q (ReplayFast.packedGroup 6 0x46724d4c14f027a04dc14e83c90a72017c25c84930922112c221916113521dcc35388c711ee241c3e887950b663ad48df90bb015e02b427f49a99e1245b47a1482f897200bc48f8c7505ce0f9c8c083c9092626a40bf81a5146a16d424981730aea20bc3b98b90905f4054784882f1e8526a61e482e707ce28d41e481730aea042c6c78773152606ec4d451818926349a7b2c00d04fd3ad602f90a298eb12e401785e3238920be8c880fd104220bc0e5491f893e124c8c191890bc6124c63a90ad092646242f18f6518e91b4e09e8dec805f12e424f849b09260b9c2258443005e0f9c8c0805f09161b4c7588eb51cee3ae429c829d07921dcc35388cb11ae216448f8137027a053c2c0857d1cd2397c38c80a90f161d7c099491f8936124c24f8eb10a72127475b8c5b18ba122c02f849107460d941b3891f1cd1389e1b283671cd205ac09846d38936124c3698d86923f05ac51b891f026615f423880af0e32389a369c6d3200f124c6c546d38a724604245805f093a124c248844b08860a7480391850d4e232c46b88590da606948ca919da14646fa8cac3c90926470a369c05f0b5e465404286d31b19465602f8088a30b124c3b98d8ea00f0a748c0805f093a124c248844b08863ddc7ba87730d4e231447a8821200e05fc0d28f1521464672803c5390916017c2d78089010a1b4e3699006a303127c24991892306124c63a8f65215b026471c4fe78d4e231447a882123293d9614e83c905ce0f9c8db4c7580c2112c2218f731eee37fc14e87730d4e233445a880718ea04dc0a381591e2a461476d4c75888601a401c8f5c805f12e424e849f0936124c248802f192a408c75a902d1ee645d41e4817f034a06a479f813d013238e424591811eca3c143b69191104223d44298285234d00be25c849d093e126c24984910896110c14e8fe70d4e231446588f511ae208442c90ad00be122c63a8c5d18b63ac475b8e770a721e8c8ba83c90b5205fc07991811cbe053c8c883a31cd20d940b581330b0200bc05787851ff131d663a91c58926126c6c34c758886112c14e86a71196235c42c88c511ea208424e8493092214e463a83c91b1a1e8c8ba85a9034a06a43999181237e470e1d191c186ce343a8dfc13d029e3b4a63ac49d0926124463a8f7522ea05fc0d281a91e2a46048cecedb02864642856c4b9093e124c8c490ad2305462624d8493223542b625c829d0886112c7f386a7215a231447a8821092612448ba817f034a46248cac449013237b409e918ca31337fc78a8147233942b624e84932159446604c8e3a9fcf12e424e849f0936124c248876d1fce122c88c8fe70eda12e424d84931b0e122c24e849309223d946c6511998ba3ac475b853922313f9e7f384b8a15b42b471d4fe7893e124c7f391839b86026473b4fe78eda126c2498fe7223738d404c8f6e9fcf127424982e70922446c7f38e3aa237127424982e709223f9c856c0991ee93f9e3d18fe6a013173c2b15007804a11c2800c5631ffb228c4444ffb918e23dc4444fe78fda1f9c1ad83e103560b642d7846b0db93d9e26885829ecb45d40d48fe69d4f0ce41f04e2981ce42b2712c733223523ae3f687e706b60f8240ac8e7102922de47588b6990f2084642c8f510c9320619582dc897312e46b94c7f8916017c0b89188905f23d441744b99c4a12e42488499092e12548c18e291ece31fc04f8f6498ff3a9c02f876d03360224042805500a631fc3bc8c87190a401c800900898ff066c63f8c811ff63ff4800d14f05b2179c3d187eb03ce3fd61b083409ecf3fd43bc90009ecb3d9c3bc8f64a307125424c8e2500be12e43b682e70916460c0b891311d5246268c49166a26314e48985119a2ea1e8c2bd911b0b513fe671384709fcf14e42f187a30af616a4717c7332231389e34b86950e01389625c8e251c4e02747174eab83364552753c7730eea3fe2717cfed0ef23f9a716c061011138a675587791d4d389e71687791c4d389625c91951c5e3894714517ba2f60d9c4238efb904e0472712cefb0eda112422185390bca16042bd813702de059426891c11c4a3be47998035014646fc03451c1813a32e28dfc7ff100623d44738821102a047c1c180c09c5f38bc714ce291ae546f68a783410e8a1fc2714c4951c5138be8ca8d731c5e02747164e2f893238bc04e8dc09c5f12e43b9849708b212440cd809d1c62455471751bb845e46e618983409fdf400c7f784a11fd1400e24b8495200546de15b8aeca36b05bc2be51b39c4a023c75151558bce45528d8c7ad0b5d46be4a28ae4a35b1e8c36e51ab8ebe0dc28d4c3f50e01469647b91a4a34f0d9c1d1519382c6464c037485591ee215225cc4b91ae5469646386a6a3470d641f051a18d4e231447a884122f5467e2dd8564a33b112422188c5119a23d445a8821100e046c0018068a2f7112c8bd519b87820b728cbc841100e465a8ccd08b1189465e034800504f5465669280991971464e22c812ea3231124890518f8d4e231447a8821231b0d9c08e518b820e0d0437f84fea31301cc8c3c043056546160d2916ca2d3232c1d18f3591ae216277dc29d053638b2404c85f101112e624c8cd7097205fc24a91830336063c8b48f35118a23d44108efb1c5302747144efb80c211241b3811d0296050c7fa90a31df5460e04f8d24a303) (ReplayFast.packedGroup 6 0xdd23dbc72f0f6d1ec639787b0825f018c09744cf87e6133a039c05f00e501d602f807480db017c036474d8e5a1d323a4c72d0e911d1e39687468f6b1cbc3da40b1861a02c218ec3070639192e398864aa09b1cc4826464f8e62193a323c7310c8d411e39890468c931cc4324464d8e62193220ec3f1083910661f884188bfb0fd42fe41f9861607e2042c061010901c602f807080df017c03750458e66411227dc73309f5140e399850289fb1ccc27e45018e661402043c4b1010d1bce379915a91af1b342cc88d51167235c459511f8282028c88f8068849f191412751658d16421a8a2c341020e0c4c06a511b895211c2713c53d1c4d240e0308902a23313c4229840710fa23dc43950ad88aa11842be50a380c2063c85d81e5004202b41e983d901064266166834091b322d446c50578f321b32817c4af0a7217948a2502389620b5436d5007808a08b27f7c3d305a60c027f3c05f091645927b2c6890d993d0e1fe8f19a1521a9278ac7790ac939b6224917a846709a41a0422b8466006c115408780c2015416b80869cb3067c1a04e278a761c026f9cfef0936127481246d39be6054c3694df39bfe051c78a4863909220a2428c32510c62142411c8f7104537a601680da992b1a1434185f70c9d32163a087f098ff10e433f479b80c215140d2879a900323dc4004c75843209b2549c3f308e12a06540814b02ba3962540ce61028639b2519c06322d526a61849056914f229c46b886a923f134402280da8f371e6c0974907920e391c0a58df2920f051c0af8f489207063c8b648e18ec60dba466c7790d4d2106642884090b317fc11748318f4a0b6436e482d9d4e04223e9c7d302a604f40ab8df08fa71f4c0af814b1bd11f4e70181471e31110e225844908861de43e944b98e5a42621b9c6f50d2e192c370437186120dca044c30906e100be25c849f0926336401784b90936124c173882d106202240cd818f1e7631fc0a59016906300bc41684b90936124c173844b0892110c044817f0336063c8118f3b18fe0a1480b8779231d0226017882d00c212e424e849b09261244225844322fe02140448021002a0aec8c98859050a20c44668d8b2342343a418c44b0886408c80b88311e752336470901b0eea2332470c7730ef2407c030808500a6179c3d18eab0b5a150427fc73309fd2336030808500a6325481785e70f463aac2d6854109fd21660308491010a0054010919301120aec8bf844b088640b480e8f41053a20c63bc91a0905b00bc25c849b092620b40cd8d86905b12e4017883100c2126c2498859119a20b480b815f1c6920b609b882d1c66052c0ae8ded22d63762416c137028e05640af882c919b04dc03088cd1c6a051c0ac8f3b22da3c02466c13705ce12442f2853922ea46c4463c1e503c60d641f14859892200bc25c849310620a14030849b0896110c4638cbb1b0e362c42c8d850ef21a9c46288cd011223d445a82bb232d21662488c2700c2112c22185e50a7245d42d591b11b1e1dcc35388cb119a235c45a8859100e0e9c034830f006600d40428cf500420154029816f23160352463c491005e12e4249883100c2126c1e383cb118e361c6c78c270bce1e8c75585ad0a8a021404481e703ca015402982d9231605ea463c3cb0936124c2488d8722ea363a418c49d09263632417c4c30e011f4e8be86a683172384371402f8972126c249844b0892110c017818b202e408c7b7877902ae0a7435388cb11ae229c2b285cf2019062e25c818b200d0ebe15d827c8317062c01784b9093e124c225844908860a741d787d31d5e1de40ab88c68fa71f4c24981a5105e04f40ab8f38905f1f4c0d2882e8fa70a7402f849f0926112c224844310621f4c7578779118f1a9c46588d7114e15942e78eac906304dc09e814f02ae20b679c916b1dfd1f4e24883c9053a017c2258443105e151441686a71196235c42c83a306ca1f4a417c3c9053a124c2258443105a1a9c46588d710b2470a416c49310431de46c24751804608b21d7c29d005e12e424f8493089611242218f6d1cee1de435388c5119623d446b88211082216445383af02fe069478a814b23190ebe25c8493093e39dc0178f6d0316017c2488751075e0e8c1b283671e2a15143e9c1350f3700840424751826e052c0ae8f1522d63b6a1d7c4b9092612747ba83cb1eee1e8c0178f6d0922112422185650b6a16bc2a284931e2a112c224836703973d9408f418b8972126c249911b0972127c2498d27031602646e1418b8972124c69390ad0972124c0178d270896110c14e818b02fe06940e587791fcd072e04c8e32831712e4249849d005e127c6939119053a01840e583c909360b9c2488e2d05b20adc0c583e70f1e2bc43b98779203d062e3dc87a313f605e40be81150a8a02a48b085b3026a0c241b886f70ea213fc070832d07c22a0457983af0e4e1e6c0c58903117620b20e5c15302ae38ca017c02f18ea17c425c9007097200bc48f8c7505ce0f9c8c083c90a72017c2da849f0926112c221829d105e3ae475687730d4e231c46588f711ae20c448388590fa62a4c2cf81cb029e428c72f41cb952605fc2da83a3039626a428a8a329527017c5498137027a053c734916d1cbd2a4e02f8e27074526a60b583671cd120be25c802f123e31d48c0805f0b6a124c41789a9034a))) (q (ReplayFast.packedGroup 6 0x4a2295ec3c706014aee1dd8132a43300f490c52b9855a01c294ac1a50a8a0214716847100420b4494a8134a56f420c229500989aa402295ac611113523ee84588fa91371a24352452787f6226c29352b38a5a4a242de906523914ac629892af89421fda84cc0852132424a956c35306394aae26c9281217e0fea954d26100d14a9e40d88aa92db0ee40444941928219844b652a585ae0b641a052a389c2497a950c1a903560d0284cc3bf21314a7e26584fea53b05fc04252018b7a480294dc169253302a4099529788e204cc94ac76701114a4e0bf808aa52302ac947c4f5099d4a36050800d01ba0c3c102528b842600c2944c1830a62046a8bec68d04f5396625880849133014c02a8340912b12748be47fb83463962279c133034622d226fc5330a6a137c44a86e2897f12fc27984df0ff622623b2c135077b0ef43b28088a50f008c117527387e249ca940c4d925014a1602d8340a507028c05e528181fa02f293fc4890f12138c2c1527d8d1e41d60319074a4f748fc380527986a60442755c4a91d5549de4248012a4eb1234157804300e949ce347911aa4e312341568072883b190420e526f851a01a2920c715248149b60c488f6a4d713c4932526981aa1c8406b52678bd216028bac4b122e9499624e862f0809498e3598302a4c3445c1fe525f8d2649763488700a4b71c7c1905259814605048915257845208b4310831ca4ab21d4452525389e2101a928c28d23871a340f691c2a0ef122423885810d2641da927ce270e021a4c238523b80c212c4347861d247549362ff83fca49721ec45752498d1a21ea923c6490df613f28fdc49d23f5491687686daa4871a3c8ab524186aa1d2a91fc0ab099d48f6016822ca00f401c18e40df89de101a06cc0df0032036291dc617246548e60c7808aa46f151c3805235a23e0b540438199032a44fc82183d9060148ce24486b915271e243c08e2715261c02918c18f238d48be1558267008a08b401680d6a45b18b4204522b877222d2890c141224148a634782ab0d79486623e9218a44f12ac849522589b20fea911c427243548863c18700a43f122490ec7870d71486e30683fca433136c1fd52178fe21fbc3ac87b6a42b0ef43b287b6a20f186c88352138bee1922908c45508c61af2907d13f010a38b402982d10681483604280530681482e3b68566a413130c27e5207904e114a902c5ff0d79480e34786bca40314ac2b151ff89f203da8eac52b23a947ee306842723f547e68fc83fca3fb21c443251fb87fa18bc8fcc86510e210228fbc3d303e60b928fac61d0d7921de2cb88b310ed47ce38c878ca3bb47748f551f180860aa403651ef8f4616a28f6c5b1002547ae0518145023503b607680f1006147a60c88133011222d437b91e78dce47962748582a3c705c42458072a3c3010403651df8e3a13aa8eecc872321476e0f6827aa3b318f420b51d790ca14b43fb51d58b6e158a83ac4ad20e9474e24187710d4d47460f380f90179473e3fb88c4a39b14ac8e5c90104f5472645085629203212c442485f8f3a217c480461783ea185a8e3c16122f5471637b84fea3870b2c13d51b788c21da471691b185a202228d5c4ab00ae0aec04551a183e600c28cec52d0239465e1ef8300a32b056c01a8068a3271a9c2288564a113058484448f58a8a23d28c8c4db07fd463e3d187eca28b01148a2518d91b21b2a8c2d0650a5a461408d518b8a561fda8c4d0650a5a047c8c2c00f0fed460e29691818146047a8bec62f081121e646c8878a2f702a4097517585aa424a8abc4a922ad45b629888f6a2d704140838340a2b712a420c51558c7e19f230bc6170c7217f288fc2d5217312c4716509b8956015c04550898152035a82ec68b058209f2824c689058a1b32801c28106053aae31e841a9be7002c03f49b78956015c042490984ce0c0a481c489217123ee24090888f27018c3c9466987da19a21b9c6ef06e523de01a911e906312c441848f5895a4552476c4b11d55239e25691b091cb017c84d472b8a4226da31ac7290c6918de39486368c671ca431943fb87da0fea1ffc3ed07fd0fe61f683f887fb0fb41fe44f38e5613ca471c72b20b91cf6392873c8e771c9439d473f8e4a1cfa3cec7270f3910161f7840488130fbc20448d18ca64122203c3ef080d22ee0b08902916b0c248d548ad915a37ca3cdc4af0f3522b6249900290ff12b48ba485f91da21fa42ec85f10b9212e42f884a9073217c41c482b90be20aa40dc85f1035204642f881090f723dc43d4537917614da44ac8bb1129062e47d818a913f22d4484485b916a216a3fac8e70fe92276473889c90eb239c43a47f791ea1fda3f9c8f50fe5220e47a88d0910323d445646e391ca1b8a43fc8e30dc514de44f853688a72204229487d90fe114a43dc87d08a5213e44184528fef21ec2294325909e0c92009c7f700251fd63fa80128fe71fcc0094f4388fe3d0a894c16300de1164097510d8e5a44a2881c731221943ae26590eaa19b1cbc86650ef86be440a335c66b21dd43b639890eca177018c85d508d8e5e4232847c72d211d428639690a0a1231cc484842738e6209ca098c063026104b6031812c8267018c099413580c604d220fc3f1083d105e1f8841681070184041505380c2414a045c061011541061f890408f5f1cbc3d743758612) (q (ReplayFast.packedGroup 6 0x422c08e827902fe4c3a9f1cffb0d494f86240803907f53d9e3b68f66a7bf0fec9eec8a70ac14f6e1d982dca7b302140f3805300aa453a9ebc0f309f94f5630e86baa7a7063c4db53d18a8a13d405784cea79f066c4db53cd90d20fe2984c2650605238e29c85e326111cf607288e2868b0d1439e441d80b61072942c05925094f2e3cc86c8a793127420353c7805a006c06d4de9808a37a411853c584aa43de87b873ea7870ed40d8832d07c93f767ee8d8b085e35b27eed011277e3f7288dc3f12235263e188898ea783015c2558418a3b312a48ec53bf885e365a9dec35907c94e2e07584fe83ff0ce4194811083fb07f40ff83a6a50f0054943510b86b2442c1f25363826604bc88ec3bb0111434e02280db1d9b00b41174e9d893e4e2a742c0a322453a0e74e8e7d1d0618247424e9d9d3a18343088ecc9d3b3a743058e9a95a30e441cb8385165d27c65688ad313da0ddc4f84ad395a20dec1c08ad2990b0aac9aa4a8983120d9c5444ae7814600d408f911d00d12b7e31e86db05b6015c27e841e95a327bc568838d15bd1e163c28c8495bb434c5788add06ee2b9a869d0d315be0e0c56950d386fa0e3c56844bf8b1a12fa731c01b00dd1aae67a8d8b277a343a351c6a3088e1aaa5e2cc370862305a5cfcbbd1ac5081e1298311040d270e23f860908620ff24e0c6151c4d26fe077803093674d8c4d6d0db21a5148e73180911e011476321841e8a273354288c0971a99143e2878e3708ea388a287c48108f63f52285c50b0a22143c4d7850d1365143e28a850f174514462858b9b135a14845cf450b8a1614444df851d13811446291851f1789142e28585110a26270a9dec48711ed4eee027849f00fd4ee6321904096d30e6c1c08b68a1b7025c86d53b7892a16fc25e53a7807a4dca9d2d3a727494ed623584590d714ece32d8a6ca76311ac23093af8e621cbc36b53ad80b2106a9d5c04501a94ea62148d9497832ef45e0842d1b052f066b98bbd885610d46ba4bbb8ce21d324ddcb671482045c54a472b93761cac5dd850f0a122f025ddcbbd0a322f12395c51b0e5614545dd52f5808a036406b830725e94e9e9d38acd0cc62f629d3c6650cbe2b129d2cabb175619845da53a38d12125c3fb53a182fe13bc2cd539f853e1a9a9cec52b092a21ea2c2c04f081115fe2bf84590b094a568418568804b069494a802501094e6e29f816b00de160400c939982664d040975397909209f29cac88110c94e4e3468487052a1b34034880911b54e461ae826ea0c7121c8318068a71f059485d538d89e24e2e0278406a713460c06083830acd4e1e3bc8566a3d714b48f5538589ae475203ec8a70acd01ee03e807b1cd9217642e88aaa70720ac455538186ce2214425827ca6ff1ffc034537d87f6229c2b1537b897a4de696b8888a6ef0cac0875375891a42ba8f4d1e9025d4dce23a83faa6e31a2c13f536f8a564c9a95cc48d25711b0e3da87af06521b9c3a546bb8d76116c361536d8846360a9b5c24b0c914da619e864aa6cf151409842458062452c1228340a1d343a41e8475b8eb61d74238536586c204429b1ccab19a6027466c5361802a008c118535f85b20664716535d858609f29adc52b08ee213a9acc48b02e215f2913c1b71767015c9134bad8a0e238a5d4c5170e792af638d913895732ea455e8ab90ca62ada5d4cbad0cc2196c5d44bad9766195c5d65357892a12f488a8594a6ab1a3c35f53538eb20dba8cfc52b233d4d4629c84ad08e14d3e2dc84bca0b71e8c82d534d855201d29a5c3c30f6d4d262e884bc8aa31544350532982c64ca29a3c16b00e54d162be85850a521db489ec7f7118a1a9a472c04311c916a6231913d0b520f0c3d852bba57645ea9a1c1330b064d061dd88b4a67f066c0f350a382ca428a2d5c5390b554cf623586bca67711ac2be533980a60f5299bc5e323dd4cd6020817300e94cce2a2933182ce45ea997c08902694cb60b89270a65714fc09953298326078a8f7c4ad23dd4c9e22990830ac14c960b0819322f548be30e922ea6471cb433e525d8d861af43ad925ca643099c1558302a63f0a340f680690fea200a98ec4af0336021298dd1d5263314ac95b5295895e4a5298bc19b03c94c563c385e90b024c4e23586b8a6231bec34c530f857638b2986c3df06054c2e3fb8886907320e446753098f0e15ea983c8b50269080e0f68202a60b21d444553038d1e0b542588087248a1af22d5c4af0b554c060cd911ea5ff222c25e52fd8bc616027fcc3f11ff14bee01f860d20de41ec1fe4f4387da3d0a97cc54503694bde34786dc9467069451952d98e3e4b6297ac0a7068146368c6884ea5e7481c08f529385764a4a978d24b0b2d4bbe14c92eea58f00fc96352ef8d12473c95a52eda0f6080a975c031018e08c2974c28922c94b9e12882fca493127492452e5a13206a60d48084a5c717dc38052e1895e021296fc03f0c220ffa96ec68b0fed4b6e020816700dd4b6611190d8a5af1a2c43d52d58f461b5a7fcc4a91ff14b4e345828904f54b46345827aa24f02f43b69126a59711f496583faa59f122c0b5806ea59b11f426d92192597229c90052c98ee217542b452c7a44641ec8374f438c123d0a962c84107f94a06051803d25024aac409844520ca046a961c47f07f54b062c0857d0e321d6c38052bf8146) (ReplayFast.packedGroup 6 0x171c2ee903ca9e702140cf9098a9e3251451454ef82be01a2a76c4af034a0212a75c165031e42eca74c0210109539e38e84e8a46f152491b542980c245bc0b49428a9cb06448d09144a9c712bc0cd8e2ca9c313fc2d954df815204d2360c45508c61b02a6ec3b11169536e38f90d8a9b31b9c37a8626a41b44fc90654d785aa12c4347902322ea1b7417e82ff1c5a03c41e1835720b1535639980f306814c8e39893228cf319e418154d3869e0f92a68c63d2045533e17e82ff06ae09ba82bc4a120ad533664b83fca9970a44a64c799163d52961ec8302a86f13649d3540f81de503a976c03f25d950460b09410a313052c8c453f5854e4fd2103c03b040d4c7e01b931ea3bb00f48ee52ab807a4aaa9e5c285286d4e7e25093ca95a7121c9cf4ad195a22b4a936c53124d92b9e0a08ae6a74711e49d1531589124c529adc49526b551ce24b9348a3f700fc8fd52b3827e4aca940c139250150e623f94a4a3ab11f48ea54038a5a500a2aec1370ab94e362f39438889b0044226449f893e4e329d4c42b27514db6212936c97531c145d45223807e488a8ffc05923fd47d615591f4a56b11fc95a505d851241728c8c03d23211d5e1da94728e7b141439e4585893e16121d6c3ad0ead1476254851ca77312a49dc4bbb8e262eea96fc47f25bd4d960759364a6bf12c49af5195890a465247ac19311e9460e0a291829e3311fc78c83fca66b122c99a54c78fbe4432877c0eb1c5d185e34a8616a1d71ccc87547118e2243baa62c4630d7d530e46986cca9831a3413f5007a00e08aaa5fc53f223552f62138894a97744bc1fe54b9900e1a34a0254b78a7e05942c042e387660b8aa5ac8c50d5152ce2958596a9631d9c34c540f81d613dca0754af89aa10949f050fda1fa1b5aa56c19107a60792a55c5f70cde411aa54c5e50af9224640d8890a2df05a48b752b585324ad2966c475092e488c64bd12f0979317e0a892cc98b3325c62c809118bd448689084d9104a21a49f054a7857601faa52c4d925bd528e1df82dca94318bc334549f911212f2a4ec52d201311f4804549b89ae158aa4cc4a708e1525e2119080a92b04bc2308084a92720d44225491894246328eac4d523a9523e0249252a91b0314018548b8ada11c2a44d043060546e68d091b8a90f490434251a98a5615921f9c3f323514a76024929ca90b006400e90bb03464a5a9a1c48b02e602a429f934326614afe09c92be817302e44d05483855e1b02a40c16714654a0e09c9282a8ff1c4c3a352e785764b9aa3ec3ef0a56126c3fb53258a8a4c92976d2ed07f951ee0988135015205f2a3cc4c309f551de29592aea8eb10ac44a547383a64ef236fc4a7095a191a36cc6df08c61b6203ac48d00e94bce1b3868d25e53c562dc93a311423c52a38c0a9025946861f8805b2341494e24d9252a8df018c02f87d28e7b163439e40d18e42034495641db819a076a4aec46d08ca25740e985ae8e770d2c39d512d88de1194030912d05bd51b607981b6a8d70d3ca34c71b21b1519e3f0835b20e15196066810ca8c703340ba51ed8d1607b48f686a48e0f3ce40a08efe868b1c1c1a254618aea1e3aa2fc70f0e8d5176031805f06ce32baa2dc3c10f6951661dc86dca8af422c832827d04f21144006811ea0c3418410247578eae1e72a2ac1851e8d262e4c58986a8a31c54a2843e5876a0f92874c34721d20952a29c355063951461aa874ca89f0d5438a90d8a89b11bc22e82ab0d7d25be237845d00be0d4410a82b921b21c7c38d86b88abb15744be855f12dd512e7fd86a6a8870ee44a241db80c6017c0ed4f798dee1ec275ecf791cf2060c75e4f79831206047bc41db82ea076ca215449852a511e2438068a887510c0bd544583da41f2a21c0cd08da11741a9831d157a1c842bd49738e360c722aed4430ab615744b95443924a156449c544190d221f2a1fc05f00c232f46c1943d8122336a9c5c3f107e64e2a48bc35b0fba245a416c35903b220b2a1dc18f02c644a4037802108aa0212312c7130c4950e63d3819d0b5d50de29683672806218c9ae543587961dd43e8543383da41caa18c261285f1904860542d80ae00c2a15c52d06ce500c006930ea853068c0549296889f0f2c227535d8d1a4d723bfc77f0e01509e0bf8e2ca84b13bc2cb5423895e066c8bf542186a60c62a0fc4c301b51b3e02b888f0d9e236422886c8a83b0d9c13f539d88ee4e72a0dc4ef083d46261b3868d231106f608c81bd073d50667fe8564a82f11a4018541585aa2eca985d30b0979504e06f85b2a82302a48e385472176503e93484e501ad2e163e28b848ea300543a8540d8d96236e42588daa81717dc323540990924942227c77507451136226800f089e500c1b3940790525016424827ea8070d9c0a5811ea80302b40c6812ea7ff0d4418c53fd80ae3aaa9e5c68d27954fee31086190e01235e042909302fe0aec46b46cf8956223c44388d9110216642ca817f09de022c20f82bb0c5a1b3a9fcc1d1136d4fde24b84951fc54cf622c933ca7eb1de43449062a7e7125c23a921927e344bc9a44851812a338a31ac305075621422fac5f50c694fbe347848926a2238423853ed8c3a12341579202a7d71a2c149836708a6213c4138849023e4fa60069370a7cf14b409f811aa7cb055c2de8f158a56120c78a530fa0ca)))) (q (q (ReplayFast.packedGroup 6 0x10c6088c1300c2122c29c81732c3a3fe4220831709c6187c11995f4abdb579c69096191a9e124caf696271a6d58a627895c2ac4f4204434888b08ea5892af6cd211a9e124c23a95ed2c4b354c2ec84bcac47055c51e562189de570ab0fd21909b6054494ad29510d557b634580431a9e124c258847507da222443392d72c3e355c6a98439286e57b4677561f910e22249ce95011aaa4b3c68455ed8a5258746aa852d2bd95876030848b02e628cc6848367027a248c51084712c371d9c1ba55edabda3422b0cd5e71ab5585e1b394c0ac2b060cb09c5310b31584620c960f883e18f4220560d8c8a107ab05c13d06ce53e2b04c7450fcd57ce220841aa12b43ac06e80d706a642528a3d3352be60a048a356078bfe3c62b02c1f50bf9458e3459162abff134486955e788ea027c69895e72b56347aaf3d5e72bfd580ea408d04abff34ac69884752bfe232c2d89083111e1de469484d50b9612f42248560ac03069468255ff85121a2c46655f78b7234b2af3cd312bce34ccaff8689092e0a74245804308ea0fb4037813702d6341416180a306ce573ca2b8d2d118a219435393a7286e1344afb55e7808657fc698868b053a122c601847507da00f47a18d2f010e01bc09b816b1a0a028c1b396011a6a580c69684952bcd580e29c87a310fe178c8f7817f0356535408c874510521f9c2d89146ac030f2c8b455ff9d6a33aa97ec53925f957f631e841eabf71de4afcc6890d4d57de29c876d0ee615ec2f18d9aa3270a743bc815723251a76228886711460fe434e8560abeb57c411755f3891605cc2c155f1805a0372af7c02d046157b60d29330a533059c94c55eb996a027c65855e988fe56ac7cc55e78a624faaaf2c3f1086d578e159806caba307b4ae855e18c225652aefc1a5136d492e298924b2ac9570e07e95c2a557028c09c92aaabbb000c83293e6abb714b49d155d985463c62abcc5cb0a5a55e425e55d78d125722aeac4e501b5574e43685b10d45561634595851e322314002908b25a5574630892ecab9f14c497955cd8f46178c3f755cb8c2256a2ae4c03f0c220a6478c55c7860e0c2c11755c58a62557aae1c03d09b2149a81ad437243240d2ae0c03f243556fe1b38ae0a0db014483655bd857656c2addc2892b0a41cc2ff81eb056e08b2adcc00b24a556dea818886912b21c444a55b58576567aad9d08110da2124ad8c68b051e476aacfc6090d160a24acf80051e3156be3fd916eab5b44bc84055aba1021844aca886cab531a2478c55a78a5a56960a593eaab4714b4aaf55a1a76e44bca1b559fa5d24664969559d892a171c25e51ab82fe46aaacdc02d045156660d5959785b2426a8dcc06102d245bc05480dd033e068c8dc5531895654c2acac5b12b09564e14e88cca9d312bc0d294e9026956461fb8566ab1f0d9c08c558d9a7a4ad46c65585851241aaaa6c52d2b093d8eaa68f632b174db46b9483990721aa2ac4c81510ad561e16186cca27b1a2489e5169853a1dcc8b486a6ab0b04fc2b155838ef24c9aac0d2cf1b0955fe95b93e4a6334c649f2557d8a62481a977c53125dd55ae14c868b2ad54bbe1f692eeaaf751f445093e4a39351f429585bd02a2136c8e45579a746221a119c261046555de0568134aad755acaab5575891655ce0b595718a7e160a7b1c423085e55347d7809f1ec555be31f90c0aadb135496f51779b0a45dc6c7556ba332476aab4c285027a0d9c9ae886329f1559e2d886a8aacb060c2988596aac714c490392beaac31284344847f07da34f468792b52a0223128a9d3e50ef2454aaafc13d27d555760a884db2401555629f8130a5e314ac2de92f0aa9b5554aa6555b8956015c20d8641294555662a294deaaaf184414c86a4aaab12ac2108057083619049fe94a3936e528c5d95553a2fa0aec5d9554faa9e55466c484271ae5553e21884231af55536a7f84312a9a027c6ac54bf891652faaa6cd27086234baaa5ccf509b2360aa68c68f29a150a629f9428a53714fc94d554982a6056476d554785a238b41da82fea517089c945554584562624181523d803248f2aa1c265062608aaaa0c17d29be05e2a9fc48100720524a9d953da10a01a20d4c053035154ee29681490ac954e60108134aa6f1cbc399819b0b6554d622c846b0d7d483e907833d2133015484c553380ae26dc0ca9098aa631cc43998057083d54be0c78130aa2b0aac30e8267264608ac18395149dbb057c0ac8edcaa5b130c272552b828e05646745529892e549e2eb84bca3cf063c45d853f02ca42ec0988021015e548404488b523cd54960ac84d92a4701a488b83faa973120401c814706ce52e4034552185a20664041551f8a5a14ac68a4c87a432321c8f5551d892e125481d551b892e124c6bf55198b7217446d65515a422545416682d1241a545e1ec826b060554568498e2d05fa014c0cc9042aa27124c24a8d78a9af0b54a71935f0d1e12c436e94d705fe1be41ef836eaa2333ac695950fa432445c8ca4f69892e124c7b4550d884634927c0c5b90ba23e02a85c60d2a1307b4976517d83da45f2927c489249d531622a94c4aa0f125c25e44f3815213cc8bd550599ea343c95f8d86aa071254a80c5310fed53fe6c184331b1153f66c38d8d255f14ac34692aea9f714b42958f3aa9f314c40c1811ca9ef0c341848132a9eb) (q (ReplayFast.packedGroup 6 0x17fc117894506260d9c67c84e709b22d829bcd167287611d41f6931d2c2e1254a82951f26f154166c895051a25585e2589093057602140ca817f263a459ca1d808726be345461a8c331b3a5884b128289190e4834119958519f617fc0b6949fa28a0c4c7665379a6f24d3a81ad2d70b96527a2cbc4b11b2e40d400a8041263a021467f8da902fe063ca1b84950b7e34644328531110258dc2cb5035a6be021c2588c3b187a48341968d972876459c68c8da10a5a58d46d496170042012402b90351afa21cc9295617ac6a36a424a8d9722ce36842e584b1010a05fcb0b88af296658de277961109e235f2b1acd9722ce36842e5943b1a3214b49af8087096230ec61e920d065a11d49e7931d1afa0084249949f206b365c6d084d50b9630f461d84751146219c2b1903526e604dc67f803f228a351aaf1c16d2bc558ce24b84952a364f3c6d5562fac5e125c6d556319a86575c6d5562f88ea0fb46d58d151b3a1a24161852d2bb60a248e58865110e44f400284bd2c5b15649b9562baad63502b13c7330e5e16b2adacd9d1b3e56d4a715625aad6350ab10d59f1b4d5876161868d2c3307b48e55617a6be12c461d8c3d010e48344118867243233fc020816d287601b468c832d056605b461e8c3b228a0284a0155f588ea5422af6c36716cd542630682832a111a7634e95e7885e32f2af0c87b11a51a7634e8cb4ab8751048405583868208cc3a1867cab031de40a58564a83b0d9c4f7469d81f6331465e869d197e5074659868b2b911a7623a83ed0b961354abe8cc1263a015c65c8493097a222444388670d3a50dc65693250fee14b4657557d89aa172c23a83ed276e222434e939ca83b32f45f38be908ea5074010804900a6015402b8cb9092655f4439887510ce222ca1b93b7097a32b466085d702de12bc29c8cc9271a4512abed253080e3304277902ea83b32f423a83ed283a32b445d8caf263a3304a82c495276e14c49bc541d88ea50dc434888b276e4c74660534f892a4d3a9f3c18f271d265609b8994a687222c9db52fd992e4862974c0d1063a1c6c2bf52b380c20fc42558bb3136e066489f8245049643ac20f52838a5a4faa7b1c3b307c51496a3480d881f73d8c29280fb2bcd492e23f83fd232742a435451698ef2158284ac68928ed2efe1e58f76932b1db42bf48c18cda107a31bc02d2755170e344849d0fed0c96344849d10f503fe26c928281f70fb46c58d271aa211fc6c180fb1b1a03fc6c384a10b8618dc6c2852b09aa0c9231bcd5101f6363407f8d8709421a2423f83ed1d6a349c6c18cf50216541407e814f02d6265207fc0fb1b1a1a246c1847f1a4e0fb407f8003007a33d4a408d0f1d6a361409f852d2012228483287f727ce12740bf89b71ae503fe07d8d8d1b0611fc69380ff1b0a13542e792c310da21ac2d89083232503fe34495c91a7a010c6c1934310da216c8b440fb9b0611fc69383ed096203ec0028003006600f401f8cf51a7a03fc6c385c31d6a361429584d52566343c0b38325093635cc02b9611212a503c90443258d16560a07fd4811a1e03fc6c2852d2b020afe45082bda0ca500a07fc2890d164bf4429908b283903ee2588d8308fe349cabe84492bc2361c24d85c31ae6015cb0884ef2b8633d4af692c30a4e21b407d80ff0b6221242588d7300ae5844af690eb07e20184020803103d6360c6938d870b861b146108c2525d24b4c6c482bb057a0afc31e909b064a03cc46084fd0c6e130c5df924b0bd957b60208d8309a213549258d84abc3360c23f934310da21ac42d90832b02361497e95c5abc234f2ac0d00902a204fc67a94811a1d55f623f95ed1a4e57146c3847f07da010c345957d10ca1fdca80852b2b02343aabecd8308fe0fb496184d109aa552cabe8d84ab8b11fcae295edab5634f2ae2c4b11b0611fc1f6868b05124d0c43688650b62216c3fb852925fa36142e7852d23a6343c6c781a529021e8c67a96210b654bf60219169a2d24b3c68751698792122c144868b08fe4aac09e836719ea45a41d181731b1e1db497e53438d16360c23f92c309a21354aa58d852902122c29c81732686343c1e4813d0afa45a42f18d8ea6874d0c8e0557da686571468755059b0e343cabe9504abd70a743bc913cabcf149465d55d9876e1ed2accc85d074d451e02291b88a4b3d8caf595e72c3214948a3542b8d125662371c5b90a564dea29bc5370dc5451e23a83ed1a42357424b8689228e355cace8889110e210c43395011a12354ca1b8cef285651dc6aa542ba66a4d0c94d828109a20d9496180052981451e24b8475285635548a388892c49451e344853908ea44ac42188671aa650dc6779147266a05cc268828114664b0c68480052c2d566630895d8a857125c23a83ed0ba612f4444888710ce576c90c8d09290233ba925c17321293fe60a5942a8a4b5864af395ed0a4a34dc840886d10922276ade8bb28a4b015c6088d21182612c423a83ed00c2010c34585251aae12542e38d532c2213bc87595c3249646846778d0902ce425426184fd065a56bca07452580ae348425884751aa658442ec84ef09f2570c6778ff91aaa135429284bd176626dc15d817f034a34240ab82931cd91496acc8c11182622244458867113a0fe429285ff0c121cd46ac863d046619f27fcc4b100ae584427a84f92b32) (ReplayFast.packedGroup 6 0x37e1598d8301f60a7cb1982b3090200e41f680df0a4e562c6c684ab0d12226c46288c910d20ffc26a8d85279e53ac6c392b11a1d149e14f848100720ff4436962b1b19037e07d829f2c660acc2938d8d01be562c02b84ab0d55037e14f868901be120401c83ed19ea361c912950f2c7221b46c28d0f109214fc0b2952f06ca4d7206fd3cf053e120498e8d7319ea012424e92252a1e21946c2887101be40ba293c2b30a4e1084ac5955b29fd149e1598d8d01f658cc1598c8115a626dc022848100720fb44568d871ae613c48398d0f117650446c280f909aa16dc29350738d120a7c2988325110a21cc4259253001641ca569c0fb2c660acc9e79325053e120401c8d0f1ae62b4c8a5c14700d12b4e9928d0f0d1212041f688070ffe200c2d885c310d22b4c29693e10eda361426885e52bc5320630482b31b1258cc0ca819b0332011403095bb07e2015ca98914b1766320495955bbac66066c07d82b309020fb44568d87031e06540cc8689008a01946118c271a1e08cc29892b1110a231442595baac730504958937eac6f21bcb1ac80902b201a2b19c2b3013203eaa48c421292146a62de91a8ac630d9494d562d86ce515ab12c1691465585e344908689bf14b426f55e99e024ac4769555582ca55529c3c4db0a564e1aaf1c16f0afd57260b2853f2a5d1aae98e80851b0e05fc0c786ab2b8b14c468755018936540204cc0991a4d0fd61fa81f500613e5e30886091f2d56de3308a64ab571a24a1d5579892e56da052c0a5014614daab0c09b1a4152561b381470239165e1a783408567027407dc3ed01f6165c15984212c5a250ca4a8fdd2b16363423f805709564f3c20d8bb30d1218b415d8d872876343aa51cf37084a3ccaa4ac2b30842165ca48d58b00ae3aaca7f51dd8a5a4772a1dc53129214e5e02b84ab083645365d9824b2945322e6c695611b0d32269cb886c85670acc2cb80fb2c5a343c4a1d49528750ace2cb80fb2c5a250c00a804300824c74b1982b32af211fc1f695e919ea322434492252b9221949588f94856703ecb168943002a010402185970962021467a817f190e361415991e29287165c07d962d128626dcb1991671aa211fc1f6802f2b4e36124a1c94301f6066cb19962d22ce165c6458fb31f6a3e147db96312101322e07d85972c5a58cc0bf894322ce322c64395e319e944f623f95c4991711fcad58f92991311fcad58f90928703ecb19962d0b2e32244a18d509913165c07d962d032a066c0bf963308fe459c1f696170a5a321c0a58779227a42c4b1280572a62528c8a6832b2565250e0cd847f22ce0fb44a1829d1b0e3614298814b0b6e110c9f54943822a06644a28087096205fc6458c8920164834643814b0ef20d9c77e816d22d60c4c06c8a2d213a250ab19c5971b1558c6435908302964752912c03d244958be05584e491cf179429c88e6ac5b165c65d562b8b62226ab12d6251f763eb424e93eaac4b00bc9f5557988fe0fb47db8f851f761284abc513d9dce3c04783829d094244f2b0bc47f07da3ed480b901d0a621a24250884f110a212441596171dfe05b403682812c430d9c9ae56178146050c08d55d7801a472aad6c3bd0b5d561634492192152564a977c2b704511a7636a867c8b2f03ec34e8597085e354c211842f08ea56b4ac295d7008652547ee8d112c6636646c992ef1a7d575e21784232b0a56b4210847507da50ec7ee8d751a2258cc6cc8d9300ae12ac5d9841b0a621a2415d862d2319570e81a938323d556de34486caab5b108c218842f084236549fe8d74ab0b4f3c6ba55798a621a24ae1556ba432229c81a550582fe26daa4ac0150032063c0b19494a8271a2c78c5379810a008406a834f03c140d629684db028a158a371c31301b1165e07d869d08ea0fb42cb86e32c6640d46ae8d5328260054021931d1a6e4de46ab5413a876459c68495791aa940d62cb86e308ea40d400a804300824c74b189413276e22244339081286e33b2a09cd992bae34fa81ac6e30b2e11d41f6943b22ce40d4a09962f269e55f44438d112bb63662a09d43b2c6612bc0cd93cf263a538c0248055057611d41f682dd07825614294852d271a346c6888d0d1a3a504ca945035a2ce50ec371859708ea0fb46d18d911a261a24a8290351b3954168b386e30b2e58cc23a83ed095e066c9e7931d0352538c6bb804900aa0b7419483c10766504c25e85b503ce16bc22c90b2a827222444392d710e214a4a0946e38b2e11d46da96331b2e1b8c00a8041263a33fcad08da88dc711d41f6943b22ce34646d0852d0dc5474e89793728dc7172c346930a8b2f12c42cb8d5b0dc6005402190931a6e0aecad946e39aa650ec8b38d091aaa14b42e586e300ae353c249847507da4dea371d31d2afa355a2cbc4b108ea165c371801500864c740429093031e0aec8e99624a6f356b49db51d388ea0fb4345956b1a7e341c81ad5b7276d1b8e23a83ed22ce4de40248057087200bc81a86e31b2235dc9db930524a540d69bc8053004650ec23a950508ea0fb48e98d932a3e40d28e9d4e3057611d434582892b0a14a429688ed1a2234742e591d32b6b3fec25e558585121a2c23a83ed25ae1fdc8e58889118a219400284bd2c5a458aa82d1672876021c9af84b1185a30c46c88d9d1a264834a7182bb2c5656d411982892b0a))) (q (ReplayFast.packedGroup 6 0xe4240963b0bfe0ff4b1b8cdaac77099c312963aac7b252c034563b8902336cb1b9225199600e4240963725864bbc26892410cfa1034395563790da21a42d8888b19ce175c3b984bd08961a9aaffd32300724b0c97784d124824bd4320867cab1b12049128ccaaadb04dc03450958e5a1cbc3f7499582b23c0a312d095132a362431284331b0547468e881e88c4b265484a8d890c4a0a54304948f80721204959d4ef07f9189614a8d890c1200e424083fd10de20241ef80691b0a04dc2f481e92bfe18942bf50e19fde43828e8c0e703c945962bf81e90c4b18943f85095812242522a8c6892a0e15449d15095932a0a5484a886d0b62459467050958072270c670500389aa136c77e4c97892610bc24085cb192e52ba4cad00323a24acc14a948f09020fb469e89950bd242546c18d8510ca55b24cad48f1b1a34f4ac692df1a7a523c6c68689094a58dc6c2861100721204268963b118a1ffc354899500d158ee69e908b24a158de308803909020fb4b1b961125bd58de436886510de16c43fb88090d52155c034558da81221b284ac5e70bd236346c390951b0952b69288d8ca91f0a54a568421184e308cac5941f895218f4a4793ad283e410aa56c0391a7a1844840886d106e212434591db04060aec1289196a56733648e8c091231602448e882512006120466882a52ba1474680183df01223344840886d06022124ade5003852a4acc801826723a202446138c232b1a00e42408d8d0bd20f7c16594ad060156362108267291e562a8e8ccd9231710bc66d4ea5a46e04d2751cea51d5a10947514ea5885e108c752500384ce0f7c80192b323164744ac65633a71a13e41a051d184ce0f7c18082bb01221a2c01c848107da3614930877902be343c03488070ffe200c2d8884929fa205435492d10bce4c940c983f7001a474467a558d807233749fa8ce4a31756341ef826706020aec01c848107da1a2c0488d8502be49840348d0f0ffe23d46c384a32315563666e868b2566099c1ef803909020c0415d877902be49840348ccd100e201447a85b12106337c354852b2b214ace13383df20064acaab8d63725854aceab8958d256617a413383df0072120418082bb012252b69308d0f0a7e0594a0081e9295a0b94195962b2536043ab15c8b5077a1fb2959c61704ce17a41ef8785007212041808fef05760b3c0488c2718461a2c9308e272566343aac6c26707be400cab880911b0a5634b08c4d51b05563601c84812b19567e01c848129de52baab8c26707be400cab8959f2c223362a92d5251cbd58462f483df04ce00e42408978abff1db4addc68b249525e666d83010576498466680630a7e0594a56940103ca07a41728193065607cc1248cdf021e16fc02280a912f200c2acfd5710c2e099c1ef83011fde0b3c15d85e90f0a00e42408bed17e2389c3459261199a4ace0b29401068246f43a2876d256617fc925557184ce0f7c8019570a7eb057c9fa558da58653be437880929dd55c601c848119ba057c034880310d24b0c26a8cdaaab71844840886d106e2124ade830129230944101461f8c3e1c6c115548f895218f47558683275a016c3a28341283f0b4c3d286d8a7c31a1434185f70c514ace34e87eea4c30d9c0a3945726fd322e12482449903015c20c489d9b2210946bb4729807215ec2c084d1026e548a393c7270e521b2215acd0109b6368a0a0c1692ae103ee897950681bf037c6ad80df1aa603ec14a8c8101f6037c15a842f090200e4677943710de21a4404888b00d24edc09b81411aae1e6c68442b581f60a5407d80df1902322cab0842f090200e40328d370c224204ad4886d10ca21bc6ae884910e220240348137113a304c608935f010e45ac258920d1a9e10e415a801500924de492993e0856b353c6098087182212c49af920d065a4c746ab8501056a13c457b4c8b81f60a540228c81085e037c07d848100720fb49308c1318221a2c7a18d591916015c9e789b71aae06640ca818f04664acc6848313020e540c43292eea7c3066c6ab52ef890200e41fe93e10bfe57fa645cc8101be49846a784930d163044609842f01f6120401c83ed25de21b4432886f10d216c43fb880911161a9c03493b70aae355c6aa84af03364c740d494e30042015464552efa4c2037c64084391a9e10bc07d94af1aaa05bc45d8d09028e2902930cc8101f6037cab0513d8d163d0a839d5bd29c5322e0b785e5228a0ecc0f24c8181be3542569c86f10121aae0a980688a4f120401c9524856701a42ff9260853f07aca5c40df8566362cb1982b301f6037c6c185272a9634f414f92de8a4f1aac69e8ad32922149a569cd3d0c22120401c958d119221a41ff84d51b0a4f3c45d8c8a8d57562c69e8527a1020a7e89e886c81bf0acc6c182b301be03ec14f96330a4e2b4c640805709621aaa640d491096212046c38cf51ae648944328871291e1aaa569c0450a4e037c25896330566308c613808726be48348b5832d06262b4c02b961121d6507c27e4ad381be03ec15996330a4e021c6118c2709624d7c906832d1b0e524414f8065087235cc28084f1056e2bda293c2b301be524425880fb053e58cc240803900ca066c98e8e2d03524d7c6118c27002a008c15d92a52b3e3624119852719ea4894a87886f1b0a2024a7580690282343a293c31325dd) (q (ReplayFast.packedGroup 6 0x364aa43c267263a4f3c00a80230872521c11746f985aa538c9af93af0df21b723e5c2950c4a1a6c01c80650f960b5488b8611210221b441b82b929220bf237cd2350df20dba88bcc0f181648d2839d529225e48923e5c2950c4a120488b90730f72189401c86892b5218443e5949f115a350c69e848107da171425e8d3f1a82222444388672562489468388bb19d91f2e01c95a90c221a243dc862509020fb49e789b71766350c0c7819905760bd425087990f6a415c5c988d311b244ac96b888f2bf214c43e584bd1e3d445e14a86250902445c839cd490c22420443688690b62212444590731b5636342e2956ca22f0a5488b928ca93f3de46a0528d88722bf288bc0392b5218443dc8625279e26dc0cc87b52992350a868c5c509793de62f2931d205e066c29c84af29c6014c27f85af05a23de27cfc6110c123e7a767c481232a445c8c84c738c221a92638cc7118e60d021fbc4a107ed1a8e3b895f88c4b189476786a31b1d2656194832b065a32446498137132a0114a4f46a39d9e4a3486882950d461894a7f8267084200e4240958b0c7a3aac345867f0d06008400a85ff24821dcc35488c9119e21a440483ff00d2134409b80dd2a954a36767928d29fe1a8aaffc67f0d0a4c8c31f874b0dda0d02946c6a321a23b3c69e82950842562c755801500921a2c308803909020fb435291ed1192233c41a886910124b7c03484d12a9604dc94650d19d9e36343128ecf1b1e3b3c66c84a50d120a5401c848107da0b2c3b9964321a2418c46281371016422c3fb92d104fa14a4005836500fe05fc0988d0eabe321ac40b80c28d0318a434052ad8e3e4ab2835c09119c13b3e3518727885e50f21fbc7710d1212041f685bb0a5651dc99388c507ee574a351c03909020a54351860907fa21b42d88609090241aa351c2950d461c9c31280391d9e403eaf880910a4e403a767cecf1cca1a2c8e355f181223c0aab8ccfd2a1e367a8ebd1d7243130de61c8c37068139be94284f9083d1a8e3938625052a39bc0488d8f0072120476386090d451cfe28d873e9d8f02446c44e6f852a00e489e8727052a18947678e6f0d161dcc01c813720c539be3939571052a1894767868b0ee6011401c90d120c6590c464815f1cde21a476380a9253642ec961819109a222d406b81d52bc5574e34486a09e1b057c78655718c4a55c40488d8f0e4e00e424082952b1a1a8e1fe886d0b621a8aadec72f0db11a8e3b986a2ab1b18443048d44aae31c9c01c84810d363a0c1fe886d0b620a54835556d8d4a112c25e401b805a006c06e4f0f82b2057c78755259b32149c680514581524512a72ccf52a1e361297fc68b238e33d2870d0e11da54bbe34491c6a1c3051c87052bd8c22574c84051c78ee6056483150e180d2201c42d926106ce0aec95e83a2a1134d4c36e4ead86264a1262ec68b2c85316e29f879322dd252e4a584bc8f2f024469e4727852a189439387970122363c69e861100721a2c3b9924a8f2f1c9c31280390f2e39fc308908110da20dc42480651cfe524473f869b2b7a25e615c82fc8f2f00e42408ce719a2336c30890810bae3c64434844b25fd1c9e39387970122471a3cbc7270c4a00e424087972a4a3ab23cbc48119b658dcac647278e4e18944bc87971b061a2c6c78107008a099c01c8c5d1ae61dccacf924b1b0a17fc0b78c5b0d091e5e87089790e4e099c31280391b1e1dcc844862d0d16492c2ff868524821e5c86592ef23fa16123cbcc230e621dcc31e87971b1943864bc8cd898b749043a5822f0e2657c24bcc0910e4e316c4bc8c5b020e011413386250072120466d963707fa17fc991867f0d0a49043a5822f0dda1ba40f9916b1fde193a62dc2670c4a00e42408cdb2c6e0ff497785ff290d1c9e3128039087257fc62d91c70e4e363c62ecc270d16308c08290e11b1a4fd4b218d8518ba343a8e3c0390902552cab88cf48f2f4fd4b2190631b0a343c09b853f28023172393c439007212041f68d8f0ee64224316863d1b1a1a2425293f50d4e3c64b2188c51192183c30188830fee21a439386c925861e5c3cc84c1184214da844c04504ce00e4240956c98b757fc21c8ead18b6422262ec16f008a471a62dc6251d7200e424095250ee6317462d8045020a438475b868927ea418c7578137028e39a48e3c0630a7e471c05494e4a1c3041408382671fde18f4870916b250a4302b21c773028e418a844cead00721204a9286251d721dcc01c8481008a590c75b86890d4e418c464814710d239a496184d12111590e02282670072120431e956d8d16492c2ff867d24824bbc117886f005a2024ab693aaabff10e4aff809112f150be444912b2bf125e631280390902336cb1b92c312f21364665497984ce00e4240862519b658dc96184d5020e04144bc81df03aa0c0415d8cdd22de4984666497984ce189401c848107fa4b0c2ff84d5264625e41e98ce70bae2c3c17a8bed250a50bc1a04979807212041808bed19ba43844bc55ff812257fab20d5292c7f2224895963b8ee657e2affd63b04ce189401c84812c7e07741e983d919b658dc1fe92250bfe57fc665563f84ce189434d803909020c0c1808cdb2c6e4b0c91284d5199600e424083fd0bfe0fc402292ef2482083c33e863d0c82104417283bf03c205bc063878f1d922374018563b8c4a) (ReplayFast.packedGroup 6 0xe47a18c368df300e4345955b00723d0c6a2434787a2189415982d5223e021c1fb8039052a1be43458861060209947a1834690c33d0c43046f98c4a0fdc15983d105aa2ecc21d869b02263e7c5d543d18c4a0acc14a82d51766021c88f869b00720f441ef919704ce09ac620955b18150f4631282b309620b54a71935f07ee1be434b836f0db21cc46219234856700e414a82b307a21a2c7a18db087a30acc1fb83d1132a099c8cb8db8988310e439443d185660fdc31282cd132a099c6dc8c5d07a2310461f8625052a0acc15d82cd05a2483423080390902549493092311a3531764ca82670c4a0fdc14a82b31b720f7c48482d1059a0aec030869b0072120403284ab279e26dc02b818f032a2a549308c70952b0fc43a292170bd207542478363041e08841118313006219f4058863b0dee133434c8470932b0acc14a83f7007236e41ef955b1a9121861ef83d9068f329c654913e85670d1c31282b329c62ecc14a88ad0c4a538c01c87cb10c2063c716845508c2479c918957090c300e43e5848107da418a1a3c6250566538c5d98295115a0d1c13391970c4a538c34483f710c2063c716808308c20084918939290c312041f68dad202634721a3c2b3052a1a6c032834707be0ae417f47298332065489f90590dca1bc439686290cf50ea60af81471e710d1e1fb80392b96352a159c2b30c4a0b3414a88610c9a10ec1fb872907be18941a381fb05760b9c1d482f315f91f2e3448f4287531a240dc80391e862ec45c18abb04761f2c874818f0751218614a82b30c4a0aec4db818f0f9520f69308d0e8f971a2401c84811e86498468b47298d1200e478c86091b650d1e34480392b1a3c62159c7cb04ce07ec31282cd0d120a541fb82e7228a3e5c1ef82b3068e0f44394883d0e621cb421c8682907b189416882cd007212041f6883d08aa11848f3923129c920f6a75920d191a4a346474729857600e4240872924c2319a394c48100720aec63282d1059a0fb4906913f08aa118439492611e764a3479c472987be00e424083ed0bd20794394816f0eda445c870922524c23cda1e8c32f13290d1e32882bb037200e4ad48feb0bfe1cb43a2843917062aec33f834704ba413441e86fd10c244fc1e883a987522a52159c3df04ce00e4240931d0336179c00a909503ca317409b82b32b8d4dfe9e294eaa51b4abc0af937e9f2f18941fb82bb1f2e063c01c928d27ea00846d28085278b11548f35393807212041f68dad1a06543cb1c8da527ce3472946c62505760fdc01c8f9727ce4fd46d251458f96099c31282d105760a541fb8039090212ac9e79531136e063c7cb83df228a471ca994c65a4c231928e3d26117f545163a28feb242e17a40ea83630626539288bc86510de58d4af44feb8072120424b95a90bfe19f4316957911a62364895888f2bf212f43b685b50fe13e5e01c848124c234724cac7451329317616882cd095e179c99f920d08720d8464a47cb80ca1a6c15c87ca932b10e464a48d588720d8434247cb8f960a5494647cb85760a5434d806510820ae43e54841a10221048be47cb8c4a54c42559517181654ca2aac16122890fde2aa87cb07ee53fa2aac3f70f960a542aa8625007244f488f818f18ba3cf22aac7cb1b1a0fdc3e5829511aa189401c86892b5217fc30489951fd612742aa9019238e590c78188bb1e7926566488c9309564f3c5d9953320420aec1328799094226549c948d580723e5cad48d8c8f970fdc46482950f96235431282d529c62ecca89911f031e0fdc01c848107da1a2c7a190639b4e345c809c531028e4faa46ac4410f7236c46cc86090e6e2eac8478bb4919310c42178d948f970fdc344803909020a547a196411b29166e1a593c487ef1f2c2cd862511920fdc8d2842127fa504a464d1a5279e404a2aac771007212041f686892bf2418c46288c90fee21a42aa92c28f97166c3b887b90c4a00e43e58267052a235488b8439290e0b54258911f26be1be418081950d0e0f6492585ff2bfd521e2cd829511aa445c21c87710a9a1ee434d94870bd636ac2dd878f1749521e2cd82950f961dc43dc86250072521c2ff95baa22f1dc431293cf136e2ecc0c782d51b5616eca9f8d1a91ab166c01c93f48f97166c3b887b90c4a00e43e588d5293e12c437c91170d0e5326308924aa93f1dc495e8d4891ab1dc401c848107da1a24ad495f90c22418c46285b1026e0524a3b888f1a8651cc3cd8f1e8f97166c1528d3f0ee200e424085cd09aa4b0c03392948b371f2c21086250b3622769fe91a48b371f2c21087b90c4a12041f6889d20264694a098799095626dc5d980571902106c34484a102fe063c15d84ef0c5a415ca1d88d51a1e22cc2e2859aa82736342178d98a34b4db4ac5842f1ae9404e6c38f79885e364a44ed3cf1ef222723e5c7b90c4a00e414a87cb04ce404c16a84b1223e4d7c37c8bb30602065434383d90872581caff5013852a00e4a0985ff0f960a543dc86250072521ca4f8dab234a407480985270d16590c78388bb1e81469624a91a4a93f1f2c13386250f7217fca4382950072120434494c90ee6471c353949f118a12843cc888320ae1b2415d862d176631faa64c6250f7217fca4384972921469624090d111121dcc34591a4a93f405c78088bb2c863ceaa48c481292258fc8685491ac82))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc1488c890cf6120401c8f19228a1e74401886907f61344205826704c609ac8bb82f305f246e46118c270a4946e63ce87ff20ca122423585290d7215b40f28d0f02fe5252292c489007212043ce880310d20fec268910d0ffe22040b7857d0b0616d484b852522d607541e28d871a1e1e5425181892c2545de78c848902de4cf435d857d212e1494a3481df13e11e76240803900d2051c687440ba64605bc3ce867d0d0a10e431d840d0816308c8bb846d08d648ca8bbc48924fe160c3c0927aa28b024433d513d8892112c0e5511783da52e233dc67b19c1443629c816f295119ee33d8cda8a4b48bc29250e9890200e40af953d21c31dd48cf4f1989124a6c8b783bb18b539a60c18e6898b7022445a86930d7119ee78c8c890522333c33d84810072337426a8af7a9de0fea33dccd9090200e433d83fb10de21a4404888b00d212040a38ccd264a4edc66f467b97da2fc40b78489090200e426890e10872432c249867b0bfe185430d83fd1c4e21bc2be858310121794359806919be051c2788ccd15ee5004280467b89a205bc24080390f3a1a1433d826304d618b462d8ccd028e01a452187ff0a0e21c420250e197da2fc40b78489090200e487085ff0c2a186c1fe8e2710de21a42be8809111617a40348ce7028e54a46668ce500c649ca870c16f091212041f6879d262a339c874867d04ce098c1358cd103da316c66694b919ca1a3c870920298b705bc0548c5aa1d318b431e8ce5092e54a43468889111e21ec46c8529273e15f42f28cdea1c318f425486db05e619f23cec16f262a12248708107221a4c4c3ce50e1a45e513c06c507188d6160a765c4971d95418e1d883009fd70ff48fe849e991f1dd42b44c898276323c6444f9f8152058406a4f97851a347a79bc8b50d753c6604d8cd89cf71df43804d818122349a653c2bb05f932561468796991f02446c54c8d851a3342644c13b19c531c6438862d00921022633c0911cf531961a08ad3060231761db86dc95a70b3c5694c438e621cb43414c41860e0c2c1144ad385a60d0254ac1a52b5a53a24cac053076a0fda47fd59f1a5123560aa814d19f121860c0872890b304cc05787009083410c17e43f7a6460fda3ced0710e961c4c2c146ab808a571c0118053237505068b7929b268205022cbc1a529bd0fde11782c9860e165a09dc1950072120409d82c91a4e362430483fd10de202414a86aa859304ec14a8195007244f404d8d2e8277065401c84810592349c14a885905920fdc420813b213635cc0ca8d27052a1a2c3ce8d87007212041f6815300d21ffca80947d1a1e45bc6c2413b8592065469382950072120442c817f059206546938295027634f43ce8d8707ee00e4240804502a601a440387ff10062014424906510d2420c43092c327ca343c2688d85015205a40cf80d701ba0c4c08848418592065469382950d161e741fb803909020fb415d82d51082216667a814d00d2200c434954b258521063558d8d1b0e201c3ff884929fa4ac413e8d85107b58c4687413b80721204840886d10de21244048069027605540a68d0f1b0a33d494d836503da4dc23cec3f7095e1e7471682c907ee06546938295007212040bf81a51a1e04ec03488070ffe212483287288f3b0b241fb81951a4e0a543ce8d3d04ce12bc6118c270072120415d82cd05aa0b446c6883d035202141a088410626539467a854d0a724bbc93091771a1e0ef4a7448418046005401c8481045e17fc56983fc907b0aec01c8481034a20f23cec03909024204437880900d204dc09d879b1a1d1dbe15d917c8593026c1fb8295032a1204164876f04a2099cae88d1e8edf12c416a81951806301c01c876f11921a2c8ba8e2d0602008c02983b506820d3c78c801510b11dbe16a869b00ca25e2164c1951a6623541fb803910820a54ad485ff0c2234942498439059252444ca84af1c590b266948d1f04ce19441738d3506021a145948abb0fba1f94a3382c70592095c5dc8ba1176e20ec2df876f11fe1e724cac195007234cc34496432c02524246ac19507ee00e442082952b5217fc3088d1f0902265416682bb04ce300c60393f524c234ac68295af015205a418988d52755210604d83f700ae45d40ca8d3317660aec14a8841132b33ac2938d2890831a2401c8295032a210468f8c032a62120402293f524c234ac68291b9253613441b28c892585232602a956e90c3051c394c36726e2003408c462590ce49321fbc62507ed1be604d8d348d4b02446734625832a06ca1fbc19507a333641a3c08d1a4d0ace0488cd0832b18940ca8bb3234a0aca0cac19505660cbe46494fe832b189416882d5059a0acc210869b00ca0654133834707be2424140832f007212048d282bb095654c44db9533031e471a197c061065a0cbc3a28c9509564f3c4db8057031e2a521a3c62505660fdc240868b05aa0aec6c7842107da108c6c08db909564f3c4db8057083636b40c7862d287634720cac6250566065414a82f30d360d1c34d86ed0dfa302c3148611162d0d1e210826b059a1ca44db91a4832b189416882cd0566108434d8295068e469425593cf2a6226dc640819509fa1bac37f93e10e8a48321a3c2bb07ee12046a5868b0c2256c484588c50d490ace1e886250566447c0ca82d526be021c1a383df232e0a5437c82650d16) (q (ReplayFast.packedGroup 6 0x23e64108025080223e421d809b084604ec23a8d3119d60aac47d894b1a5241cc4488d34929734bc317842308021b14a058bb091f70a44a8848f99042108c012809b0276399c698483d8136348a192c47b0649009647c80a111f6009441e8401021610e42118475195a32f42ec80fd2c5241cc26c89af198233244d585e309cd23ee6588025813620f47cb8423027634c469495110912009247ccd3d1a3e026c65948d588ee51ca351c47928e63fec35148918f0e1aea42dc183257e14c4a4a475386421c7c3a94777893a0fbc3469249255e1b24294852d19821e5465784af034a16ca3a9d44f06420c641a8867d0dd20cac3274025885233ac23d803723763e5c03488071002212444495291a6a1e1c0f694df20c20d9c2ff8d050d72118c0124605a9da34b2012c061276e009469643258b96252c8ca40a5854611e424e83ef0852176444884bd00122224443912b064a21c4afc889b0ea6494c3bb8605014921560f695b126e20aec1b29539011520f66b188219a4613ce04d8cb6814320846b184f301411dee1b294de8b2f028c1b387f5108a537a297c28b134113ce24e83ef1a4e362c24682ad0d1a01cc0388015008233d42798d8508fa47246c384af29da0214687817f23d513ce09b816b1a1e0d0e14581fd8622028c1b394df037b21144238815104e3cd40de94e48143358c05081fd06850e861b294e886d30694aa08a32868732ec6938d8502aa120493788070ffe21241508481093a0fbc36294fd0d1a445ca6f87f71a1e0d942948596858f14fc94d816906ca13cc47d94de83fb02846b18d27197612040a982a124de201c4249117107a537a050cd6303fa00fc67a8cbb1b0a120426d8d851976349c46a8cf502fa0c449378803100a205484180c1240202840518d871a1e15140d2812e83fb358c41081fc84b721541d041fd99ea32ec2408d27029a00fc24e83ef054249bc40387ff100620dc424885b10d2488c34681ed2972537c8be87f720c2343c1b2836905760b1c30986070622080412885291b1612246108c250a9a0b9c18094e9078e361c0fe852f0eda1ff4a54883b11f2118c12d877b1c5a0d0c3dc83e4a5cf07b441b884904024b9c8be55a38a561a3424e83ef1346472c3b682bb2b4556b60d29558ab4753148494821904234f24d0c36729bd20866b18611007e26843448401234a568c75a82a31042492aad1c401234a04ec65d558bab16359a351c4830d45562e24195a31a1555c63b895d2a90b122c03092cf0a7e05aca4251eb8a5a481c8f549a19342349a12ac34b04a926d60ae89a58ef215a24d0d5711342360c67a8401087211fcab7810b01fa00f491284d9255621ac4d5881709ce32ec0a78991018605ac1888f1e93433f3cab7810b080226824d1d2af114246a24d0cf8b1de210e407e831113420c8418c834f0dce1c6c19489a5011226d41be89a2aaff10946945571aade04ec6b1556faade4db46b2556f884a358a9f1c3652b914e1614793e29123176407e84bd11225392842c15b232a42149c253e38d16182c9f184bcaadb14ac345957eaacb0d9c573555b831e0214aa2c461026954f629684832abd54960a3926f806e49baa8cc863230153d624384791c3953be05194e4a68711e4ace526ba30a2282216c42b268610b4935540d8d1a50348be534390ea4d0aa72c03b029e0c4405d40eb81d61402a6fc1ed298152b62f88bd0a80f14c40a1836703da1a341459407230152a635c85ff287541860ac831120c201a208dc4f103065594298813d115e22c44118875192a046a7b2d4ed02ed217e14987288e1b0a4c3e5436b814604e424b886d10ca21ac43488d920ca4e8c40b888b1eca55e408c85350a6602ec05e84bd0c620dac38685dd10bd528605192f2835312bc0d4549fa6e241f41c1924aa85700fcae54c47807e50aa378c6f10c4d31166238c450681525641188af0b31524630694a0a58b00fc962917ca90f21a41ff4e43886210bc721543b862208129e2c47508fa38ca9c9c497092a39429a0c13d1c094c4e188907ca1ff1bac87f4ed5828e057c76a52f9a9b651a435d52ef8622511293dc59f09f94936834917c8d031cb439886e50de21a02917c5d329e917562ea901686931bbc1a451bb82a6056467551b989c202ac06b4abb976a2ec432d8abaa36b12248da51778df6189a8a2c06924c20d9c40387ff00f22124832911d8232047400690cb88a209fa808c07923393d2e0a3815f1e95403e732923c9d7f4be40994e6584ca097c1a04b1190ea2112131ce651622098c148900e9ccb2c4475f8b1104c619ec7324ec787fa17fc35d4e678556399a760d11d217532560049252991b091412483409623098c5888c8d19ea149c6c14c8d8122332c2938cda96232c441318281191a399c64a4c8d85023234733c2670c3a55149ea479386561e4a588c263162204ec73382910122149c8084e67827602447824b118276399c09d8ec10cf70a44293426384c63b1c33d4af78a361464588479da4a2346a3c9c32905c9098e1318291228a3614b08848100722bda292c0a902c204ca205d5191b3a17146d243478f2604ba131c67b04c602441a342638522322433d8489090200e413185ff0c3a185430d83fd10da2194437884910e220240488c23184e34f4713879d1b06018c9928d87093e432c93994ac84c7) (ReplayFast.packedGroup 6 0x348c21184751a3e33ac0f686c506220a2c83e860d1a5e1d4c56d40a580a20dac63c8d1f051e348c211942a80a30dac63c8025014a181c0e480511ad610ac0e28cf0838f11dc9ce8889269d071624e83ef1ada1a3424682ad00e201cc00a84df1ace174c23b950711124e7443d8d690a5a53b46854051893a11d4211803f00a233fc67e82ad0d1a18bc30692230cd221b412888d9194e1b2a028c03f084611d41a1862f23f6183491192cd038e0024028886d10ca21ac2ee85d90b8e07143fc8871102e199c93280bb017a0d1444b8bac868711d43648daf091a01c403980150686367c2e98c5f2ad6369ca768d16868704dc0b583431a2d1b2614082ad1b5e180630692ee839312742008d45181630346048ced181e351c69c842b0c0212341568475097a5674038843b0bba350c0e480151a9623ec1ed8b82814b0dac63c8025014a181c3bd8d3919e2359c23b81510d9235b424681ed0e1a01c400a8f651ad20a2cad1477b8c0e02941b58c79004a11d43bd8cff19da1234156807100e60054145813703da33e4ad1817729da33ea3bdcc79084611d424e8b11004a31e41b580a50c0e108c3bd8da1051600941568c7908460dac20086c50ea60c4421c8ad48ef711d46a38d41091a0ab42e98c5f00e255ac6a1801529da341a303c36b014a31e43bd860710410ebe23c8689093a0fbcac5828f25d212bc2a283ae904331e41b580a50ef612744108d388f3711e42e9879a904311e46b385d3051e1e6e3bc942f09791dee211877b188e33b23bdc42308f212745888c471a81029663c85510149181e2148d648aa310a42118d64814b0094245836b18f2029423a84790e1a154467844df826e05ac1a18d0a83871dec09940a5804a0dac63c80a519da33c4145868d17e62fdc245849d07de00fca158cff055a01cc0b58ce906ce537c422884910d2213c1fe93730bfe184c30386bb09be425c2ba85d915c50296012848b06d602940e185510e1b01cc364c2ad1ad9154609b816b1a160d0c69c41c3814a0094245836b18f2070c0398281055a351c0a7855103fa34622a8c79b1b52171cb148d96838700f4052802506d605ac0e1888f0aa21b2468c82ad06220a2c97346c9826e0d0a2a8c16b0aa1070e012816b026e0dac63c849d097a17640e381c30aa2344405194e510264194ac745519a0e4aac69f40a5804a15341b58c790aa234e460c8c15014a35922a8c48b093a0fbc364807305021544444912b10ce4924afc93a70a523d9a2a8c2812856053c25e93430b6a071c0e18d430aa214e454a46c9893a1b244448867210250dc69f46c982d604dc24584bd268616d40e381c30526154601e942b1a86341c29c80a306ce046441488250b62205489395f886d731e401290ab11ca11cc245836b0d9233ac2a884231a45154669883ef1a5634bc6918c0518021824300921910da21942d885508d930dac67580250552010c1338c4106d62394245847318f20fbc6958d23180e108c90c93f310ca34d49578909035234b21b5c02511ca122c22c847308aa42ac63c836b093a0fbc6788cff19f2108c34485d3097a2224443939d10e2576c67d8ce90d9253b42778049080d0dae01288e509161164239845523e242ac63c882127520dac6b680fb1b410dae09b849d07de1c341b585d3097a2224443886724324bfa1b5c689093a0fbc6b38d9f185630bc689803d0f96180405195631386541c43281c7038641941b5827502311c3638685d3097a22244339219075d1c366b38d9f007a1c32410c02511ca122c22c847308aa47c48558c791042108c6b68177075f1a346b3877905264ba4afc81a529d22314716836521160eba410c02518f242ac15488e50916010c1338c41104235b46d08c3d27e6317c6db904d1b51208601288e5091647c424e86c50d1220840bb52ff9ace576c68552fd8bba174c6d24b118ba64bf2410c8e50916116423984550552010c2008293104253b40d294e90d920124716836509de0aec13e8b11080d208614992e9104200f4b03482184ce01843a8923d07ea2082974cd6722a635a2826c1a9121131e663c80a08b2f07b42cb40a1814234f263cc025215631e4972904d19e94b9620091c9aaa2358a826cd631b1600f43868d8898f333d4693904d0bfe0094154804304ce3104472848b08b211cc22a91f121560fbc8e48fd718f23f4434492e5035224247ed9571118a422c2e1852d1e5a0694a748e2d06ca0a4c1d751c98552010c1338c4111ca122c23990ab184e362c6c2868d232247244368d870b6206a4ab88d8f1213099c48452e5826e0fbc7e9877913451b260d286c929d14136200802504ce010c03082a9247a1d441fa86c511ca1154410d093209a31fa1fdd5f107f50096410802519752a562578a94a57f0d4c97446c9877a16ca012c821004a10043648d630876554409d91eb1b1548061488afaa3d70aac47cc29115f91b26410802511f21b22836d36d02753feea43880298430a9c97f48f9a6da04ec7338d8a8d9320846b146018d1a18bc01e842308ea12741f78889111e221c433924911b221c49b983fd286e130436494bd24ca137430087550b2241b207dc4750ba603ec90c482191f220846588c211959242648482fd059a0f52610c42308ea3084612c88910ce50dc65e4c21893a28ce25e894b8bb232f247dc4af25c9))) (q (ReplayFast.packedGroup 6 0x137e148928c891f12142408fd0890f122492e87890d750d0e30d924e8237099c155861d27aa08ac342878928a5003e08d800f004a0da20f5c1eb085e10d46b541eb9aca10c46ca414d9ad210c46d3411b801e11e424b814d0d361b1404d811b196e32f41f685d9085e12f44438343091e32fc0f595db195d0d0e65e842f092e11e42ec84bd1112210c41186892c4a32bc09e829306ce09f48d5872883d70694aac850d21361bd48d8411b829a003c04d8cb719820fb40f58cbf02361084abe8cbc823712ac23c84970d123204277811a83d7330465b83ed00ae0fc423c84970d12018465e842f1466181c4448887008a210c9588caf01524a6c018836503d60a4ca60400f804a35cc0a6800f1975046ea8292f0801f003c6b182a702a6121c6118057095654c409d8039068610840348c810836201c4028d8309f213d431d86410b62420c26f8d8f07aa046c6c284d50b9e193a08dc5e30f0a1dfc279400f9b0e0a9c0a984870d121a6c6b183ed027600e42108069100e1ffc2d8800f28ee585c6878d85023636222dec057095654c412f82650b79003e83292b1001e4a22327c157134916f695080848a1b12ac1f880610a8a0694aac94b108e113ce3f887ed0e8a1e9c1a0411ba2de067c94d8309034654c4821816900ae12ac640841b09fa190437584e10236451c9f0936506aa036226fc487054e58ea1ffd2090b050ebe2fc86488743407c2de9026868b1d141b1414d829a13cc1a2809b19590da604d8cb8868b125c1a2809b2bce3094519414d829a32ec6b18343a9fe04ea0a6c34319ea32ec6b18d3d029a200c43494391b0505360a6803528910d0e1a18267068a009467a8cbb1ae6309c6118d63006a308415380690956015c09d8d8f1006108440a88692a96360c1ff80fd01fe17fc68786850e8a53ca1a2c47f29e90d0eaa4814f1bb1046e3fd834105a2022a012c3ef004a000408d8eb500824ae46938d2b1a6211e414987792bf2231495795db2c0634b20e1c5cb0979046e00084011a4e32c4691811b1a6200940e1843b007234bc215862f08f6100436283431a3e4b34911860d10da21943fc88710cce49942868d28868701141a142c78b9634a20e1c001038634c46588d2708f6009424e83ef0802348ca8683451a3e3e5c1638cb1007234ac0af8069100e21243ff868d222e4a34a6f87f71a0a34b41b2852906d10b1e01c8489222e0b1c6824345800232c469181c31a62009420086c50cd20a4447f8d2a838700046588d270802348c08dd50d0275028631792008003046c012804125723ad424e83ef01420d149d480011ada368423a81570ba6070c25e8281110e01b48c481671a3100069d4849d0c9e359c6cf829300010d1602092b91d6a12741f783451ada368461e8c3b08ea108c346815703860a04145806d1a8e059c68c918906ce01444438da928e606a44848db68387010495c868d1d6a36840e18d190a5a0d9c44292f310960034a6041c380824ae43468eb51b42520405481671b5247c4857935b1a8e116442481c2868b3ad424e83ef068a108cac583af1a720dae0b391f0868b193c23c8eb51ace30c46168293285635048f882a902ce344caaf85311b3a06a448492fd1b4a58fc25e40a18236009402092b91d6a12741f780a11b0a362c8f8953d02ce343a08dc36b02364ea4972411b86d6046c1a2809b196e330c65f84750c5e174ca838889111e221c46c887124ca13bc3bb434588020dac21d80250d8a32ec0508d631b1201141a2436b88020dac170809b08020dac8d28d6286d7046c1b584f302360dac04d811b06d6009426f86cb02360dac01284df197e174c6598cbf06d611d424e83ef0d1a07b425e8889110e210c924939d231253042948cc1074232ba26fc49d0802026c65f84df198a193e149879a89bf099c02286c50556187411681f50c9d0dae65d8d851ac60a4414fd59f1b05046e14f811b27520dac27993a9013632cc661803f12964b321b5c02502360a7c04d8045080210ec3628cb7198618bc1b5828104e62ec21b5ccc30c5e10043628001198a0aac1398afa80031f2cb0b8001112a231208dc29f0802137c3628401004a0a7c1b586690236026c365c28b1965046e14f809b0d8a1004012829f06d619a424e8cb7196611d401f811b1992177425e88891086219c1fe85ff1e322684657411b804a0a7c1b58cb70d8a10043348cb3007e11d424e8439197a176408d85ff07fa21b442494df06ca0d9c94d8cae82371e1c2448f190d72586c657836702362d942f18cc08d93186c4e046698912011413382ab23ea1874348822d0c9f07cc3278c7e86d70dac04d8cc486d71274200836b09be181e303866902760a9469c466988f232dc659908110d2222c5194607813632dca158cb28b8f108c09d436b852610041b584df81360b821b5c09b04ce11e4344849d07de10041b58caf027a0d9c0288cc1197a10e42ec96411992178c5d0436b88f21274200929b2c4a0d94660959d1112221c895884310e2226c9b885ff001648b463f429f804a10043628cbb0142358c022829f2aa210ec6c48345827618bc6c5834385564804139c27328160fac116429f808a099c8368d8b0556187478c822d05220a7c68741c98516476a0e2c17f2339029624093c480a314c490394f8804b10040128c7906d601440528d31055a) (q (ReplayFast.packedGroup 6 0x553c6b552efa106211a831c9450772418a2fdc2470bf607e24c8c945011202a42a492649157072c45540b98396221205bc28f238502d605b80b5017102de4c880b7142518ee31d8afaa5d7109424f52e9854a30ea829c2d920a5131e26384c502654b9e431827899030d44a344b3b860e0d441a04b338cda484a597cb2f06fe0e641cb8a2c965f2cbc507839d16752cbe1c3838514352c361cc8387165d2c262788b46950b161c8a18b3295072a0c5848a850b262c52541cb0d1506162c5434b0d8b1a163c5864c7f86f20e4c1c58b3a97c332045f08c7f17254b9623e95c299031e546404c798f8631e261dc481187530b62448c2c8e5311d4394400183720002842c48521092cde2178b369193098446452e387de540281ac47d2069226e23c889aa59b11e4afc52c188fa55aa04cc09d01314aee04e9560a55711dc9a7529f80c652fa7c0c5d31f01252ea98894aa4930fbc92451dd88fa4772824c4a52091471e2f291c6a52f0a0ca19516d8c3245b2948c0a925751bf685586fca51b1504948448f88f6123a473c19d11cd4a262179436a503005496747138e2654b293bc4af2a6d499e15593d4a32311f48c84f9781e63e5a077c0ef253d2b7e2548ade91af128446b4f1588ee3c52932c063252d240e84a89028d9f1284367525d808a4baa904c46b2581481e3b08470a40306048fdc5cf09aa11f4296900926fa577445051ef83024a028f0c4770b96526a43bc1890a6216fc43b51c78a724d62407c80f0b092a7e5968079153d46c625891ad810e4d7c90645c387de170a8d5c4ad23590f163d683d307890d0e30a8342a31f0ff44538564a2db07d43218afaa28f1e1ca9a8c2ca24f05b48f84841a2ea014c16a9547108141b60b691e0a09b45d402b9302a06745d40439338a04f0abc35e501584a611f4a8450118dae43f44704ffb88c61ae27cbc59f24113d9e1838351227d3d960af926e9c4b0a6cacf4d958f2a165269acd351c3e135c6eb4d3589b213546ee4ca787660efc0f34c8197c2320463fc7c318fd32063dd8b9098ff1f245f24c798f761f045c54c47866a1bfc27e4c3f85ee0d5c7b14c3b80723fec0344c3788fa5572368c6d104960eba619d305093d30b63c392669853536c35c4c2585aa465a610c8e30f6130762a2806307e2526260cd4d90d71305634484832b25303e0c9938e980706942d74bf78bce463a5fac5410a8611ac25687a326aa1af436b878325c52fce242953a91c712244714bc586ce515c429839e975b091c2fd864a95a30a0cb0e4877894613c443b8e9c8fcb1f943a54a1f94ea29c43e08a5a93e327c45688a1f141e0de45084a1f87160dfc50f4b3788ea5682074c0e701d20212599cb33206e16e480a4b338b7617148054b11a28640e480685d120652bee34885fc95c70cf49bb4ad78a7247bc712887e952b424c1df808494ff12243c39354929712aca9948ff899603bc058477f80864d320e5c82b1096072a379c8c5000a422c9b8430989a20302050c30901222fb4184809d1822305c184803908ea09ec0508c0b051a07b447f8bf514fe471c5fd814706ce549415d91170ffe538c61f8c33096214c498740a1861230ec60b847504f60c1c4e182ab178a028421d8057279e252c4db877f186601140bf8bfb17ea0a448b640a1a9ae1bcc61f8327066a0cc41998c371466028460e4a3380ae12ac20d4667802a45d2184c30917cd13ae51988648613305c13d8a950612025c2758667187513ae54a86ed0dfe13ac61d8bf521560c1c6088c0b15ae30b2184c6ff0dda09ec54a8c3b0cce13ac8558309182d2b5e156828b0622136c56b430986120c1c5fa8bed181630b44a1831109b62fec1b38b328ccf09ec8558309060e199c0b88c0b17ea2fec18883670286283a54ac0411d6a05b450c4a7f86120c340c78161025923fe01a847b04f623fc2868bfb238e0d9c15d8ae729c614c461948ff806a11ec13d8c2d232a1ffc8328a7f17f623fc0c78c33223e26dc61f8c1d07de137a53fcc2d0146500a51bc0a303da1fd4412940294674194808945694331bb437f8307061a139406e48ff8a8a0c2418688fe93870aac133861d045527063a5867c934b094ca84430b86160c1c022822e93431234858494b80c20c2c18683f1285914360b2850c92131a3c244935091ff064c09a477f86120c34aad427b9806027c13d8bed012a300a386c835040109ee60888ff0efe300c61d90ab257212341568c0b002a01040399175182e2fd409b870d187e11d45d982bb0d1a07b4184828b03fa09ec5fd88470c0e199c8418c332aba30b247fcc0301362f9a3bfc69b182223fc60586fd8dfa1bb418583070552010c3bf8623046123fe60b86110dfa1bb434d81fb0c520a3c3458309060e23fc61686671d6a2fec5fa836706222cda47fcc170c2200fc3bc87772495225e93b937090f741f4436884910f52256211949710da21241478611007e11e434581ed293d21ee1c193708eff0aa4021877e9043108c64447f983da00eca1d47a786220a2c56a479b86ce29fa3bfc26718811dee188861114311dde60b842f18511d4e24492728e5310bc955470d987e000460e46cb80824ae2334c2d509621a3c36d466782d61432303c54529d1176651b8383143d143629f94f689e700e4240829100d252e43ff800d0579035e06b835301b9) (ReplayFast.packedGroup 6 0x51a4a638682846f08dc12a834b0e0a43da0d9c1b307a126ee0128d24904332ac65d809519611a8e20882c90e66589c6508c5505222a0a342c45b20e10a9e0688353054e1c6c3519421019a2084342495993ea288c1c38a4e90432ddc2bf4685854e1c7c3519421019a1c54372822113220c1c93c83d303a651c43428821129f2904491c1eb065e3f52342d0430d0920866cf814b1a2d1a8e55382a786a6436493c831d07be4904341913903be074c1e980c5019e08844c880d1060e0a9c15586a32bc646d43c0853b267a30e49fd46a3a1b20aac341831d28e247c435181f323424bc4410825f045a50b412482fc9043248c4a7838512b11a8e20882c91952327c6378c550292287a153c35321b249e418e83df24821a0c4c8913903a651c48f883d3018a033c1108b790f1e1a8c17a82f710420b2464f8c6f18aa0524153482183e6092411683f50c451a8e93c83df0f1e0d4c86c831d24821a0c4c8913903a651c40ef83d3018a033c11080d110422f5c39882c913762594351845f08d21b72410d1f108224684a3b89bb139220846fa814b14792f5e34186d90d4626ec1648ca9193e31bc0a58a1e9377468497846a3a3e226ec14886a3059251dc4e446a39952327c6528c930d46328a5bcc35321b249e418e83df24821a0c89c81d323e2077c1e9822101a2578c3c5834928ee3ec24ddc9bb1be91a0e13386850d06088c58ccbdb05f92b3656693411be92b360a381531e352b26396872f0fcd29b630e8684947b28ec5228559147908863289451044124ce520893313ca259432e8a6c95772b3455d86590cca2b2258bd1a10c91256e322868f0952104436e495594e24ecc4f241ad876a06b249cd0371c8a0a44a174915922a25544ad8385127126161ef927893070b240ffc3d303fd2506267876b0e0118ae0ef927888231cbc1db82c88443250458b862b130a0bf411183532096083c1108981274a1044126898327c20c743158aa786a60c5c08744118e6218ac328835305920ed41e98411021a03141fa93e107e2192a208c41100ba42e43264985930a2c5c4c882f517b6412c38f9139154e196c5bc8b19070a29b2553c9e515660e145534985962e26145ed904b0e3e44e45eb4bdb87661cc412582c897af261417a8991163629c41c28b7a959b2aec5ee865d1599261658b8ac7130a0bf20d6cebf03592ec61da83d328e21f4a5bbc1df0221261658b89410c5619441a98307041e088c4c0898514ce4e94825873116ee25949f084110c96193402e8695096231925bbc94113222ddc4c4838917b52dd60ec9464962f0d4c088862b043a0be44a0899103b22c5c5ba838514c925061a98307128249e41e99059121a234646892f317612b2e0488e74958f03348274ab995722b1c6e8814b1bb92b1e0a190fa9573056476a465f8cbe2ae2561c353021d25ee18e86eb016125d60af81591de925c60ae8de51bb21a8c6f149418bfe4e94486c651088118ae1a994db289e18ac825862b01a251ac4a0845d28420334236858306a6536c4c0846f08ca018486c86e7289e19444c882f705f24be436d8e8312e224340ef83df287e110446887b112ba450c48a8bca921b018c030946f035a24324b8c651216d18ae068946b12821174a1080cd08da160c1a994db130211bc23290d90dd21baca278651060e18ac17b905918ba411a315c0cd01a22444a3781df287e18ac330866312f625c44b58505286e25d2488c9350cc224424a0c94122f5197e56186550cc6197c5654ac39586196432e8ac695872b0c3328bd697ab2eac5ea8bd98cb22f62979c65f17b945ee1a9865104de50841a990d90dd2513ca6d86512096192c1f893a5082217ec9f04941a842033c1a994db289e031418389410e1a25948254a6f94de195c4f34a2f944a28ac3e08a2e9d7f3afc0964a5794d2289c1c389f892cb091c52b4941866e250482c896387e2194421e8bc112c623444b2494187e2194421d8bc11282258a4bcc6b9215e25e2825d2f320962f627f0c353060e0fc494293e09f63362467080911985295e12693e0939332247d84821a03239247fb88211fc126461d889c91c522642153cc9f18aa0a9c65149c9a8aa44e2153c2a70ef227fa4c8d473076226448bd89449323118423384591321164e9f0846722f6344a2c5c58b139229442c98a609393163c2c68a568b17272c4e4858b13a951de02a82cd010551ce1a983b1063a51563738088a87701540415437881a13faa19c77902ba136c527542f93ee27fc2ac89f4a85b4a2ca6d540386a60c1c1a08ae3048208f49f0c0cf29191c36120870ca4a710948ea925524a54b2624192c8a78b1a5c23853a789b64df28c3cfe7230e478a9bbd0fd26a54db624083fca6cb1d1c847870f0d714d66347848b02d614fc156914127321afa42bc21519011c3611e8030873f07b41b38bc5073e0bac3868856a69f1d843d7533b8d165012974c61125d14ace1f6847d255d41fe01c92b29e2f0184258907e9d7b116c99d4e6b9d7a3c5ca2a8e6aa4bf1b9c37b90af09d139ee73d925f0f06186c35d4e7b8d7a1afc30d86151cf5127e24f91fd21014d365a8837717154d0e37d86f50a954ce634581ed0d52466413f53038866492a97fc03f299118a63738628a5fb1bec37484e4a5e74bcc562865315914bce330865b17a918a637a8628a5e3)))) (q (q (ReplayFast.packedGroup 6 0x37c63d814b18c5088675e86d6841f0d4c08483b307c2074c0ffc2db1cb20b720edc29124c106b61d982490591042631581ff08ae11743f3822106a6083c714811107a6042417c824128061a0c37286a304ce4362084c1db0fce07fc315820f06a604441ef924107a638a456180cf02121f9422c845708ba11540d682211322034421e823725b20bf44b8823b0e661cbc8af88c30b160d9c63642379c52246420882c90b5e1ccc2c58236887b0c1ca6d90d90dca0b24942824d13e9083e56181db02121f940ff845708ba11541a9942d27c224ac86c8979041e0bf45ed89250e664c8c20f843c92572b0c38a86e503fe117422b93e106a604243f2942d03b604441e994030592091c33e84408fcb0d4c062897a8eaf2a145884735926a1f94a1f457d94561cd453b440f8f8229ea1fbca2514be0e1c4fb42558f7629820ffc3530afa07fa116c05b095258320ffc1ff035a1f9c116944f28d60fdc0ed892f1256103c03b875706a6436437586e51586536c06280cf04aa108411093bd0592077c4ba938b286e41144ae84410e1a19f24bac58b0b5a394c1318fe4925f0d4c11690d90dce1b94a6d944f03b60c1c1db84110f6211048219154925729cc3dd8a74881f0fdc0ed8353045a4364372946b0fce09540d684210442260c3ab833728ee4ef40ef840f14b6166e3e38a72881f3a841318dce87ef08b4a2787e7035a29c2116c985045a1f9c0d6924114e108b61fb80d1035a1f9c116851714950fde0688991035a1f9c1168985248218ac0ed88c306a62b0c18b859b018a033c4958a5d148e141c5288733124a281413a89f705f24b641078031081e04441fb843c924b031406782f5076625c21fbc3d312320fda489c3671187288c515851714491f96492851712551cd61c389fc8b37249c9c589290a0e141449b87e5125908de9918ca0845b230c0fd8ac3018a033c3f381ad04420b9c0688353287e08b410992d9043a08dc0188b77022238a41e982fd047750fc06280cf049225c420887332c4e162c64c42379226249c11b870517b6166c11d892e845b50fc4618ac3019e1f9c12a8109035a076c110899101a20d4c183873512ee25e40ff822d059225d4a0e8c6892f3099c10595e527c125de3a8811107a625da39ad43f0e6a07ec173835305f20bd44e48237022224641e982c89233031406791a1147908de48c8913046e249a461cac3062e0d4c461857d0e95230ea1f8ac3018a1f9c0d6899106a624dc93c81df07a6074c1ef8a5d13a225e496c942d13fa2a7c20882c914f2589c2c788c2953f28ac1248275141525e6183822103b606b43f38ac324f20f4c4bb8937287e033c12a8979041e27241648fe1147b25944fac67d087927269918c9a92f325d44fe497784ce326c7324975845a0b241488c4e9187287c81c47e782120764066817702ea5084086c48b11c90426086899106a62b1c12a8459253204c40e98108821b26441a9810d019a230ca38410d86a604341a9831d0e3e1c5437386eb0dca50840d681db0842264418381df07a6074c0ec83df2aaa39949b3836f0fce4114140858b143e40f47298f132a1e3f924b8c3530592500c64582fc835b06b422081da92df04dc95f8ab8922b373404a8e088fcf51c4096923d28411a0e8f8806d019e508233ac3d1197e15760a58cae87a3057c1e8422d83e608b21eac91502be051c63541ad8aba04dc0ed899106a60f5438f94db0cea187418e81ad06761bbc397862b0d061e443f38757277a51c48f8891512de06547a5496f82be31ea48ac33f067631440a58c448d070d4c2ae83d529b61c7c0d6862b0dde187409b80d10afe1e2c2bec3df02210a9e22b84670af906b61a9855d07aa1c7c18e94db04260a9c0d681db05fa0ecc7f084388abb0a9c09b899101a20d4c18382671902508486c8b77019e1b942bf806d1762410a1eac2a706a60c1c991855d0cfa1c54a279007248207cc1ea455d96320a9e09b81db01a20d4c17c927903be0f4c96c855d054e15fc2209467264624522aec3d303b60d4c8f890d9289e1b9448a8440854f0d4c96c89910442076c21082f524f20f4c0e983df054e0be4920855d0d06052c62889151c911a0e1a98df50d06311248ac2c90d0719f432084388abb057c93c89910442076c21082f507a6074c1ef82a707a3051c68942a7850204dcaaa813128e24d9c230845908d62384a108e2d04aa1b7415582a707a205746e38e4b1c8e39343cc8a9e87a337744b88de6854f098c4ba4255a3e242bca1041ad826e076c110899101a20d4c030802708ca017c031845d08da09544b782a703be06b4a378acd0b061c6ca3494c70fc6088c15593bd0be219f43c583b70b661bdca1b42a784aa11b422e806300be04dc06883530afa1f4c1ef82a728d20aac3c742a780c6017c236845d01a204dc2be87d304aa25bc2378029002e007c110855d07a20a9c6cf43d180c6017c55c42a787a60bd40ed835308720a9ca6d8978854f088ca1883f684ab04dc4c8891506a603440ed846f08da1174031805f28d22ddc09b857d0fa60f7c3c791f50881076e15381db12620a9c0ed846d08ba018c02f822101a20d4c12a846d08ba018c02f857d0fa60f7c4bb805f287e0f44341814b1b4a175c719468380c6017c6f685cb1be10f46031814702be343c2eb8f4c84ab077ca378acd0b06) (q (ReplayFast.packedGroup 6 0x45c4c8810906a6020419b83e103a607640ef80d10afe156c11b94711a2508de4c8810906a6020419b83e103a607640ef80d10afe156ca10823712de42ac79780df0fcd08de2ad812d02620064010846108b2021403785cc830f1164037411181a22f0c03c899101a20e245b5407986a60424040833707c207640688a4b06a60424040833707c207640ef80d1046e1db42bf811100f20f8c3dc81d3046a26443848a5b04aa29c42ac87250a2e1ce44798187069627920c3c5871452273c31a858d030e294c875812d1e8909563b687090f7206e42ac8a710a2e1ce445b85de846f044403c83530212020419b83e103b2074c0ef83e31322034453987d9149629c451489cf14b629d4382858f0759083e48e8927127a24b449b8705075904461a9810901020cdc1f183e103b2074c0ef833f1322034438a944f122e1f8418e81f30afe04441078469035a01545048a731496273c52d823713c9083e19b801f225a4302088c1f3067e093486a846880f31944a28825506a60424040833707c207640e981df01a20ba41078bdb287601e4088898880f3244c2bf840f0822275c4f489c713ba156428b80791d75095632883530212020419b83e103b2077c068871f063a514439a81118ca2514449989552bca2592040c1110ca25144088810904aa0202208c66114d2281c4e68a49046f156403c8236881f293453b8a0b1256279c2ac823785d63a32107c20f14de299a107c20f13c2194c4f1420f8cb619845314081822223442828925046e02041a9840f0e3e083ca6d440f82224e94486811085d324444c042558ca242d2107c651043a255487685f70c92256c878411186a6044438d820f0fc21d2a107c20f06760c1c4ae825484eb32c404c92bb1ead0956084811105d209544688505124a08dc10783b5010210444c880d107ce09d40688a47144a26cca71909b07ee03ac528850706ce3d1a174c1df0fc60f9a13ac9b329c638b4856875684ab08dc4688505124a29c2088c8d10a0a249411b820f076a10444c880d106a609d496c862b05d2044451389cd14d629245338a590b1e1c241d6411185d218ac4688505124a08dc10783b508222644068857d022228bc20787c704aa29722bec7030e162932088c2e90c560442207ca7b149e250452f83ad14ed0446107835302220f5c6cd820f06a604441eb88d10a0a2494068857f046e0ed40408411081e292c3de8a76881f2344282892501a215fc11b820f076a0204208835302220f5c52585170f7a297a1fbc58701d6162a174c353041e0cec1838715125e1d2a13ac8d10a0a249411b8081021226441fb85ff126a0ba435d827513f61a7c1488e1884eb28b413a89fe85d32644040823711a21414492893505d2103a1d6c5170f820eb2207c23711a2141449289fa87ef23442828925046e083c208899101a20d4c52b89590e3e0c7493c81df07ae578c1fb92410afa145c4ba840f127124d65008a0d070e27aa384c7050e1229da492c1d928c51416563850509163ad4492479186962ea2282c23701a20d4c49a8abd28d249d43c787e314b6292c49a8abd06a651a493a878f0fc21f8c183820f0676453c4c488d1046e0ed4040841106a651a438d8abd24ea1e4437b90af08aa08ec71685051cd6273a282c5170a0a411452a4935846e083c1da808108220424068893507ce077c0ec89712482292c3de8a770a2e297a3ded24114b6145c2ac89d114f224ac3de858f1d92538c81e497187ce07640688a4b07ce07640ef8971248225dc53b8a7b141a297c4a087c100f240e4a718ec292ef490452d89758ab240dc3e3c7c70f7a29e24b8c9d513a6272c3de8559206d25768a792789283297c4e9858f14f524d61a98307041e0cec497d14f0221198e33189e49257274403c8a0a924b508448cc04300dd234610783b513220d4c468845916ea04c2468c35316ea234247ec6510c96197a1d6c73911fa0eb2489ca5d14b219844ef48d18102264410783b502621184096802101160064084806f1365230e4688bd48fcb123435c423786a62ddc11b4469862e0314067830727c20fd423384692716250211bc23724f117363f28cbe846f083c1da8081021226441eb8237026e4afca1085cd008601bc22a84591c5a04c43f3c7e711862a0448980971dfd244e5408143012e3ce2461cee902863c923f3c6831502025c0ae814b1da11a0e0ae814b1da5173609b92bf01a225bc096813126ce008423092391186057c34185cd02ba36ea2e6c15d1bae376c6f384d50b9a1f9a461c7e51bba391c71f8e171c9a387c6e384d90b821f9e1608b2a8fcb1f9404781591dd11f960ac8e608d0705746ea4237841e04dc1da8081021226441a99471046e0f5434186a39a26051c65f4683a16611547168d550abb337404b8d8487ab0f5485984551c5a052c684843d9a1e025c66643d582be1572164c15f029637aa11dc45508b216ba11bc13701a242b471682219d6a26ca107c35302120f8416486e5063a26440e981d928e2077c1f1841101a2083c372831d17fe589c0a3814b044230c43998eb50afe1e1c62b8c4b056e0a74541422198a63ad464e420fac4e1cb4399823a81031044084899101a20d4c1d98bdb07c20b240ef81d303b21ccc372872d2c4e0c74a38820f05b60b740408221046e08ee2c58c99122631b211bc3d526ea) (ReplayFast.packedGroup 6 0x35242bc899011521361a783e28057041401548418dae092c36e483f97062edc1be8b668fcf1a3c36b47d1807e1a2c1478f428f9f00fc1014739870627b239ac7390e691f1e2dc852b092a0b5425887c7284e16623e3c495116221d4204804922e90fce347848909624ebc1f98e271e2d1e2e2368f168d0b2e4c1bd8b7c897f12fc68746318c621a1225fc4bf0136341225fc4bf02be344a25fc15919d204dc25f809d1a121e2c04e8d090f8e34742f483df0f0e45923e3cd171a2210d43dc87370f8e51fc2208bb48f8f345c04e8d091a22175c21a848908f6443468a93b71112223c433889f0f8e342c01c95c11d8e0aac68347c79a2e344439b87b909121db43c487cf0e8e1e6468d868f176a2f344c3843f0ada446a25fc7c71a221f9c0ac8ce91a1600e409b8bfb17fe1ef468e84890ca211ec21785d704c648d4a8a8d1b1a0e54a4444888f1086219c44f937309a2443468a84bf0f320e241bd87d090432f345e787c917111fae2f487f08fcf1e2c3e3c09d1a111e2e3c58d188f7b1ef461647bf8f6e1faa3dec6c926291e4646990568f170654685477784a65242399c7330e62105a3aad51712951d2e37b86e70ed2479239ec32d065206d239dc6ad0d6211c239cc73915e21eec57747398f861efc5904735964a2bcc3e48b2288db14ec236846106851c9621a85cb2a0d1c7e1a78357045d153e141854e8e2b028c29684db243221944359065102e420c9c4470d891a4b6a385c75b22e51c2619b832904e11c0e23e86bf0d7a1db42ff918e8dfb16949eb46c7819a508234fd3e7031e008404146658a561284993466188623d0a32ec4db07da158c45088a50fee21a434392052321196e967801921764e6409985830776497c04446598a8a04ba2d1c4c90b46152a329c099196918d627a841e8c6311ac93f92a28c572a540d8461380b6191420d45f58b96162623b90010979153e161940c8a6f094c21895f48983108c23a8497007e0fb416192970d1a503456892c5108a212442186310c2621a444788d326e612f436684c10a9e16243aa85368bc31a2c14988cc8bbf12c442045cd88fa4e9a2cdc039029214b49be459388824f022c7c2d5119212c413391751c5a0c0400a8023132915fe849805305fa551c73245738ae6522a2bec3c10eb24d4c866878d12121e2a2b0c7d526a5157e1ad87488ab70edc47045598fb20f8a28bc71528a50c7e38a8355063d03d607a89be8a0b4d3c44986be897f0a2ca6f449d850a4d72223c451088e16dc26a85608897194436287b90f32224c5dc8bdf0cb219745f19125159d10162788451088e112c21485bf093a22cc2ca86c7276e4c14202449d8852111c44693b688d3305c208c41104b1119e346849d1109117e34484a51109115e133822a87ef0a4c1fb44119846304413d819517ce304437e8c0b05261ddc1fb440f88b601ba1fbc1ed0c221a2c23f908110f64bfa1eac28d2a150eb68fe92ea875718b4abc434b8d360962182c057095657ca174c0a118f90b2625785e5033645e2153d1510ad109862988ad084b302846114255988e107a124cc11184602745f34245885212f2120c5a311c108f653889e50cca290211bc0951b7d08d652d859b14e108861db836e836706cc410421b895e01e2107c0df1365045e04e8cc882234bc4aa78b9e821305146f54099a57602646a840eb9aaa02746c240e588de505a068c46d08ce00c2067c18925c9031619f90988103026c04e80911ce501e602a808480570d4c4c8810901020cdc1f081df03a6076403c80eb021e03442bf823f047a09041a980b3019e0314a38811101ca0f5401590d5006100ae22b90af005632fc0a3859281cb1cd4386938b124e243c49d892d126e24a438485590a2e039425f4111a89e0984a2840eb810201e4121823d047e0d4c084833707c207640e981df07c60cfc4c880d128d226243ec87e110ae442410d80c500da03ac39a8fe10e1a0fdc4b1820e81d70cdc1f081d303b2077ca388117046901e61a9810901020cdc1f081d903a6077c19f899101a201e40759469131207cc06780c50442435411a8fe72162044422b8c8a846b4354a3882c91aaa0a9c4d980550061088619b83e103a60764a3883e30fb20cdc19f8117049244b4122845f08ae021485789b2822f50ec1ea82210ab903ae03c83530212020419b83e103b2074c0ef899101a215fc0758715289e245c18e9471022e08d4a1d83d50ab908d60f98337067e09248968468822f0d4c0848081066e0f840f981d903be03442bf81d3067e264486a8469035a0446a3883d51aa903ae1a9810901020cdc1f081d903be03442bf807907c61ee40e981b91322044408b823516e22dfc5468ab50ab6145c3c88d5511d223c486788b90e7a177c2f0858701d508d64c88b7b00f2264455983530212020419b83e103be26445b7899102120d4c040833707c60f840dc81d30abe2a2c3dc85170f2223a447890cf11721cf42f085df0b0e3ef41a9810901020cdc1f081d3132203ae04b8b6d01d626dc75d411780f20e24182811106a60424040833707c61ee41f081d303be08d408b8bd3158225fc54c897d0e4a1c141a583ab158625945e5865b0e7623a447788bd109a20fc0728bc7046e43640fd8258846f1bac38f84ff179210042fa411786a60424040833707c2074c54e80790222))) (q (ReplayFast.packedGroup 6 0x3a2a4e9c09519a5272e196833d04e125a67d6842f1f5d0fc61f8843907e225a44add1a512b516a601d89d288d711ac2d449c9866a272a49cc15d13910e361c6893893f70a14b10472588ee1c923e8c4310fa1178624185e08ab30edc2ac446787de119a4fbc48d2905195632a8bd893eb0e4c586497d885e25f207fc0fd01fd0d861b090c293d7073ca6948c98fc6518216bc2d71191243e387890e8dfb132437e46138952184a2cbc28f23d907f61458596827304e40fe49e988fa475a42ac28f10a92186149886093cf041c9bc49e3806a58e24f0c4a12b9d277e2958f1493bb41947fc49d788b22fd21fdc03d07f5274e150906093a311e49c249cf88fa4df226fc48509bd273623c96408d57015435549cb865a39ba4e4c483270d271e2419584937f120c8a9499588b648224c8c489228d261e09f9200930b04fc8fd45e38bc62b5a279c14709e5193e241864e81f710c407d400f8372003a4c1c48918b525fe148911692fb11d4839497b88fe555a4bcc42f2af903fe01e80fe840f0a5c103450d8a1a428a4bbc1891a0925d634591cf22c525c61d98c5c864732dc04e8d6284bb0d9c796425784ba0c8c12b496f865642924b2d24d24dd1d2619386ed0e91258e3ac90f892bb024474f495b9ac235942148d6290bf208c421885e92b30d9c88e46f98df233221cfc72106410bc6140951685db0d9c0f6839f05e20bb41008955a8ae20ca4a0c14308fa00f438a493d895e01842a193c4869b0d346e9493b98664eda2ecc5d912730ddc1c78a2c926f0564937493580c614fc3a949338a5a05148f0492f83264d9a496c79f0ed524ae2e88c8e924f1ab49b1490d81b258bc06a48cd8c3a330a36fc7ab25ed1ab618680af27f5191e0c695768b3b13f460e84fe803b1874220801c8923029471a8e331bb214ac2dd84db27bd0d2e24a90d0847b368c66e91751aa902d623e961e803b02d4022821f0086007400b80150c32187435686b10922249c1a5823d0c8e0c9c199910115761b7c87684710b3a1062323c043043e011405a8491124e0d2c11e861d0d5a1ac4486892a847b179c3ef823c8697087c4938491119a1f7c55d834b0c8d08f60be823d0a4314840a98157029e3772466c491016a17aa323c21f0086005430c861d0d66233417e89b31766424c258864692574d9455d4929908243b436b48cd8c3218749b5824b119a43b2493c4910b6a02d402280430c3a1ac4359876d0bfe24b4493892b1b3e35ac67e8da7092a24a2493c92d0086005430e8926925b124402280430c3a1db42ff892d1c6e16d42428f031faa056c26d9295232124b605a861d203124ae7248de11c46393c295847d09b64f748c849298a5612140ad865c924f330c04d80911a5e4c74670492585aa0bf248ec7310e5a2aea466c0170d5a1ac488d93b11199244e0488cdc919b005c35686b1119a446c3ae93fa922311f403e9190921f1f842af4705a0063612291c4e7172d133e2e58b948923011405a84e70c3a12440f58b97099e148c3828d66921b1cc400e80170c32187435686b10dbe11c43ad88f18a824fea382c4d71ac9148e7798ef50b962e82267c0b5008a133c2918cf88adb150c9fd452389aa33da267c4d909b602d46c8449189ce089c24884cf20163bf426d8b96899f2e5c26a84d91dfd12462738fd11f9e3bc426b8b96816b187405a841383d6089e1978d62816b186410f88f1044e15b455d861d002e1ab400e86b10e621c5c05a834b1c4e11c436f84910f021e1c02284cf0e0a08f42098523121a056467a490d921e0564681452382b2148a209c7810f0e087c47882270ada2aec39886190e2e1ac430e834b1c4e005c356801d08e21b7c267870508262432487c5c51741243610f88f1044e15b455d8731016a12443c080450086007400b80190c32187435686b10e2e0d2c71384710dbe243488d9213067a0cdc57180892732142c0db8def1c822a246e2490d8c962b8c2858cbc8adb124430e856d008635ac6618263136515b630e8922844f124410f80430c3a1acc38b87870abe234205ac7870c3a1ab435893650c3a186410f878711e2007400b86ad0ae602d411385710ada1e0455d84cf8e62006430c861d0826133c1a593fa8827104c9b48500844f1b7c8478aba816b15d400e80170d5a15cc47880430032187405a85a10bca248c85d890c816b15c42ba849111e2089c02280430c3a1acc4879097036627c4491891103be02d46e58e4f151237d205accfd02b202d451d491183ae27c2487c0190a1d24365668a408a1f15d42b6939889231e1c30e908f11e2087c28784b1095e12aca058abb0921143e3c3861d211e23c410f801d002e186435686b10e2e11c41a58e270e622aec61c44918c3a010c01985ff0a1e330c6d981111ad612449b68869111636248688da691e73a441318e9a91e3187422048ef96362c7c3e08b0e91d312ac21d48d1860626ca466c017002a12a420c84c924e522f6325864d0bf21eb425686dc91730fb423a8884821305640848e168e0b15dc8f945219dba374c0ae8e028a33431428c852116090d366fe8e0b1bfe38048398e0882030d340808704916f15142578c0290fb4f3443e473f876a0ecc71647058e0a1cfa458c0f324f50be61ab82f907c5227e0ec91a291330d5c17c83e0911b0d3c1f0487ba50a107a013c027002e) (q (ReplayFast.packedGroup 6 0x2f5e6cc802519b52f56245805f17a714e425784708c631abc3184bcb91b6415a5e4c77922e12c1e0549291160d2f1e16192d29787338c0128db4976333b46a193331a0d2ea6256875b16fd29de24682ad14ee41325cfc31109ae03f405f4afb8c722bea5bfc4ad275e41e42384b7b82ae56648d443a7852e0c443ba83a695af04f48d349d18862486a467c039162100360068d248aa71a2c14a847b006e274456b88c5119e1fdc4048553288d24f62c781b287e30fc449e473b87e21cea385c3f10e1515ce1f8857281db0fc40764b7987e2323207ac3f101e915f61f8857c96ef0fc49f04b7587e250b25b6c3f11e2d2dae1f8927c92130fc4484434387e20d0a595c3f125152c961f8942896430fc49274b1987e24fba3adc3f10eb52c5e1f89350960f0fc49324aef87e24972571c3f120ed29ae1f89074942b0fc4828447187e211c22e3c3f1207d00c61f88030801b003458b8d230b8e0274690427b9f023dfa0fec52b139d003600681fd162e09d469881fd04f6301c50a81b305aa12c45454a159376438a40bc2bb03b51dde148950e8a434cf49cc400d9a46003453581fd084632c42908d1f08ea07f413d8d31237606cc15089bb141629cc58c4521884611d424981fd16410d3614591c2801b07f45838a6b03fa00341a68423013a3b6415085271eb10d3604e8f50801b11d413d8dfb1892381c6fc8297001a2bc41a6831f03da2bba1a6cdfb001a37e46e98311052e108c23a8e090eee38141a68787056211b635d8adb0c360c8218fc3f109123c5c23682b1267900366fc8dd3062200fc14b842308ea124c0be85211c06136c90c886d10ca21ac41b8871102e03040068009258e41f410084091c0a17fc128862d0cfa0c7c2738a1494d729ac5718d3107e212240fe81b300c226ec48482d5096245d497b94291c5a014c1e181b0964710dc4b34a6b9a4607f45358ae30926108c6588b219a3e34c469581b302be26ec937868f22ea408c63887fe963711443ba93de963318346974b1783fa32c2588c4d523a6070a586c60d20fd2bbe04e8aee960f37f404e8f5495e302046fd80971b792bbe9638e0495c709d40fec1fd1a492b5e23c905e90731a2c1458838881f470c8cc92cc83fb2b3c0fe840e8ff32114865918083fb013c1f78d2308ea108c3fc848b11ca347c0fe83f71a6107f624588e51a3e3ad46758d23055a01cc0b58d05062200f414581ed03fa2b5c83e47f99a56108c1f784990ff234c43bc847505260fdc34595a71a3e34148f882a902ce33ac26d803d249619842ff84571a5d1fe621182ad091a42ac95c8d1f008233ac90c886d106e212414587f923862b5e2ff92031a65103e2078cce959f103c56641cb839622e2566cccf012e348232bc2010cae1612563c42325812b0e95380c09583136c2b14a9d8a5a57aa542c52d089a575a207ca85137634948ba83ef002a012495c8d31081e34ac2458eb5259e23940388ceb1a0a347c1408367014607b401d8896881f2a144dd9175002a4ae4698911f05aa3494345847902fe124c1f784b12b4e1de468281a51a5a14ac2dc939d28fa22bc45085990aca1e5409b840f0db92a161f88a9d096209ec6908c071a4a348c23a80df08461234855868f1e2e347c2948283134a34bc3c58d2b158242ac68f803f091a2a0c68292db150a33aa560c2c71a552af63b48374956b14ac2dc856495671134ad34a9d953a1a6c553c0df1a45070e23b81c285db00ec18882ec8eef00fc3bb4a9f89aa172c4e745cd8a5616e42e64a9d9ed234846028d33180234946988d2307de42ac23a8d1f15a20a0c01f84c10a5a34ac75a8ceb15330c44546c14305d922962c783010bfe40cc92587730df120e641c87f8905f229440a80be88af099c1818457105e26245834a8b855615fa544c52b0b72273a3c5c3f10d1e123478b84b100be24243c5846d0c721f9490f93770fcd2a160ae85cc9507052c4ee886511420ff42b285ff0eda1f92540c68d0a5a0d9c53dc1cb08cd29e639895bc94ef45d400a84b10bbe01c422d93ae94e71a3c2588669275e18e43c54a6f85161fe2535c47708f6380a3e3c62d0f2a1f1a534d2a110ad297e52f926694cf0aa416a84b10afd298e29c93368f170fc434784b100c212243c592328d4f1de423c86a7088656d24ddc9bb1a65297e258868f13860b5415582670dba0bec3ac87d921e528364a18cba92eb0584a3848618ee225d2337c2430cde43b2417c72121e9132e26484cb24e62c5a18dc71d105d06d60a2871481e304f443040e787e202a40209299025e4a440da873d01ce03c4934831b01a925a621784bc818728344b440bf8186000c05f414189120502171c351043a536a126c96f05c5091e1f88247049a00c252ecabb21224e9252dc3f111c2481c1b74a59a74a43b455d4a5787de14ac88c4a5581223a221d5c057176612ac15d83ab083d294e11f86da94a30cb47534a4f9f8e052c795485190a234c2526cf931dc64b0478f4a4b9b0e108c6bc4a49812e335a523c52b15a128f66be84231b1525ee96f90a912f528eeabf8d24945f1c6c3804a2d83262ae2515c3671e45289e0e68084944b027c6914a2381be2822191c20f0645274e4e98d20941b108c6a84a0b80724aa2504cd8b140f025c6714a058e5a1cbc3f44a019a6236846d48d6d18be33fa4fec2cb0586) (ReplayFast.packedGroup 6 0xaac733926704ce4cf491e81612731096e0fe861d215601dc34789b303660aac8fa932124ce270c1339211261a0bf422e847309120f1c3b6861f061e0aec2be87e70c5a0eb40488d25195e32fc2c283670296096c43943ada15601dc4d98d63197601dc01c81db1c4507f602783ef08021a3c34d89ad0142025400681fd075a017c24690b1055a4ae4938932d24064d540198c6b026e058c2ff861b0eda18e42888cf11a72004c685451188460ff42888d1519f61c546ce451190d6420c4329065156a344c7428cf8875b26b40488cb70a2226b42008095001a02442118475196600fc3fa9325198221dc65f8cbd09aa0eb243bd325198232cc01f8f19197a17fc7f547f5996600fc23a8423195a1fd465f84db2432057443590831256332447a8a8919811fd66598cad0622018c200868f0912059429f8b1718e2160c21c8cbd198243ac5844511935a02442888cb6802700ec0094511935a024402783ef084632cc657803f002632b42888cbf0a5a052c54f8cbc8a2326b40488be908020254006869b01421a3c244816f0f7a10e465e8cc910ee175c6608b170bca2582009c1ed06ce0a2c3fa80a3002507f64d68401012a003404b868f1c1612348588e7502c629ac6778d3700de355c01d80190a2231c42118d5502ba136c63681fc9ceb144404b8401012a003424690b100be013c1f7868f084611d46778d371a1200f40a187f50e2a14c46aa8b171aad316e7928c5b18b9382e86d89ac875b0eb49b949ad935a123470582ad2572480c020861b064233d469e831105162b6a705ce0b1cb335440498d269c1726b4246805f009e0fbc34790b11cea0b9c15692b924e24cb4234920326aa00cc09b81630e2e28dc31c8d3d009e0fbc67a8e5929f6382a72ccf391cb2405a73ace751ac53a0e7788f8b007628da73ac9ad00ee39ac7378d3d091a42c467a815d009e1a3c73a8a6b1b0e494c6c14e75807a354414b8e609cdf15747da4e6b891a42c48f181711fce0a0400c803319ea31c469e8e61862235445468d0e946f3f447c58ef1146e3cb24d6cd63135a32ec03b86512ade098a42ec15d07961dd48cf83a790ba0e9a72cc5310fe928ee2008a4b1476582c6874a5f94e6297a727c2d5034a393a714c651080238a2727c4ad0a8a4bdc1de947a9c9753640444e4589624ebc91a4e41806e00d47714e3f80c20b542588669010e4d7c97b90ed17ea2c62714cdc31d263a8c1314e238ca21004a518262857b228400182bc9c3f052c6f6458389120c8439087890b0514f62448b6d0a7a0dd46138c231a1e1e2c1b3826d07ea044470cc43b156125de0b5848900e51c7638e917709d1131e37b84c7015e3b02103d07b040d06160c289769c2f05640a38ed296c711842ad86dc92eb48ec18f43f389122db429e8bf50c3218841f944fb9b061224200868f00c22db445d8b170a7614f46878d8709f613c41ba836716c513762448b6d050e14a429f95651a1d134e0c789748317134c26e818a96ff1a5c5bf4e0b89b64d54901876d0bfe24422c6c52b139e163474e4e078b7638f2702c2631fa9380ea6c8e01a686152c37586269beb02ac054854a9be31d643eb878c977f018c054803096ef1f5c9a948e18db643f416d46ab9bba23821facdf11b1107d65ec8bbf1ead032e0fa804500c21aac1fa822f16ee031c06586e29be335441298d3c9bdf36246f2cd511ac637946c24deb899a02c26f2d0151a79068e5b5836f0346414c010812c9bc70a5c6684c41864e0ccc1388c4091e32db41f888f09bbb0cdc87690fc9bb70b5434f4dd78a5248c26eac15f19f11a8e25f81490d452de6258901116d9215e5bc88569ba7056478644e389c64a8a6e8d16f2536068c0444dcd9646242243fc4d50c120fe21b9c7a906e518fe47383df212a298c43f95cd032e1d1456994d50c7e416a5fac48917e9371e0a18367230136fe9da8783175136ee2a492309b3714b4ac04d95997e32dc9598cc09a4b10041704d0388ea11dc70f4ca980323b322a1c6930a8532963489604994739044be8dde99431a34ac347c78d1e12c416a86690f8e1b7264fc0a30286030264ec7cd167d1d8629c8061260212bc0d4902f059211c427f87612621326e16a8a7924693266a3c84fb0a7615ea647c4ef1b293236057938e9917057c8704c7d8d1e46aa63dcfe70032122c638c53f23d131be0b191f098db17442dc8d5f11ea355a635c47708ea359a634c1711a1249c468c4c6582864faa631c28b1a912b5e1e4828515ad31767e290ab1f0d316e051836703da1fd4009c01308a2501262bc03b0fe9315669c860b1ad9314e2e9800c98a3368453b8da2989f30c46d1923519b91fd60a180a303da0d9c3fa88252301312e258930e9893459c66a4c4783020d9c09e911c988b1e1c56487bc9873123402f868f09622db49d785290d2e1504883920b0fc91b8e37192f49867334c4d28cd0983b35544d28d40982f052cb164639895a1a5c5d4878d0c724b52608c45908aa1eb40ce85b2981733541fb8cd08d2f12b434b45438a8611c2603c3f71a912a060a58a80980b108c66a4c038e5e02a41de8ea498030f0c97b46978a861a5c238431f89621a3c53993af063d2fee411884322392fd6347921c97cf4a048ba4bdf86220fea5eec68f0f1612c49d74bdb804a037a5e2c2c317892f661e483cd1abd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16266598501995a330c38a8cb68213041c2008109239232ec200843f19b20c9614883ef009e33d40ac8d3d1b120c440f680130b52343c2428d850a7e05942c18a128213041c347832501220a446688ccb19b633841d6810914d6337a192c68f020e0c949d48401087e32cc65583ef08021a3c0278cbd195a0c440098caf14d614fc0b28cc10b0650042788501168d0c962c48091052233446658cdb19c20eb453583248b1332cc65593a909260fbc0278cbd197e32b40098589195e29ac660480f8072076a378c6e50de12016256868f07be179c8d587a303ce0aec3f3817f0c5a203c9dd43258856124c08483251d8916262df815d0a56135c2c442bf857e24ca275cdc31d263acc73f8e5f0522056427547f590da20dc537465789121f1a2d4c311007601a42d488070ffe20dc43886568f8f059463847158c1a0c4414594448c030fbc00944eb884e0bb630682eb8902282a143c3ef0802013c143809705d611dc176842b09d626b478e86011e4113ae7728ed11dc20d9c275922285db3bb47d489ad1e510bae7748c5b007a3e92143c3ef050e3a0c1758fb91dce3c8c213871485d70fbc741847d05d6109c4d28f1f0e2a3b8a175cd451e060bb479e42879f263ed477f82ed1e7107f623b877528324d22084c47b126e2004444842b276d041e08490ab0c3a041c49e8274820f042430e90ab0d1e07f42589515275e09244ba8287010e4d7c2588c6b05d6041c6a68345813a32da083c493241a09a41968423020e15540c78961010a4864024928710ca145c438922d0cf9041e134832d0c3632d4657828506ce052c4ee894110a632b42278107062633248a783448c37027414880390d4634242c2c58500d10bae6aa809d197d0a1e347810903fa12c49d790ab2a2a09244ba8286853f10e453642879b0a358c8558cbb2a2a3544143829e83fb042485581fd0ca226cc30d8e288213042417592b9055a123490185ff00820b9c2348a7703fa1f1c6028cd119aa332c0f6828b08ea4c4a3e3c10905d60b9c2348a7703fa3362175c2eb02120b9c23483ef080206cc16a84b122ea021c5398a791c5a4bdc01080150092014c1e1834120860c041a783590f16003404d8cb3197e1fd47278cc11a4a1f1a3fac179195e03540098cac8f1706cc25882d51c5a4bdc1e182e708d229e48ba805320860c0481985df050229cc2588d27197634f46c28d8f02a600dc24280690ffe20144ee90831a1e322c7278d8685d70424173846903fa1a3c3628e4505d6123493890b1265a058c66c8c05189e333466a86399282332a1d6ccab199a3344a958ccb08f607b401b806920d20eb2175c10905d61a3c17384691c8a07f4328861b980a0c3e655826319a90bae347810905ce11a4722830e8213042413a848d03fa1004347869b05d60284567809f1826334c69b84b116da1e2c2948d5508ee174c30d8d0925b629ac6778d571a9a030c62f461b85163534061803f15050bae6a8868f021209d424682eb14d64b6c0fe8cd9096252145b693af050a15242a38c231a4e34f467a8d871b0a358c88383c9062211f43f2876d16f50bae6a8810904ea12340fe8cd916da14a4258828521aa10043478c231a4e34f4687853d027a07b41b38d85261e20cc429886515ae1db49da85ff0c3618546b187cf16fe00fc23e83fd05d64b9c51d4275813209d4329809f1975042608489a113664d7c08486391b7602242694639936612c4124935f063e10044a282b10cda1fd46848d37196a3554635828d0c711fd604e82e1196632bc14b836708722b82336c9b30fea3e1470a8f231f6a0a3433647f5850a32ec69e8d0f1b0a19b62478639aa4a16164ee87fe821307f434781090b0a12344a1816314d601bc00c803318e233642898c05199618e474685cd1d1d18e62ae8cdf0b9b05742e64585821209244d9935f031e1a3c25893af010a00843fa825b08020ac41de80890b0a1f9c37385ff0cda0c8431c8961151a34dc65a8d551a9a0a347674a8d813a0b843d38cb292c333bc04e8cac8c731a3c4d984b10212063c158824926be4ebc04280210fea22d435f84730b0a17fc31c8f851c2a3b9c0f685a88feb04d42a485470562441c2c24639936604240c7935f19ea26cc25880850042096c15882850b0a17fc65d8d851d9e358a2c2c6bb267a4c1a084c1fd08021a3c34d858509624ebc084863901421e2c3fa896119dd26b60098c5d12823e0a4b0cd091aaa353406189408feb1a3c25893af0d3602843c587f512c2350468390df128234e24b0c03b0d1e12c49d7869b01421e2c635848d16da14a447b8d0b1a26108c0ae84db2432273c43585b9210630e468a48f7852e0c4401d8a8c8feb1a3c25893af0d3602843c5848d16da14a46748cf919da33c40a58423007e2a7c67b46399aa20a1431c8cf48e2b25040098f928c7334f401d8e60821307f42c2868f09624ebc1f7824912ea1c543fa8cef021232d423d8d091a6e3554051828d0a5a18e498f47f5813a32cc6568caf197e1fce0a282ed85060bb238acd5103fa1614258868f275e09244ba83ef19ea32ec72082871a7a343c6c2919503da028c242852d0ffe1fcc31cd29d11ed1616669857d9bc615f4668803b199515f621e8cd11532332a1d6c36721962b9a187c1fd1c51096e244853f16d907f603b81fd2156187412d89b30366) (q (ReplayFast.packedGroup 6 0x406481590e92041158e26d89108aab065c8ff453d829614b426a85f489bb43b436c42bf857e46cc7d642bf857e370404b8e12857f027452a418d81460afa084c49509323aa2083c68f021206342588107215609d417382ab05aa11a4200d3af0afd041e0c68109020e100426e855504ea158c12d853c8ac710040888dee8aab13740c68109020e1004173846914ee04446938cbb02a60a4469e8d8905da358a26ec18d00c204240838401001a027c26e82751a6e35642158d4d08ea488c43290650aaa355412d89091a12582c6ab4555807e11d40f6848d16da14a4258868f0ba60a2c3138a8325b6342226ec1090802003404d869b0142124c0c681070cd245d453b8cb30c5a0124661842b081221cc4338cb708ea57020c6c109031a42ac0d9418d8212041c0d9818d09ba13ee72c8cd889bb041c08481b3031a1234200868f25720ab402086bd26aa044421d8717064233d43d38d3c831b1234200868f001a027c04a89d319a2338495c82ad00821af46658cd50bfe11d43fa92228213041c20081092156063430d858d0aaa044421d8cbb09f6358c67a8d51090213722aac5630c3612c408490ab0b1a0924043935f09d64834196818d020e100408888f90aaa16162478d631b0a0a4468786a30072161247cc56b1ac51dde14889f28dc71ab432b461b8ac6042485589b3020e1004088843b23d515ae6c2877719e9158e0c68109215632ea281c2d307a60bfa0c6c109020e1a6c050818d00c21634281809d08f63564215856304b60fcc4848d091abe35346ab80390696222440082912295158e0838503021206342c6809d1ab210ac258869b0142021c9af90ab09d6142e6a6809d1aaa11ec906832d0522186ca87855512c1140e0c684b10d360284043935f021242ac2c684eb241a0cb403081070802330c47c842b0912096c1f9890916da10ec65b85290a7611d4281856312c245ac0b78cbd0dc615aca3f850a8ac733246578563198123e60838109215606342c684eb0802044421d90ab09621a6c050808726be483419688f90aaa2514af68cae91f342ac2738cbd1a6a2e5a2c6c2ab29ad063608490ab020e10044d982ab022210ec47c8109215632ac08490ab031a041c2008111196e11d46e68cc1127632f20c6c18d0122337466a80910522567c66d418d821242ac4d98cab021242ac6818107080210ec08882ab0d36028465b8cbf0b1a32b40c68caf029623ce15e8cbc831b32fc5f49325198216e40c685eb1741063602283df261a0bfc132825f05a62b4c8b5818d2821163602784931282136c90c803d02ba32bc432886b101621c4841892b19920f7c47a82ff0b1a3302429c1470de1208e2dd852b089d1bc614891448b1b1634a53428786ce0a1a2d4d12f0695158e1a588891046371a15ec52d09aa172c54f82bd0ac5113e26d803d139d0a1e142814b089e58b4429425d851a0bb2084c28702124d7c083840104da044421d85a9128626844a286f107ea2ac412e83671e3e3cf4769860d06222adc92d8aae8de31bc44d0894310ee35146838ced1a720d9c0a1894108ea28840b88c1c90ef0a5c0f6880508ea4bec67e88f71a2d2016678871591ee342a378c9a112861a6c3788ee11f063c740a1894106ce31740b88a208de3268414581ed1a9a11d46ac86278c1a41f41888cee8b53041c200843b022209b415885a907ea2a9414882851c2916a6313809d1966330c2d48cb68c4f0ac4313825b128a32d414895bf1a11189e65a847b1a9a356469b8d5505222c322d4c4751349162642481c889db051c17644eb984e304c04e8be887ab027469b42878212021c9af84b1020e100434782e705aa19a4a6b91752602447c71f8469275e4bdc32582ad002a063c48d920d0dd21bd49a183d906de2db418086b7022210ec7b3939106be1fc40e8890d15722884522837d146104260838401021226cc24690b102220f5466c8109020e26cc24690b1080204441ea83f5087609b434d8d3d1cd633d41458e6f02ba276c0b1828687ab144c192c475064a30cc670432588ea025c6ac8d370e2a33ba084c1091342041c19284010876044469e8d891976358c14681ed0c1a1204176907d07362bf45d586b3176d0c96083840102122684192811105ce13ac6688cab11e60a3466a847b07aa0bb412881471fde333478c8e4b253513ae4d0832502de100421d8111012232cc6618cb7051607b4306847510ee4bb483e825115fa2eac52090630d662da2192c40102220b9c1928cd1195623cc1468cdd19aa057c176432598d6100421d8111012232cc6618cb7064a0a2c0f6860d07be41f457e8bab17061acc1c78bb68213041c200843b02220b9c23483ef0212017c24682ad257249c4996920326aa00cc0b194d90de21c5c3c683210c4e0f7c98686fb05fe477c167826f0a2244cc27685b509d633640278a37149a1c1467a83111689144634784ad13ae11c2275c2ad091a480ca6c93550e2e4cb43c6930d07be0bfc167826f065a4e4431386fb064213ac66887a7199513ae9968c6b055a123490193550eda17fc9388163026e4ae40198401100a140c2888b9d1ad213c46b243d58122334447983d519a90c966818493198632fc65b8cc927e2488a084c107080210ec088810909d60c9465d4109820e1004088810908e612242c480910522332c66e950f19a9) (ReplayFast.packedGroup 6 0x1a6c0508241020e063411e8109063e335c2d1c0971a9d042624681091aee335c6bc8477012e025429585b91a9e003415692712162358409b865d19e5166e0d7818509db343414590970f350c7e246868f00be12b42388697055a4ebc276423d84821a6c0508a77031a041c6bb8d4f013e00344d0894319e61fcc686418d8482123411e831f16d60634120805f091a49cc18f8b6b00ae10d44db85a50b2514066b58d17128233f218fc23d0482123418f8501031b148c858859b1aaa34246a9818d19dd016e02f848d24e612a434792430c7a10d487e805b05b5140618f823d04821a6c05081f70a0115266aa815d19dd07de02f848d24e6151c2a484a90d1e18f49d79011220e07dc3f2459b812e15f2280c31f047a0904246851325b60c942808431012e3382291c9d3013e2b32288c3bd28b202220fbc78303ee48da18fc24100be123493984a900ae26dc37e960f27810b66347883111d50ac60ab815d19d5068e02f848d24e6151c2a4953109521a3c921863d220e0b6499e87e50fce022415881a300be123493982b10d1e1acc3c1831e8a0335342188d5889db14441c64435895218f43f3841f0ec6168a1c6c6bd21f254d203ac04102ce01d21bac15d089d07de25486430bfa07dc470431f89524ebc91b86431cc617f2158c127136d08f6120805f091a49cc254869b01421a3c17382ad275e1af4a9a87170eb61e34288927100e20054158848d00e200cc00a81370d36028402f84a90d1e4ebc28886bd24e654d438b876d0a521b1491b81630bee0c7c11e80951a550c7e254841b08421a3c178831f0e0622846b48881092a24f218fc4770aca0bc62e995f68563152c70084c92bf9095623b8ab484830ac469e82410562041c6b94241856232ec178837504aa26cc12082558c7a12a40308057063e242412a437586ea0e344d943d5a46e49ca1c6c37505e20906173846909521a3c31e90fd0fce4ebc32882b10f16358c13184211d564764a0f93ad003e4a1412090432a2e446c35a867e86eb0ac417884a90c7a1f9ca6893fd08420ef404c88f909a619b2187d35325ed0bc617882b11ac50bc61588cbb05e20ac46c4860d126a343c24082a1028e0cbc50542f1856232ec1588d891b0a0294146832f16190ac608382b11a760ac465982b1061e0f52158c2f10d36028408382b119720dd418f90c886eb041c1588d7b19720bc43518bc1219235ec12d8d0d09da3582158c2f10d36028421a82b1063e32ac4d984a90d1e18f436b90fd0ca6007c20f90dd0052415449a8caf0b3651746608189127d0ac61ba89b3086a0bc41ba84a917d21a6c050806100ae0ac21bac435198624ec21a8375196d0026090800900fd0dd621a82f1282a32ac24c8cc3126a11d401f860d13a221b44328869106e2124832888b06ea332425e85d719790dd66578bf514fe1e1ca6c828106ea14040f68367188e081465883df02de11041c68b58886b12a4178869b01421a3c23d8037086a0c7c31e87e721fa194c00f8eab084226cc92182bb0ca224d42918808886b10d436489b2886b1d0ca0a906b086a50f23a1c6c913661b2417889350e86443a404c1db1a151d0e01b847b04c602444e8880919991b26178869b01425054a98805700c212a4158c2b1136d194e34793af091211c458c86c917e9166e254868f275e490c31e82d30fce272420f87a920862b4c27a91070cfa2bec3a142f1820e0bc469d8cb307aa32cc187d41505650bc649582f1061e1b1404e8091047a015c66e4523a9a2098a187c65313660bc4048830e8703205c685430f861e194c1788cd5006e11ec306843113a221b44358869106e2124841888b0136333c2918cdf06960e0467345238a46172c66d4523886211ec04d8ccf0ca2336c22084d50b3633349928522861f194c4d9865305e2024466a918b061d194e178803708f624aca0a809d0ca626dc5d9818f0576076c68449a58b4e107a178c2f1197d24f625487e7191e107a29bc4ef0b290bc649582f100ae12a44db917502fe09d49e7818f1982547c24a85b90a6e330c31e93fd197a32dc3f3842109aa00fc3ca9373272a166229bc92b05e2015c8ba8cb50a6e32da178c9b312560bc466081b30d1e1a6c0508cab196e579c01f849909524ebc23b893d1986455c31e8cbd05760b4c3f389c90b9613543d18ad326e633244368849007e545c1408b1b23b524f601f847713a22194434888b2692332463e88f5057632bc1458c1685e324ac65b95e7036632ac65b803f093212a434793af0d3624f466191570c7a0aec16987e703da1e54661863d0a5616e423b84a9014232f426a8a9f26e64f7c4368865109222042ca838909de09e4178887a927b32dc01f849908ee2744306886d10d621a441b88492106222c9a48cc9070307b423b828b040608141289197057609e41c18381156924ee21a8cbc9257041c6bb893b125624f40838961813a353a49ec68f0d360284083893d1af6391404d800c927b0b542588107051a35845de82ed01360524716800d031e12fa49dc107197124ae083862ba19232e228ec62b01090ac63a986fd09121a3c28e8a9305624d52437c09d1f41081e10391908beb11f42fa480990de2024a9249118bf6107a3fac311029e28423d3c107057d1a8e14582911c19189e5de954f1f99186e2178a9e8beb46444538ac08aff))) (q (ReplayFast.packedGroup 6 0x676220861322d502ce120805909521a3c9d782e708d2016c15592290d76117484b80b309f205ec0229543033a093c8d0855506810676169819d078915568b5855489f3016c15586bb24521174254868f275e13e438d86430bfa43d498489728cf31e8c2f387ee8bfb0b9c23484a92a8617f227cc0b300b2016c15586bb212e0904254868f275e0b9c2349361045627c41e9840d9cca040627c81288167016402d82ab0d76425c1209415016605ec0d1810107a627c20d1c71b21ea25cc13288d082030164059817b00b60aac35d824109521a3c9d782e708d245b49b0822b1cca03849a986dd05ee17ac8e840e185ce11a43c1877d0e0213dc09440b380b60aac1208503081a016c1559543008a02cc914845d0d76090402c941509521a3c9d782e708d245b4127928523422bbc1a0916b01c2068c07b84f703d6110433c93c7062e082ca288701274a1df43ab85eb172a26bc5d1851b020119e638c952c834712a434793af22d64a1415581d1039e51b40d1830305fe107c10586d5278e2eec3f7840b0fde166c336cbd1179a1f0c5c4459b8d4a3322206c05b05561aec254840d0c86166a329c14b1bed190e16992f70f4a207a2cdc05b0952166a2fec24f0a41168e4f295b714e1103602295ef0819093e0228021005a029c732822906260d04569824e8b371a3c9d782e708d20aac914954308ba1484053900e8a4301148d08341250a503c094440d808a4eac9b080dd128e04a6220841880b312a434793af05ce11a402d82ab22da01645b5854504824c9447a819304b61884358831f015a1ab40f5851721ea1ea45f086d70ed616cc094840d09da0e667878de702ba393218fc1930a8a018c25493af025e3a941de851104760db40ee838d0605096e34793af063e10d412d425384a62b744fa8b4106fe2d7a0c8c0a9008a0424493909d01b9016625482e708d2016c1208059032210d41cc44ed948a27cc1c98a30886b0aac194820712e60f1e10e86ba873312a434793af04f2096e15586bb267a262413d830283230904254868f275e0b9c234805b22da02b418f8621246e064402d84a905ce11a4120831f015a018c34793af04b60e3613292851429096e347806300b645b4173846909524ebc120831f0c4248dc39d80ad04b60aac986830303ba07ac220875706490cd619a838d16a20e2c5c5438d87320e4c59e433595b22c4c1c78aea864b2d2457c839917490c7e056868f275e0aac35d933d045609ec0c8c2d303221d9497b427b9cca22d432340ad8d1e4ebc1558019005a02b4057822904624fec1328e6515a61b7a12dc24100b612a434793af05ce11a4155916d04b6188491b8927280204cc1de836d10820d2473294a480b312a434793af05ce11a402d82ab22da02a40b0805904b60b4c0c8862118064bda13cc2ab0c42087487a830284b7148435d420785a6081a129c3c718fe2b72120d41503650166054804505ce11a4155810901ba035422089470832008c02c8e650451081e97b83b705f507de7568b2a834712a434793af031a0b4c600418da9aa4a148ad41098152018c18b8313246e4a449cc928516561aea035d22f04f5016e08481071ae60904246805f0d1e12a4939805b121214ec0c6806b0c7a1f9c87e82530ca501ae084824100b606341fa826d0d1e4a7c02f8909091a49cc6878d871aa201ac66c8189157a470453e82c11556444c1df946d045901ae0848d3d0482016c0c68d51052e1a3c94f8d0f07ea09b402f8909091a49cc55e91c1154601ac4ec813d0286349c4d08cf480d705c402b84a900be01ac04380850a3a03b407993b903f1063617384690319016e120820703ee017c2469273034610d402b805a834712a4347863d21fa017c24692730a8a151c0d18253866a0ccc56f41f78482017c24692730952081c31e87e70ec61a3c9d782e7055a480c9aa846903ee0e32103c10904b633646c48d851a7a358c306827907ea354414b820719ea094c68791c102960b044aa87ce840f183410342798212362469e8d630c1a3614611824100be12349398529055a480c9aa9271063e1db409b8e0300ea158c67a425b821209046118a771b12358c1978de484a71c34120423d865e3f6a084c107047a34ec084824104a61a6c0508bdd047a041c66b85a319ae017c4848d79091a4cb49ac82ad0b364d52129c23d020e34ec11e82410212041c13c826d1af6353c1298a49047a041c0848241091a096c5b68d0d157a04441b38e1884f3017c484869b014212349968a7726b20ab49aa81af1af2343466b818909d908f6120805f0212242434d80a1091a1a3c25492730a7609e411e93af06862fd213cc27904821a6c0508109031a1a3c94f805f091a49cc55e8d071a6e0d9c04f8eb51a3e33b40b88143145109e612081090d1e4a7c13c8325012e3ad42be43258482042434d80a1031a09e46ac85fd08623ad419245fd8d3602840c68d4c84f31a6c050818d00be123493985290d1e4a7c25480570bfa3ad484982bb04f2190c21888048c873ad443b42799a1233bc1b381ed0516050ca8c82788bfb345c6ac8eb511ee33f20c6c05f091a49cc25489090d1e0ab49aa93af14fe2a4c32190108213041c084818d1a7516963b4808883ef507c3ec86788347068c0fb805a8347017c246927300ae068c21a423d89521a3c31e90108213) (q (ReplayFast.packedGroup 6 0x25c04e8dce83b3102c2c281d8822f357c08b86a281ab03549a68b7081ab03541c7838316b5035659a837d167902065788081013e08da013c4a90d1e0164013820701a9096e10393af1d4a0db428842318462090642081ff0db908c62ac8df103cd08be19581f3005a08ba0c6c37f16b9009e02c8027019326dc4d9402780b601640cb802709521a3c9d780c906264a140c68179034604a4a6a946d0b4e21020d1c0872419063602d819709521a3c9d78313018e011403191a108820632064c05b00b2065c254868f275e02b40ce80c8832f0ccc0d140c980b212a402d823101921c4c1168196819302b402c80c9033626ca0dbc84102130b6c36e40c9804e08c4064805b00b202b40e781d102c212a434793af22da09044e5802d036e489c89a80570b8e1aec38c81090fde42743c6424f87160de459c410989521b5408484c3083d090602d804509521a3c9d7822f06c607cc89f89b28463016c02c8027015a058402284a90d1e036c8698021014e02ac016832b04620b6c0db92f70b4e04a2118d3cf09fa164a109ce370afe3f52105c7f10f3e48820d1c32704e20c2a0cbd13b250e084a013c4a90d1e009c103805901ab565c4d9402780b2009c183805b062626cc254868f275e016c06a80a706824a9432286da81ab0184290402d9396065c138402789521a3c02d80590416016402d84a90d1e4ebc056824113960354022916d143206747cf80272756036407b802d0156251411881a301661adc38c875b0e010906254868f275e016c02295c7045e067431b40d589521a3c02d805901aa082e103820a847b0f5c7b183b725ed089e09580b284170ca419b8271250e414c4d9420787860efc36e40d580b6016434d80a109521a3c9d78045040e08c401681f301aa45ac13a4207815a016c34d80a109521a3c9d78045033a4eac06c8021005a029c11781a303c212a40f48f970251068e9d782f907ba453c0cbd05914a504ae09586531c9904ae0af81471e99042638c90e4816717645088a1b06fa283a056c27500b312a402d82ab015a02cc02c82070c860f1a059c0ad00b6090415594d704f202ca080c1011c6605746ec410182be056477f40b38556068c35d4059815a016c120805909521a3c9d782e708d20aac127819d062e0c4c94280b301a6040410e8b2b289a0c0c98681dd121e43cc3ac898b047a13e2080c2e708d212a434793af00b60c4c94282ab29ae48a422e8aef04161104a2893a51c6e3f54491826281670b9c23484a90d1e4ebc02d80ad06264a14155824f00b245b408480f7016624c459540b385ce11a4254868f275e016c18982ab049e02cc91440f78752387c71940e19c0a38da056c24100b60aac281805b04820aac02c84a90d1e4ebc173846922da03dc080862101c205ec03180ad246e0e34939873b063e0c0c98681dd08821d5c113832481c3016c15594d705ce11a425480e104b622d420689f1220a0f7c4b192f681c30aaca6b84a90d1e4ebc07088b5081a27c4732910507be065c18740e1855612a4347944d2a6a04ac2fe80e1157104ae25493af077a25140958841071a52941a3425b855654d41e2825b1571103615588b50d2e0f7c4f843c5855654d42fe894504b702b4097410181ee016c12082ab29ae12a434793af05ce11a435d825b26c208ac45a817b1cca27c41ef910525ee04049a940f780b60904155805909521a3c9d782e708d245b4022824f078a05843568621033a036c20682651cca0e34942944d04260c6c07b877d0eb2074436e898b05761a8e71e8fdb091e1a8a206c04501b60b9c234822906060bf401183d9039e1032356c24100b60aac254868f275e0f140b082e708d2093c02c92290d764d84115847304be39948b58de90e3203dc0e782ff0d4b0aec6b18cbb0d47203c68741d99c66381c71a40e1815a04ca059c45d0a410166254868f275e0b9c234805b05560164059862101c205ec0ec80c701a6087489c8313040e4a140f58b7509f311043a6943f12d6242c28d895e83b3016c12082ab0a06016c02c80e102f60114059824109521a3c9d782e708d20aac8b6824f0d460f640ec928509f11a8e02d82ab05ce11a4254868f275e0164070817b049e0114059824122da0c0c132825f250a45ac27cc0db086b427418dc31b0251103656980f7aa5a03da109c71302510386120805b0952084c07082d307a610d497b83bd0d490386109805b01661884a0a82ab09f2016402d894501c2084c55c80b3048212a434793af05ce11a435283df07b24a1420686a28d4b016c15589f081c3084c02d80b30c42505415580e109f3087487a88d08427016c02280b3048213e410982ab05ce11a4254868f275e0874103824f06264a14018944d0d4a0f7c015913721e51a9602d80b3048213e4155821d0605155623d8d0281c3016c12082ab0a06016412080b309f22ae402d84a90d1e4ebc17384690556251407089f107b24a14351820d043e399461f92f726a651342aa46a3855617f434bc6b1003a43e43ad8029045117f659789ff0e7227ba070c05b04825054254868f275e0b9c234916d07be17f434b82651cca4a140704697855623422fec24107be02cc02d941509521a3c9d782e708d20aaca2688d104ca083410f8e65250a155607a812889f3016c254868f275e0aac28183c5808a0b9c234824f01aa) (ReplayFast.packedGroup 6 0x4d54a9a845d16564a1487e820704b610540bc8c11247e079c9fd94510f561fa42f5412d8162016402d80451882006c254868f275e009c310916d025a1ac405681791366435402b8085039a0422096c0b100b21a3c094c12d04a5042602d804509521a3c9d7862122da1ac439d8ba90eb637d418d80da8163006c254868f275e016c013862100b245b434d86b504b202b40bc840d0d1e12a402d916d004e18849d7869b04b21ad4056838d003605ec0bc86b3044a088c10880591366435402b93cf27f22db401880d51bea1d8c3f681d8803712a434793af00b6009c31080590162006c12490d5021243d408281910d62007439d875b04524fec01184c90251064602d80b10036009c310810921ea1a3c25480590492041409a9535025a04cc55c85fc826b0064acd410980b2006c86a805b049212a434793af004e18848b68109063a4ab409a86b10e762ea4056875b04ea4fec0f084c908824f0489941358036009c08492ad0a2e01644d98275279e07a419285ea821301643478109025b12a44d9827500ae02140c7838c821302c44f840e986261a3c254897107c200ac9d791ad250a1884074855906da08c2074c68f095225c49d793552a6a1174189868f250a0f8c59580ab125a4fea00dc05b00360c4c0588059008a3104254868f275e0c3c13a401b8162016402d8045188212a434793af004e45b407481050452008c21a801a820b1c241ab802c81d3016c01380b100b2011462080e909521a3c1c689f081d312a434793af0c4245b491b8190816312a434793af00b6009c310805922da1a6c1088223044a1ad43598259015a0e340748ab921aa49cc05980b1061600c2058c4a90d1e4ebc26688ff01624fec116832d067229443b191ad021103a602d916d004e188434786b50d36096402c80e9020a25bc86a927316fe04b45b1805707660b6a096c0e900b6009c31081050abe01644b782230d6645b4254868f275e1ad434d8259015a0e3413a927316fe2d8c2ad82bb076607fc0eb8117143e03dc2058bcf169e0e0c5b7410580b20c2c02c802700b6088c359916d0c4212a434793af0d6a1a6c12c80ad071a03a413a8225211e24342208227033a041420c841b17c2237426587ad09f903a634784a900b6009c31093af0d360964112822300b209d407483d7033a2432074c69b00b6016401382230d661884254868f275e096413a8225136603a448640ad80c60f52013c12d00b204d438480ad214e272c02d8027049212a4347802d06a226cc13a8057010a22d40c7817b048104b602c81350e1202b48538027049212a4347802d06a226cc13a8057010a063c0bd812c826b02b40138059095209d409a81e3105a074c0ef8359047a231a0f1c13500b209d40f18208826b016413a8135081a04d402c8275046a243c1c489b2846b04d402c8027015a12a434780c904ea081c0eb83e306b60d1c11a83c51571082609a80ad004e12e41ce8441274a0de209ac059004e02b413a84a9041205ec09a80c90d1e081c0c9818f26a60db642091130db904d6013820902f60164056827500b61a3c35c8459088204d428b93a5124603240e88193061b1d5c5d041358c2612a43478ca9250e456c18689b702690c360c79113211a4bda104c059004e02b413a81e103d217ac516839c825b2ae41c680b2815b02b402c84a90d1e04b485a835d0e120ccc016412d80b202b413a812d03a60322096c059015a09d409681e3839a0322096c05903c626cc34784a90efa016c013851100b209d48b6812d09d9078e34d8059004e02b413a84a90d1e4ebc9da8bf704b208240f18441004243ac8ad42098fe247441cc83610459078e0ea812f09d903a62548057010a021c07481d5073102b610484a90d1e009c02c80ad03c60db4186817b077e0f1a1b6c7d907ba2104138430d83c602b410484a90d1e07a40f087d710821b7402c8271064e1c24254868f275e272c59d877d004e016c8b685110722444c02b8241861a27c20f1c0ad0412009c02c84a900b61a3c0f183bf06da073c4c487d907ae4a1c120436d804e05ec02c83c683c702b4104805909521a3c1b681e903c6243c3ec88410dba0e24889436d815a08243be84a90d1e1f5c3f188410dba0784254868f275e009c02c805b22da1444889836d09db2ae41ce43a996ba2cfc1c18b908413082402c802704ea0ea40bd83c7081b073c06443c783ce0f160c789b287530824254805904ea1a3c9d7869b03d20f5c1ee8259034626ca104c05900b61aec22086130752082410b827122761c7c19289b287531a3c2548059004e09d42208613276a0ea41dfd3f913650ea622093af073a2ae41bc94f728024e948a787db03c21b74103818f05b50e762208a411246198c53243998fda1fc43d28ff486f3374c6f0815d1c910c3603086b706f2171a096c391031e0c3409643918d1e4ebc3c1877d246e144442c438989521a3c013805b22da4ebc1c888b506da2ae42d184411572253a1b6c18f2a5e04b42a3875d061a28bc6544317862e2da45988389169904d609a83bd0a221b741b682da872312a41039596871b0ef4a2c894486f337ac5b643478732168c6d9432580ae12a484987e90daa0c1218fcb55193a2d3a18bca4514420e0c509430fa35a26ca185c057136504ae276812b0e6a0e741c88b86860f00e4a9142379abe)))) (q (q (ReplayFast.packedGroup 6 0x6c0ff82ab055e02b4083868f0c32188411286b508760afc03084b107e62db49d789291af61d8c91b854b099a1f7455d824714b1034602d81ff05560abc13a8107003602b40ff80d108760354a2880dba74a35ea06ac10700360a0402d82af05561a3c35c811108760afc418845517ea32a49438085031e251418b8cb9026e07340bd891f03b1034602d801b03fe0aac1578107057e12c413a801b00b610ec0ff86b5044a08440568a0505560abc083868f12521e7c9fd80db099a03546bd82bf01a21f6c02a8a5881b7006c0838b6d057d035602d80ad140a006c34789290f3e4fec0ff82250446084415582af020e14ec26284cd057e034402980550732036c06a41ff83fe006c9aa848d020e044421d81df15f908261de8252840f02ac92b41ff815a1a3ca6293af0d764d5424681ff040e0c0c81981b2840f006c3378669036507fe02d801b015a1aec9aa81cf091a16341ef83bd11a2087412941e980361e9a0f1c3cb0751077e14282911c25074e313954f1f95073e3478455125102b634780ad0912045c0e986b8833b3fc4718809d1abd045e855805a815b006c21f80ac81ab079c0f4812702f502b606a805b0d1e077c4fb819d0036041c08b80ad076e088437a86bb05020be44b788fd040e4012056c11701aa016c34781df13ee006c088819d020e0afc05684b10e7e0be442683e703c64a1c04281cf062d02b634786c1015a0d5c1a7822a815b1cfc05683e903461cc432f8c82822f035402d868f03be27dc00d819d020e045c4d9808704ea4d7c1b786f50c9604ae4618d7a822f016c06a868f03be27dc00d8111033a041c0958117057e13ac13a8cb90962021c9af91ad0626082208bc05b05021a3c4fb801b0222041c15f84eb04ea12c404381e326be46b418b813703fe085c85a8117004232e40ec84d101b6082647c809d0a150766247830710de3f2a08bc27521aa171c849808502460aec0e881d9022d07fe9438a2706c504ae083801b033a016c08881df01aa1a3c4fb86c103ee07fc3a882bf09d609d404291ad031e04aa103ce2b1fee3ffc8748fcc83ff0d4405641f78bd61d5c19a40d5803610fc00d8111033a03543d98917107d035602d88df0d1e077c4fb801b033a041c06a835b214e0f8c94383b520a60afa06ac05b11be1a3c0ef89f7003604440ce8107057e09d425881f703c64a1c042831703a203542058d7283ef0d7c05641e389621a3c36b88410c961bd428841df80b642ac0e941d99772076463c8b84825704ac189817a83b32e9c5d287bb1745074e083801b033a35ec0e9843b0d1e0afc03084b11bba24a452d86b503b204140438a5883b3006c34794c512521ecc21d8111107d074e0ce805b0d1e074c24682af0d7d074e00d866b020e1a3c0e986b516f20afa0e9c05b0c42006c34794c512521ecc0c2419d80b6006c6428489032f10ec08885eb061903262af80c8832338ac1318fcc830b237c2af82528037016c34d801b030a0964254863d0fce1d6434790fd275e18748b6819113921e8c119867d24821c3c94386350e010646254868f0c7a43f43f393af0c3a490c8b6935316ee15843ec869d041609a411984f710f5061600d805b27da499c124801b0d1e016c30e84a90c7a1f9c93390fd275e4fb48b6818513921e8c3d482330cfa4904943841f09ea560c16b89b2830b006c347805b0c3a1ae422e93d5095218f43f3926721fa4ebc9f6916d030a1e7c4d9863d0952015c16b841f21d6171c33e87450e820d0427b8700830b12a431e90fd06de1bdc373818511c20cf427e822c830b12a431e90fd00ae0b5c20f8adf21d60cb42e389c082c31c7c1f388e707c5006e02d819d03a60abc00d848924522fd434789350d3606141938333014231340cb874904e21ae46488e1702c215bc2d1418580b6067400d868f0322122491481850f121ae20c2c05b030a006a0e9c01b0d1e122435e419d80b6188400d916d0d3606440ce81d304b2389a0e9c1610035067602d801b03221104244916d09521a3c1738c8508d22a4c2098966832312a434793ae830b45b47138161a1aa1d4a069c8df213e08aa066c99d15ee2c0a035c06b019a034c2ea8f6e825b06147348e7682532e2458782ef157d04262a0856c81d300f401c8cac80d701ac1d08f7681a717242dd8f6c819b17747c085c51ef503263888302818f358c6c38d85104633d2058c8df224a08aa056c709139609c482c823f0dc1016602c85bb0ba23eda02ccfc30b8a3ed200dc05b2156006a013c24f1705008e5748ad506ee2b8200dc059003602b4011840d02f9008e02c801b015a1a3c2548971113e02c4013805b008a310408280c729ba03a4114802300520422063c05b003602c434784a900b202b40228c41020a031c4b893af004e4d5422e81f700b6006c058868f09520164056804518820414063935508ba4684a9a8971113e4ebc013916d0452036c011831b019225c40b083e70f3e1b743b5812503fd03262068178818f031c09a40ad80360164056817b019a048c06440cd80b2016c01380cd21aa0c2c59540cd804e016405690d50952016c8b6868f275e0924310801b02f648dc39d80b1025102b6058801b09521a3c9d7805b004e188402c916d008a31040968313019a1ac4056830f02f1033606980c7019a016c18984a90d1e4ebc013862122da) (q (ReplayFast.packedGroup 6 0x16c9f68026802f041c00d802d0036005c34d810705d202b401187d90d1e12c4494890f01a20412016c0d1022d008e065868f01a21a6c083801b05d2005c056805b021206dc06d80230cf209d2011c01b0876032c34780d10e121a6c08382e9002e04ac258802d06ba0d44056805b021206dc3be851101b604443c380230d6e085c5b68d7b0876230c881934304ea32e47cf896111f1036e38489cb0faa0d7c89d9059047e1b62065c1070036042406580da8257041c00d868f00b604240db812a81971a6c083801b05d202b400b87d50fbe1cb4347805b021206dc068878702220afc258883110821b5c45a864b0196145c11592870d6e2db421d8161116e05ec55c8a2114260ddc5184161a68602140c782748213016c855868f0036005c34d810705d202b4359805b01a2042410e8161106222d4088843b0045058600d81070257034415f41098d1e006c00b805b0d36041c17480ad003a1acc068877d087635ec15f8061096206743ea892881a3016c855805b05561a6c083801b05d202b400b87830d1e03443ec83db0212484436b92f7175a0bdc8034109802e034434d810700360ba405687d9121e016c155877d0d1e0074494819708ca12c40c840d180b60aac06882d505fd0346083801b004f18ac6b9401780b642ac00d869b020e0ba4056801702fa01844848108802f05f4244802700b603444848017005204ac914816082571a6c083801b05d202b402d843703a604aa0c8c69b05d2044421d8191033b247452c8abb27f60cac0f98207048d05f602d869b020e006c17480ad02fa01840e7819d0399073e00d869b020e0ba4056817d0213042402d81cd804e0734258890f0d1e041621d8d7b020a4e92084c6b102110736258868f05560b54200417d820e006c0be82be833b1a3c30c86210d622dfa0bec0d1095a1a6c083801b05d202b4013890f00b6044421d819102564e9446182f704be440c1b986e90f1904ae34786190c421ac44b38b7e81a3041c00d82bf00b60aac013869b020e006c17480ad0d1e044421d819101a248440be897105ee4222068c0270d36041c00d82e9015a04ac9a980d1032f19bc17b86d881a3006c34d810705d202b4013805b0222064421d82ab121e085452c402780b642ac06881070036009c484843703a6259a013c19d020e006c21d82bf1af6016c34d810700360ba4056802701a207340cb93a4839b237c873870f04561e3435b83f0833b0344256868f275e016c155869b020e006c174819d05aa19a41818243117a0994534419d8036016c01382ab0876041c088819102fa1a6c17480ad21ce065e46191030dd21bd43c6417d8456237c9d240d180b642ac34d810700360ba4056817d004e016c3478197091248a40e68061096215cc0ce90e7022210ec384935301a10736013805b032e122491481e8832f006c0cb41b7891a409a0bec027020e006c0be80db8876036a0bec69b020e006c174945f0159009e34d810700360ba4056805b0d1e186431086b1004e2dfc0888b228047077c01140d197720344336402780b6006c34d810705d202b401386b1039a042634784b116da1aac49440d18f8a2e0a013c69b020e006c17480ad022210ec06886b3004e0b4c17f40d180361a6c08382e924c602b2013c05b043a1acc45a8027004502b600d805b020e1a3c05684ad01a204243d193af12e224a442086d713ee2fd49da81d10d76192c37a81b7011223b444c888d019605f421f81d3062d042634781cf0d72016c0e78c85015a042410441cf80b6073c244801b087e03448508111015a12b408382110415074615586ba839f123410c827503c2016c056801b039e1cbc25680d10422122421f90a10222041c110832b14b20742110c4ad235908660f0805b003602b425680d104221ad449241e180b6006c05684ad01a2084435a848d087e041c10481e1042b0b3c17e41098036016c08381088413016c00d80ad020e18643108209057d0846347810505560bdc12f92450d75034605684ad0036016c34780d10f462fdc49489f70d760aac13a420ba74a074208bc117057d0826347805f091a2dfa0f0c1d3211e29640c840d1803610fc06840d5801a3d82068c05b0d1e035405680d100c2242400d8111095a041c35d82ab03a207843848215005a085c117835f1186192c37a8089107d07fe0cd94e083c3041c00d805b0222018448486bb0556074434789f704ea4e9446f81d9a50e4c720e8d0051fee1dd45db4109983e23c206ac05b0c42186405680d100c2006c256868f275e2dfc4948ddd0212123435a87a901aa09d40cd81d9043a4c7401081d083b30344347805b0c320184056862116fe123435a84ad275e006c49487a902123774484819b03b24b848d6802106260d4c997817b03c1076609a81d1a65e0dc412940d5803619a4337830281a3016c00d81070d1e034405684ad0d1e035402d801b04320874104892881a327dc06886ba839b42ac15f40d580b6006c08380d526aa1234468412b866e0edc1d984dc81ab0abc068c2ab057d02b602d81ff05560abc056801b020e1a3c0688c750e12085435c8455020a00b415f835f0fd21fc41de827500361a3c35c843b02220c5c22a810703a238b436a812a81a3016c0ff82ab055e02b406880d503d209d434786b908aa068e4b893af07ba068a06ac0d100b6) (ReplayFast.packedGroup 6 0x4a400e92110d7a02c4237869103c2031c4c4822b187e411c0fb8441118603840848b291caa0b2c6e5410981223394a658cde820f0a4458f40c7860606341328972803b005c00d80a700b604a43c482ab1126007430c80c904f207640c683d9043e041c08488cd1c76031c71a41098f02042461386e28213358c2ff8789002e362470b821105220baa083c0170556029c00e861907b2087c2ff8107119a32dc218847501d20ff4434888b06963302083c789002e02446728cdf19c2031e2208108814f0aac30e82672a2e4c8430f82fd23ee401a02dc0a70036031c094802305564cf400b889300b6537429281071ac603dc1f68135041a343c3788eb11d5e137c75b41078816041a02dc2ab2a86440400b805a826b38ec71a8ded06ce1e645be410784464e4c65b8107110e390c25e41078446041a063c2ab014e4cf400d801704260f641e9890f131208ac12f812929ba031c323827b06921b943c640c7826a358c06382191c760b2c6e142199a1e36142798d8c842704a400d801705560c0c873805b9126016a063c135197604d46b180231b12343c06381490e0d031e1f68d871b0a3634063951f09421a3432a918c826b084c65b8cbf198632b409a8cc6842702446728cdd19c2332c66a813588624fca053c0230c420aac00d801d002e089ca6e90ff0f1a1d7409a85250426029c35282fc814f1bbc1e9825f221239948b580a72ba9084e20582232726089209ac01b0c42089c3c6875d0dde005c155801d07a60f64a6e80230c3217fc3b68973026a08646b1821f0442084c2248e330ac6376210fc3eb208e495a09ac137157204cc13d81348433102c2ff821f04324e4a113c6210556032400b889300b604a2112c223119a32dc21884bd020e221a111c09119ca337466a84f31999088600b8129004618843b6821f1ac603a410988cd04221242109cd63025215ac10882910425087e2ff840b0432233465b80e90862533210cc09119be33746658cd50a5617d2108c4211b0e04246c6420d8072358a0fbc4211186248a0f0c7891306425c19d83bb191a2c820c6c9f10aea063447741d98f02425c45a81650a7e0cec49341a397062ed43e18bb8831b0c7c127818c82f30a4472841079b2a331a052d01d0b76409202dc7570bd619b2013c5d10b8a3f7a00dc01b27aa0abc93389b28047123c05285551c39006e011801b02e249d200dc9b3002e009caec801b02520aac21b86bb0c42157c0bc401b8556009c35d8619298a0f4c1ec944d002e110439992850036041a013c9b30046122415586bb0d7e009c088843b107e1a4c04483bb2c360cec8b786e2804f008c24482ab0d7e1aec00b85052a6a53140698be10882009c17d81e11b65009ea5582e3082e4eb412983ff02ca586a011d0ab1366005c01188ad05561aec2ff802700b6166c818902b1d7238f47ed862f009e123c01c842723f1016e011805b05561aec00b86210abe576421b817982222ed45dc87bb176d016e855805b1366034c00b82ff28b62f84094c59b1b1d008e855805b298a008c220873280471aec30c94c50046005c09490a7289a0f4c00d412993661aec30c94c5002e008c1ec83d3250a1104083c41b26d60bf2011c0230e5a1cbc5f08c5881eb16944a2806308e1008e011805b855626ca016c4551ff5008e35d8621004600b417181f6805b1d1c3ab85eb104204a46af40238d761864a628017289a0c0c171801b04a60ee417f401b841a09948238e65043e03d443d40178d36016c00d8017020e18749f6861705d2008c52f802d02f209d43d180610d1e179c0cd88ed047636fa0bcc01700b6006c34d810705d2008c52f817927da09d20bcc0230d1e005c02d84b100361a6c08382e9275e05e400d805b002e008c016861d087229b492081d882f309a48d8402d802e008c00d869b020e0ba434784b1275e084402d8a5f0c2e4fb430e802d12e2088410c87d90f061df43f187e10e02068c1f091a314a20d5c1a7822b0d6e2db4262854709921cac0bc87d30362162c7f94219802e016c00d869b020e0ba40118a5f0c3a088434784b1005a25c49d7821127aa068c1f08899111a0d6c94385ed04320b620d1c68f0442006c34d810705d2008c25881a30059088600b868f004612c4016897100b6006c34d810705d2297c1f1835706b60a7a10cc69d212500b6110821900b6005c01184b10d1e006c34d810705d24ebc1088a5f27da09d48d8935f04d222d421c802d0eae17ac5368b8116ca0d541bb8b4884330864110c05b002e008c258868f00361a6c08382e9275e297c9f68275236210e4134874514d9086602d8017004612c4347801b0d36041c17493af0422297c16b93ed04ea4d7c8d88269087229b413a920d06aa00b43ab85eb17022e941c78b48842f586c1c6421588fa2b02108cbdd12e9082e0ac8dd48413120c43f420782c631ea0f9c42f119d07a62418bc883c3194452e41df89062aca0e9c4832b4d074623a8968839f0a3c20741cd885e2c420dac03d0369034e84780d2836f1204183419d8aa255ba0cbc485191506462418d9a82fb11d44e840ad866602b20bdc541251d058630c8ca4827311f432e412b8506130208bcac9237904262c3844a820b0a2c09c40db87da27a2068c28f2671032e1ef87ea818b11e4a9340ad867a0312016d1a51ac1008e083801b002e))) (q (ReplayFast.packedGroup 6 0x1e6405287b9002e4cb465b868d051a11ec01b82271ac2067490a95d928b6047cae483010bfe342c128820325c620ca0cec439033a2ee2113d3d307022eca066c0ab014a005c3cc87b91ace03341f7898d1ac20876a2d8bb2819b14ac34685c509421e6406681c7273a0aec45788d317661654201939e830b4924444410788722ee2070c017020e061469b87b91966123493882ad0a0a03820c2c107015617143cc80a50f72005c8558cb5215612841559515196e330c34683ed08ea10c40e3930b197e14c42448caf0a0a53ac4748bb8823f1ed4449945b033200b471641078156029423d8107030a047c3468d3f07da1714250842f12fa4c2c67685311176341a109c505163d047e05280ab023e11ec3468d5303ef0fb42e284a1085e25f49858cef0a62065e45d8d08830b041c0c281351a81061608f8185050243a46aa4185815602943dc801702521ed490a95d90f5e224ca2d833703321b9c37a93d50d76094c84d8649030a356410e843b157504a62e287990f72084a08fc0ab0f321ee400b82ab0522047c58f4107802e02ac3cc87b90252122469c8d4d0556141408341299a72005c3dc80ab0f32171423d819702523e920cbc4a10556359c34682910a56065c4a992b6823f5764a2d82fe815707dc05580a5002e047c10f89430443268468d88f71a01087e04e8cc6823f02746a490ab198d02ae00b8d8d014a005c055821f1ade357400b932d198e029423a8017052207b4a0982211a0222ec68d8d992a4a14c41b381470ffe4c3c83288710956047c64a8d7e8443149c6cc421f814a02ac00b8d6f043e005c6ae421f802e4cb466380a5002e352414882ab2a2a36c421880c988822bf2055c017019235bc23a82211f8e02ac70d894313423cac527821f1ddd088624a85c50442331c6d1848d134249c4156852b1a0204dc09c42218156368a10fc36723064e0c87040c9802e35bc0648fc71f12087c8558e1a843f14ac00b803902be186c7e040c98192331c24688e51a91032609a8da2814b03246c380c9014a087c110879913fa1ee400b83cb044a516c1268b92844b2cb4aec8b26844303240528d50843f03240fb418d8d1a063494b4211812e337a064c0c919be025c0528d570193032424687b90d36028400d821f0422025c7f390b10032195c2be4211814a334c05287b90d36028400d8211044634da10fc211092a1714064848d0f721a6c050801b043e025c858822107da11d41128a470ab908963cc8e81286a4acc48242219d2e39f472e847710b9087e10885c50192123405282211d0e3a341f684750eea42c410f8e5a8443084406487b90d36028400d80a50442088e34682cb17960d32110c5c5091a3e1c7c1847707da42c47708775043f1a3426d86648423029400b8ce5002e025c6ae41d997a257645c440c993660296064848d265a49c485882ad026e058c0ec8d631b0e005c05284a11b0a084467a421981462782108c52b0b7604e2052d01d014a3adc7a080cf1e0d0766064848d0f72005c156850524e2058c09b90b1265a0b9c234801b03b20fb423a82111b56125c68a8d9d19f614b4a504211891a1ee400b82ad0a0a49c409b90b1265a17141088799042717ac5e842118b8a1254156848d041b368c68081e18a5604e20ecc0271ad235bc3cc8bd1163e07741818b9327fe0e2c5ab40e18b8a35243cc8bd1163e07745c980e107262f92064c0c9197603240ec8cb71982005c6638cab08ea579c1a5888910860d320ecc0c90f720b9c234801b1965032606487b905ce11a400d81e1041a076469e8d8719b21ee41738469003607dc3cc82110ca2098c00b91a502de07dc210848912fe343c29f916f01524a6c948853f28020b9c2349399011252dc1ff86ef03ae107482182e50601084667a82a10902005c188815924da343c0b2853f0422160c90a95d9112602ca108c1650a7e084a0ecc1e11b0e078466c81e103b208440fb42138b062872108c4a10f32068a0fbc0171b19076600b87b905ce11a400d80c9091207dc0f08f991f2a35143cc81d91f2108366b181e183c2443c328872704c5078600b87b905ce11a400d80c903c212240fb90d7007211ec106810920d5083600b8d45086235243cc8441177107860f080911d3107863dc848903ee25743cc809103c107de9a787af112630620f0ce9b0f723a540ecc73717c642843a7909f0f260c020d1c68d059649440c6c8db0d9904d614890e882531dd42f58bcf11262f42070cb1f060603845c94109886216a40be40c980461ee417384690036005c0648d6307da04246598e331b8638ec71a852b016104260648d871b0a03246b187b905ce11a400d80ab1a7903260648cb7197e1ee41738469003632cc01f80172726073465e40e1871632045ab40cda73a530a064c7b905ce11a400d809119a2335466f80ab19b902c625281ed0d1a0b2c14591ca81570a8487440a78bd6208200dd0ab0035016e28c80cc80572dbc1bf8b4e803b19b400e87cd0f8a2f8a00ec66d17261f045c7401b9366005c00d8893014e016c00e8045002e029c3c48489055604a407080ab0d7a02c4243869100561104181904703ee068a055c0450f121e0415580c903b24fec084802b82de46e405584e100560372084c303043a0632070cc27018f2fa40488bf0803b006c00b80a700b61e2424482ab1126) (q (ReplayFast.packedGroup 6 0xca461481f684332e4c17a8bb31971083600e802701ee07740cc81d708ea05e401283cd0f72005c3cc84890a0a2c7c5c98cb9015612ac4db959d27861084218828b164a330c08d8cb283af005c0eb8e08833303dc24485c5003a1ee400b8199055a141405287992959080e85582231a3d066607b8027003a1ee400b89150f3206640e0c5f1038107de1e683a8838317143dc81c08333005c48a8dbd03320aac1118df883331ee42e28017122a1e64244819883bb009c00e87b9002e17c40ee4179802e331a07bc0270b8a00743dc80170bde03dc0ee817903a2078e1f38bd91711074600b81d11eb505e62e287b902f2078c2e28495198e123415692b900e6010409b820c82f312542e287b9001a05e43cc821d17a107762e287b903ba3d547d5879917b207620eec5c50f7207746b781e38f3207065e881d90f6a0f0c0e08a9683bb1ee47af8dfd0f321234156850517a103de2e287b901ee02960528d3282f338247be848d055a4ae40398041026e078476f40a5812a3392013c01d004e02940bc41d1892a171400680ab03a23d62052c017014a026c0ebc4950b8a003405581d11a5102ae25580570f3212542e280aa82f3007441e40ab910e03343678881057618b484d93a1083d009e055801d004e05e404d8065010200e43cc848908f617143dc8091033a0aac738810904c610bc73c419d802e066628294ac82f3007404d8aca8157171400e87b9002e17bc05580f78f322f440ec921511262dbc1be8bce8157007400b80a5813634ca013c0170136319a00ec01d1b0e009c00e80a5002e03dc4a188bb015638846518e508157029401380f71176005c083801d013a3e9c0558fc8820f12248f340f7803a03dc0838cc1134242ac094cd1519f623dc6a14107803a355c00e802701ee4cb466040f7803a029400b809d08f61a6c0508d691b5600e46ab8d15186a0a444bf836703b6350c15d82ab15162b9484b94c481573bac4be8fbe804f0074052802701563f4c80b89431c6a4f4c7f482912b3e4032055c0a5004e250c011801d1ad202ac7238943002e39442e8939307da4f4c525868d27e64c2c6eb8dde8157029400e80271286008c6b48d9d031e02ac4db803902be292c148963d11a9009e00e8017004e3f4c81290171e7611f4a7d8775029603dc71a89a121563c047ca84db0a5e4bbc2b340f7a02e005c2799024804f007400b80f7004e0f2c0838475025205e47238f49134242ac7858f9b02860c441418bc482f303dc0838475025233044d082c3050e3b5c4be8f4682530f2c728903b1e9e268485585d10eea052c2968f111f3a0e9c2b241079c423cc44d090ab1dee23dc7c64027802e029400e80f7004e3f0c7238f4921560ab495c8f9b002a0d9c1459521235d009e00b801d01ee009c2e88775002e36ac24b868d198226848558d430516041c793814b0a5a0d9c0e54107a15649c41568b0f163a077484b8aed06062b949ff837715b5009e9fb8fe3004e3f7c79884770eea14b40a585652312228207bc065120e35a407b849700720fb423d82910d1a01a43ff87f72a3e367207bc06520763d3c2e8877502f254fa055c0171b550076055801d0f321ee400b83cb014d0386449832903c64b6435c40a785ce0b0c112945b014d030e161818c814f2e4c4b782e705864f6c596405989421a3416181d6803b029c6a88059014e067405280a7002e01643dc80ab0f3211a424491e7003a07dca8a8199018500763dc8057003a252a02cc0a70156029407b8fa31f6a0fb423e80591c2a250c4d0812880b3029c02c80f71f6a02ac0708fa281ef016405380ab0f3202943dc80171ac6041c0fb9515141a0fb407b8219040611f46c24219a9f614c479c42038d1a128442784531092420c8708f390a5e3e4a07bc13724e203da0fbc43b02222ee490a95d9112620fa0ebd5e120ad016623480a701561e640528057095607dc02c81d71f6907de02b87990f72005c4a593d3003b54841ec87b50039075e346852b11ad00765c9894503ae2df400e837706aa2d5a0ced32d19750666240819912fe343a0ccc2910d1a3e3c78f853106ce051c53d41299e463b9c3418218823f4acc4504107814e030c14890e91b0903867d692b310ca52bc7d940c39ac6029e05287b9002e030c05387b52bb2224ca2d819921361b0c21c91a5176a2edc3e48b82814f030c23a80a701561e640528017020e0b9c2e284a100ae12ac84982bb019a12f42109396819b12ac02b85c509421e6444788870d9e2364440862d20ae107c22885368187029c05280770f72005c06680c30f6a516c0cc809d010632dc00a8c48818702ac05285c50f322f440eb819d1ac1029e05580a50f72005c070820308ea00fc0538489023e04a43da934f1126516c0cc86b9213617fc061822883af4fe45d989b714ea075c5c9839506f62f949158b7c825317143cc84750942354c083842f03a207dc02b84ab0d9e1144316941b26ad047e0708203007e11d405585c50d3602843cc80a50f72005c094945b023e2ecc2ff91a5045352ec1a5412997a2041c4a593d327f226dc1ec8a7512361a12083d1a5020d029e0708203007e11d405287b9002e029c09487b528b6066484d80c306962224312811e814f171405287b9002e04a4aec889328b6047c1808711014d04a609480aa8407353406680e10156) (ReplayFast.packedGroup 6 0x71a0bcc4991d9504b61f6817880ff16e429583748017002c6ad800b025a002c03f89d31aa104b606f8d4c80ff04b4005807f1aa208248c38d5484133534101c9791aa507de219820883c735342178d52810351443a68f9f226501fe005820f1a99002e03f800b144a01fc6b1400b8016461c03f8cb7013a078a03fc0df1412002c04080df00fe07dc09681d99d6a332c59b8cda810301fc06f808103ee01fc06f800b025a08dc06f85e9013a37142df81d883ef025c03fc0df00fe282209ac0c12b120e9203fc0df09f6363c00580df00fe04b466c89b302e2122c48c84a30bd211fc1f68d3d1b060a640fb8d73026a3634344934509a225ea09ac5e9026a108416095b280ff037c00589b31fce010c101400b801635b4511800b80fe359c03f800b144a002c096807f092a0c8c289821192860a740cec1df1a15061e21092aa80ff01fc06f855c80ff037c005812d12f201fa098c4a92bf901fe04b8cda8017358c06f8e6f01be13ec06f8cd906460674021812d08fe037c1f684a30a561a2c14492d70582213c40691cb1092002c82e807f06ca05fc0c4843d02c6061c098420d9272229c90c419d81be3364096852b0946067469e420387ea09b4089958d1589068e15d81a283ef109424f41bb89aa4b7c45381ba833b184423f83ed033907d63459326809f013c24d842525d6295c92a844683c7083c6b141dd8b7e16e46c841d985120adc58741d7a5563ff412a41d19cda077a018c05d006107067c983111dfd06ee29584830b6e45a20d7c14f131d068e3459618833b1a2caca884e833303f46c1412d825a355a0c1c4d50b964a240ae9294826b12a431e861323b24eb447084fd09863af2096cd870422037c6b44125813a330207bc0c1254e159a070c961197101ae10f8d5c80b301e4906402b998e0244672402781220eb200ec7b9003a009c01580a700b23dbc7db83cf00d60f9c070816b146a3ad40a78f0081c3005c8128f3b05860d9c070406b9ede01ac2f781e280b300ac00e87b900b217740e040e196ba510c593402b814e00ac1568489004e005c02c9347055a4cd46d590ab1a2a33ec0828d4281ab0a444ac402b804e00743dc801700d617bc05380591b0e0ab43dc80d500ea0f345c4802b179e1dd46ce402b961e262401583b10ebe43e479b40d58d960ab42468d691b56367406a813f02a23b5a06ac4972a3e04e467d40a7804e361c0138cc10136016600e8d2d004f00743dc8017004e016406a8489014e03dc1f38bd9024a14fc0b5927512ee3ad42c1812d0f3203847c287f51dcd04b67cc87f51e0d04963dc8bd90912172400b812505020abc0968799094203847918a2b027a060cb0a8bfb115d04b67dd8f411f3223dc75a8f06824b12243dc80170a0a36343cc8b9281ef029c00e827481c31ee45c987b5242a4d3c07040a781aa122402c85c9004e00743dc8017079a029c15693351b1a1e6425080f7004a239495c8073002a05ac0eb8ef910b63cca07bc489002e0ab4282933501ee14fc0b5877f2282160c85d873d07ca28e45798397168503de00b91bf025a06bc09a80f6814f0164013801d014e005c6c6819d004a04941558cbb0502120401c815300d2201c4248d732aa634f2092c0d5003a009c02c80a7033a068c00b8d8d197612243dc80170f320f342e48153037617c42828199171a298454d812513d62dcc1bf8b52837712243dc8799079a17240bf916f0be2005c2828b8d221606ec4e241a3802e363401284a10f32172436981a305020aac0e881d91bda383cb0588630a5d0766240803900d21ffc44095c50b3107460bf8183136e3cca0d1c0171b1a1e641e684890b921ee40ee80170a0a06645c693c31536060c1488dec833b00740d941358912141454389d50aea1afc550961b070e2a3a07bc12d035e03dcaec8a9081ef04b40d78a9a81ab01642e4801d0f7217bc0f180a700b2009c00e87b90bde172400b80d5091a0ab407b901d0f320664472828b1f2503de3dc8017079a172423e80f70f32076207bc775091a0f3400b88e525723e64020828b1e0e0c445bd40d5814e016401380231b0a03541f681570eea268a06ac017203a04d471d40a7804e358a02cc027003a1ee400b8f750f3201647ab81f5014d016600e80271eba016424480171eea1e643dc80d5055a084c14590ab1ea503563dc80171eea1e6402c84a103a237fc24480171eea06741558f53034639dc012806101ee03520cec489033907763dc85f083a317047b541998a0a2c5202cc3ed002e3dd47b6847d0a56066402c8f5683333db429587b900d6005c7ba84a103320ab424692b900e6010409b81391db5066600b8f751eda0fb46ff81798072137a07bc4ab295a4d3c3d7876308e1009e00e802705ce17143dc83e7079617c45c44027803a009c0ee80f702f206642e287b9038317c40f1419983a2005c7ad82031ce505e63dc80171c3637ec3cc81c081ef077407b8489092a171400e87b9002e06640bc82ad11ca4cd495c8073002a05ac0eb800d03ee1e640128cf310b634320fbc5c5055a122403992b900664cd4472847518c634046a48b0f02120c442ba846d1b61075e2558bb3136e147416693c3065a03cc8208303278219cc13741798332077407b8489004e00743dc801703ae05e43cc8025079a083415582190f6a48549a795d91126))))) (q (q (q (ReplayFast.packedGroup 6 0x538c98e85510f2a13bc15d80490d9a21e49e440838122335404d8d2308f634e40418d6d0912479c191408388f6026c691809119aa34e41138d6918361a24152822d1a16063c34f850d01060aec2f488430f2235c2116c68907de11eca818887045a3592113cc1b0bca14341914037800e359c2348037282a444201bccb7006e4444113883c82eb0c1422081752781089e9e782fc806f32dc88883271ada00dc69c9515107900de8888cb708f600dc113883c864f35bc88884ab00ae003c3448d2305f64f4c9e78d711a1635a429882478b8a091a192d0bd08310c8e17b8d0a845b16fc116431f8122338a0eec0171b4211e46bb849307de11a465f809101363374695911f19364c040c78d9f1b3a344c21585310d16077498542a185ee344c0c782bf04160a8217bc2f72a490c76695809519b90c6e24a8daa863332ac1418cc6862707746ce430f8cce3f9a186c52f0a622402185c17b1cf505d624484ab00c214e427a84710d221b4484d81a50b3e0b8c57184e302e90bf622082fc860f12ac02b8061068613d446093c085fb252c51993c1065a0cac92342fb8bd20f7c02b93cf129654843a2921685f30aac3c383df11221fc448182fb0c421e4c3a642f7a0d214ba177c5e90f7a0f7c84a42e9831e020a171c53909ea167c59087890af50b6e0c99554800f001c6a642d9a156074c69b4075827e14b4149807485af055c0a58d04850f003404d82d5096238b400b828704f606941694287802e331423b956c83fb326c16a84b11c5a063c9808087002e124c16982d703aa153416a84b11c5a063c1e88c9b2602547c24983ef08ee07f4143829e83fb0b542588e2d031e4c04a8f935f193645d40298017187a07f47328c2485af005c15c94ce83fb124c6d781fd1b6d0b4e657824f19890b3e01b82a5288d09a61348db4858f15341e8849308ee0a444b281491a0d07f621581fc857f063c91891b709a50adea7182d103d10abe00b8d7d223e4c040c79513049e3432138c47702930524296827085430a44937906901050a7e1278d16850f10ac9bd4283998a003c65842799a3214b413c427b9982026c69642798a9a331468c83d104e31a341488367089a02e2137c24f1a0909a61278d1a839302540e48d1e83bf365c0ef8d1084bf222489588872bf6462468c42559b52077c68a425199f633ac9f28cfe83ff174c16341d58b724522040c3df2c561fa40ea80808267445409940b393e21abc05940f581121d9c07a41e983364b8401081a9095e1514303932f077a1bdc0ff40838d1a476ca6f82bb06ca020c71680212a8904ce24a85b9296501d612881e880630544417864e800f11dc23480070062125c03a82551286342c12f8943026509560038469006201d424b847704aa342c127825f9ada42ac0e98d3884ab335463781631a7249c46b681c98ef2073a03ac49708ee348c12f80251ac21a344db817f00ea342c09f9185114209546b692b90082072212ac0251ac226dc0bf8477092e1a346858d23027e461445085d30321072667889331ac901d612f80251ac22ecc15d89b70956015c3468d230ba6306c24b86c500be11dc2a694ed29e635a429582551ada0ab42468075215601cc6788d39026e049c0f68471062207241458693108e472c9a5908312a225242b285ef289e0d3c3b687e884ab1a3414989be83a714b4346852f05162124226884e82ef0ab424692b900e601040bb4031800e074c6b78cd5002e12646b680310267093c6854031800e074c6b7825f002e35b402f847718de058c3bc826918aa35ac12c8d6904aa33c402090b10152115422c845b280204cc1de86d7108218f42fd803084ab1de40ae8255046b08d4454426998de34e441c80d119e20d9485884592531097e66a825b812a348a12cc163095a064c2a2865926ce00641de806f0b66116c36b863d01dd09461b388aa849f0a4c0ef424d852612640ef41d39ade005c88f94151ada35841f78493049a35a40d281d2849b005c6b694151ac20fbc24982491a461a2c23b957a8493250c0e9c1d31a15001e0038cb6833b18f44d286d8800f001c2348d39221e00dc0ce8d6f02be11dc937880710920a843b7809b1766348c6b094e307de137c6b4419da21e20f460d8017282a48d49808d6d1ac235ac088951307de154a003c469196e026c0488d2319aa0a441268cf1008a06746b780071ada0aaca8a8d6b0492044421d8d6104e6419a003c497052211dc9fa81df0bc2001c68588c51bae4b720cec017282a447c9808d6d031e544c0ce424d852211dc01a9195044e1ffc6b0887107de124c1268d6f27ea4abc6b68d692a2a4c746b5804928e9093600b911f260235b40c7951f25b90926155894b07b24c22123c79911ad06fe051803d0a5a04fc2fa919123ba06fc863407d8ef211f430892df00fa21b42289566848b1ee4005407d88fa01f496f4231853608c2121c7790b9608ba004c531031200220bcc49502f10906190944f06320d3c37387be847b1114a8c4237885e135426742358b621782119d0692329030e3cc80c284630a2471c40bd817a40d2117c4790d4e110c2289419097908b624982448457126424a8dc884530b7c50140bd8a3e02f2112c68d05862a149e54223807a073210fc5b90a56108c227421d87da11f4568421981464f2a109c47d15010826214840507de) (q (ReplayFast.packedGroup 6 0xb400b8475264a064c088802b012232fc656921902ba136c9f988691992222c1ef85e703ce03e41fd83111966399c03f8725197902460488cdd002e065a016c1f30156005c1e8802d1b463674689951d058f14c4138c36705221a340e5402d802e00b40cbc091032e00aa016c0ab2a3e0f4401c801708ea09c468d8dab03b60d9c14884950b72523c034953f039617fc3ff876d04ee00b498742718072547c30d820380720fb426f8d92815702ac0f9ccbf195e052c23a88f2815711d401c83d10156344c489881729c502ae01c80170156346c296861b1b3102ae04880ab032f125c0f98cda8157125c23a93cf29c606a415d82d101560b1c0cb82030ba223543ba8889192e228c5f98d108407052468e419785560f7c2f3930d212a3992055c49704e2343203fc263198501b60038203032e080c69080ab00da01fc684816b0a7e122c0038475002e49d44bb8d5d1a6e0a0475a868d03da33bc2c1814f06224b3c1818019002a148c995812f0a1e53b4a428365077a067c6ab83ff095609fc50e8a171a9e212c2c88466840702ac036807f1a12078e2458eb5259e00643e3407f80da02ac003807f1a423ad467787291aa5065e06f89d280ff078c00380ab00da478c75a8cef091605c448c8d371fce00cc03f80df19a6356c0a180a3050211a4a1590811aba219404190652246355a03fc3110286028c03680ab002e3574a03852f1aae21148e38815061101b6003806d1aae01fc6ad82031aa901b60f1800700fe037c4e98d550156065c684854502c64c940c98cef025e486400c886d10d601b42d89083050235540038cef09b601fc06f89d31ab611d42a48779259a15a46368d5c832f3554296800700fe037c66984991ab611d41f695a480ff3554055800708ea0fb400b90ab1aba34dc0cb8d570a5601fc0588cd280ff01dc0f182d919de065c6ab8007015642ac69b803f1aaa01fc62f8d2085b3005c6ae8497015612346aa800708ea4b6c16c4197802e357405590ab1a6e12340cb89d321621524677831103c60c8a16cc2d91a110c8e6aa800709b602ac23a93f312820fec6af8d0901f2179c99441978156092c0cb8d088497123402f84af0a860694303896d1c59065e00b8d5d092e3554055800708ea0b62055c275000e083c0f18017049626cc1868d571aba001c23a83231abe0d2c44380ab1a9e354c003847512fa101467792e3032d0c8e00b824b13660c3424487870bd20c8c6a78d571aa610e42df84f119322e6a191c017049626cc1868d57091217a43c394b71a1214c465a89b702fe12242f48787296e3424609800708d2354c8908cef02de30b43de86fd0b250c3698e82c929c601548cd424b9aaa005c6ae8497000e32d40f98d528483005c3c385e9185a118455e8a952126090416e824b062e0cfc3de8305087505ce0b986312669039e020805f02ce4b6c036845901cd01fe24690b1061a250c747807f1cb50c361868ed10b9a3c9a186c017061a42ac23a81b51dde074c770430d892e12547e4430389164e6a17ec673060505ee95c801909160ab40398bb317aa0adca988307090e1aec2bb817a83630bf422081b101e64f0215bc6d10609041e00b9515014e032c7298e571c221a34083830d1bed032e24487870bd20f7c17780cb15921e143f6816f0e8a483c230802d0af619dc27483010dee0b443db42a5aa620c1c2448061095e14e42388543055616f49338891090e48f427a817b0ae211aa137d41505f90336066834a835b0d9c149913c81df06a42578539260240bc0cd93cf0592179493b94e301ba13fca3b876105a21bdc90687b107b24f6498b83610af2032a06ec539205e066c9e785e524ee05bca7181a9263a03bc0f28e2f002a06b406e4083891605c489891c70bca14e402f84ad22ba1c2c04185e284b70d2c3b9944a845b14c49c04227a0c62d9a103c495049d081624b826e81db2ecc16684ab00ae54c402f804101da0814a7940758d1601d2102c0570082059c05480d7177e073e97e81f881db015c25589b70a3a03cc48880ec80b34c7400a94e305a2066c25790b102da11644f3927700b1017631e805c837b11045d7405d80ba2efa0cec4b105aa015c0ce909a82234f4c15b4007800e3532060c39b0409020e245805f162e1a542548171238e179489889950e1613d4531403789ea2652003c0071ace00dc245808311ca3ad469c8cf1018235bca0a917517ce358402486011a15030624588e51a7203046b48eb519e2501c6858207290a00942558d6081830a2c75a8cf1062207b4a118bd5095e348c3439485029e342c1b380a3037a09fa041ccd5006e001c6b38083002e35b412d848b1fce42c48f188e5006633c410382811a72342c0f6831106ce028c0a19371108a211c40a88270182448c26891c71ad1020e66a80071ace00dc6b7825b09164cb40b890b11ada478c4728cf1040e0a0469c8d0b0286028c8e181cf108e1db44139131224635a201bc0071ace11a465b847b006e35841f78493013602446918cd50106044411380172602376c6b68d691a161a2c298930b0b7e3592113cd61010635ac0488cd50136348c23d8d6f0d1a089c6b4842d1ac9020e0488cd50136348c24983ef08f6306c91a8d6f010654546b68689052a089c6b4822d19e2278c9bf8d0a845b11ec45d90131a15089e24982c9205e) (ReplayFast.packedGroup 6 0x1c23a8469003e3464662803903b60aeca7181fc803f007c02c8027002e011415580170bca14e423a809100520a446568cc7197a25f4664878727aa0be2014c0170052020465540918842046c197402984c619440644027802e011400f802919660a4401340298516005c022801f00b20eb423a8091085e504c01495e6812302041768262810332bc6568cc7197a0b2cb168865244901162448061279e40bc16494e3095e06a41e085431c5e308200fc489002e179429c80dd02de46d4616927f226213843c09097003e0aac022808108c6129c8fa80c704e6058438040818556122429c915d09c647d423881eb08822534490838512ad007e23a801f1966341c668803910a5007e268801708ea00fc00f802b234a4dcc434859b111654a465e802985ee344200fc4e1091214e4253915d09c61c0401484710c2a17dc00f95f28053129c8ae84710e0200a44c0863b0c1a248c03f4059aa5632bc0a18cac805b02ac016806d000e11a402c809118de095c637847501021de40a68207092a16e429581f50546184410641f587da33b426d81f4841b1de41f6868b25ba52d2103ccfb1a8606f63088838829b250c0b18c6f08ea010483690b101520a0422a845908b64e64292929128020d941de80890dea18a4087814d037a10c40ef805d2b1a03446a241df821235220dec041180e0174ac681bc829b4b3495988c4821f350c084c61101a102064a18c6f08ea0fb46d48d4719c616e429580b11b6a020467f815d1fba113a040cc6f1a8e00fc6d4894302c611d402090b10152115422c845b273244a4292929128020ef404486e70dea01746d78109010236da02ec8410dae07e402e409188ea0fb40488d9d1a26368424a853106ce0a4c34593eb110a04dc42591f104fe07b46a0409188ea0fb4a8f80910ef2043c0ef814d19d2345426d84950b7207d20a6c22b086205343bc82a1041a326c10382930499077e048810f086205343bc951f08ea0fb483691270502077c68a8d07092a1a2c96e8611296905360a68495053d077e3bc814b054208342178c9b049a12540ef424d99be126412a420d863609a2087c10f041a2504127849519f5043e893810f042f0fdc683410f821e449c603816d029609346059415193610ecac68113147d0836674820d1a29016603680ab005a001c2c38059022a31bc0b19325032624bc32c801900de0ef411d85e709ce1e3c10b82579b22368412b8d40842f085ca198cf71762095e21783f6842f11d467f8db71b2e1dd40c1405980da02ac016800708d2016410b842f1b21085e0168469000e01b405580591b42344c12b8da3095a0d9c14983f71a820aa410b8ae484af00b4234800700da02ac02c8da11a2630bc615847507da125c12f8cf9007a050c14993eb07ee1f2cad485330a6a35046cf860f0c060aa413387fd261a20ec3c78da504ae1dcc554425fa0da449c140942b1a81016602c809104be10bc688842f0526052c0ef84b508850a86344847507da14b4aed88c511425644350425f8ef2097c10f8499049e33a414983f70d1600f426d8d070cc2492c15485010bfe115a12fc77920da449c1408c0b09324af411bc24f1a0d043e3bc810e8457052c0ae8ce8843f18e4666410f892e11d4087906d0502097c0e181de821f11d4087853d030633a2048cfdd1a32052c23a82bd1b2d016698093cf29c60164048951b08720b44273810f04d208dc4a284d50bce2d843c7821f17320aa41c38af4815700b40368007054202ac11582af04f23304662897919790abe003806d04564f4c1578cc519820b8410682bf19590abe036818f223e001c1f68039032a36a426f8db4845711d49928111045633146568779030632f2115c19503fb3f7464440ab800e01b401682a1015607f41158279832a0c7a115c22b05a507f6003806d005a0a8405581fd1982125416941fd800e01b40168469054202ac0ca82791b6a50540fe82ae84f3001c03681951b52125423a8278854332fc0ca8da0815702ac23a9301279e0244a8d82d304d204ec13c40ab81563f740ca95e6815732246578cab197a126429e402d80da001c01680ab24e2058c85589a1002e0a846d18d9d05b3344c67c94071a810a8695c803324e2058c85581371342005ca8f861b047e043a055c02d00da4ae400a931d006649c40b181372156268400b81b9000e0fb40558da31a26337467c8d4101460c44165801303da0a2cb16804d0096204c419886501760804944817d020502ae93881632156005c055823f885e11d4a098d111a7e125c0e940aba572005498e803324e2058c09b89a1055a02aa10fc475092e087c46a93f3110e4624674421f9a3a074c6a541c79a1a250467940ab802e02ac087861b0a5a33a468e93f31a35043e688894119ed02ae1ef85e7261a0bfc3c9823f05ca0ce40878ca6805b001c234806d005a02acaf3802d085e36440e3802c8417029c2cd4203902e2eca0e3c42f002e080ca0940ab800e11a4036802d2bce11a4003806d005a1c9c048d3cf234900b6055802d012232fc6608017198e06de1f6868d038d00b6055802d27a60afc07481b7197e33046568cb902ba087a0dbc18f28ee4f4c00b8475036e368c6bb82a105223504a8a82ab1b3e10ec3269066836f0afc1058017036e07ce6d582b5151106de101819789aa03e614881b68157))) (q (ReplayFast.packedGroup 6 0x11d4a40870d02ce4a6442880a523e20d940e48cd10ef20422040c017282a447c0068d7d034a1a2ca8993191af101fe0f08cde80b314ac95988a10429013624a936e8097015ca76836b01d9011695988a1186d00b60048045003e0024036800707da06cc016941505aa12c41438e2d034a544a016c1b3103a00940168cb11972055c02b94ed04f64acc45091d5197900b61f680390136003402b84df0c09007e004806d000e11a400f802d009630c46898367063a05dc6d08293009a368ca0a911f1aee246c21183f71a820aa42ef843b15c101366d0868b05260d9c6958c3108ea0fb424b8bdb00a235dc6ce89b71766015c0bf82bb11f6217cb1688d3118a0eacb0b92cd2c76169c2cf8d9f0eda58246d2404b805a002400f806d000e11d41f6846902ee012c0158851009a174c03a404b809650540068c5300b22ffc68c8d0d0ef21a2c149842325fe299c6834059a23e05fc8ba8049282a11d41f6852d00ea0d9c6be8a3d023a124c412882710ea114c20486870c5a408a025c47507da012c2e980591a321de4149822f085e344202cc5d300ee14b403a83671b6a2f0c24b868d1afa114c4db8827038901366678d051a621264941404b9a620814699402d801201b4003804b0366011400f83ed005a09eca0a8495050d00b640e80250059012e00481b3001201b4003804b002e016465f8da1009a077202cc00700da00240258059002e026ca0a82d3092632e202cc017196234c4006804d827606740f5404b803e2074012802d008b34ac04d8cbe805b125c23a83ed005a026c6578cb90a5a0d9c34689b708a605fc77d402d996234cc2798d048057341404a8ccc803f0b5c695813d1a2500260368007005a007c00481e326fe011401582792bcd00ae022802b26fe11d46448cc505261a2c025825b1991012e022937f191233141fb8cb30d160a4c655802b02ca0f7c2f4804b01d232b4330807f04ce32f41ef8495251221b4432919703ca212440582bb02fe37cc968404b8a7e4a6c948962a808b12248f3853f02ca30b4105402b998206546d44027966e32f2004c02d00da00247f3803323c60a0475a817123e2007c0038027085e3de40158d11092a11d41f6853106ce4fac96e8143106633b430881ed01820342015c00700da4cb49df402788d2001c036802d003e00240138fe70066478c1408eb502e247c499681b9005200ac10b8d1880571254003847507da14c401583f718ca33b2015c00708ea0fb46a38cff19c60d9c0f68c570286028c1889181009a012c83e8829104a183441b881510d2080405d9225020500a66d483f71a85009e7f3801523c60a0475a817123e24cb48ba8029084610bc7bc94131a223f9c00a91751d6a05c48f8932d004e14c47f3801522ea478c140817123e211d41f6868927462314b1d889b008a352cac682fb1a7500a60148d191a0e50ac68d4029804e301ca1584970d12350c67683670a62050c0e540279b52351c67f94071b69002600f802d00da001c2348027195e33041b384950a6200a465581890012331c00b8cc505261a2c45c882b10964fa409040098a62125434682cb1172204441580088053330424a8caf08ea0fb4014842108620b84661941514662ecc0838cc70c5a0aecad58cc4805332bc6608531092a0d9c23a83ed00523314149868b25ae08b445c88730576212c5d99371197a56e465c4029998214c424a847507da005c663868d00524c2a013c195004e016418f802700b210c40558195002e00ac040801ba4ce1e1c00d402b815600e423a8291015e01a4403884900561e74666402b92fe00aa02cc431032a00e423a80591a32080c51e40598156065400b8059015e5454040cdb1018e345a013c0ab0102322401382ab05220bac2ff8891003502060558195007211d404080af018a34646d484950a62076c1b3829104e2072c0348db504ee312c3ff40c58156032c06280c91a2a33a459b8d1081970aac00b803908ea36ac148806905d620042ff888911220d2c6dc40c98156031424b82c71b2619ec67d40c7892e0b1c6d340c5aa2a0aac0b7826f08761dda057c0ab1a8e350c6838017092a14c41388d48810302ac0ca825d00b234646d7897f193636d202cc01700b20202055c147097d02066d8897f1a2d016600b80cb014e36e44bf8d1c808b0a8c63940298b7e32f2013c26304ba0aca00fc02d0a72179400f816503260b6c6079401015e0ef411d85af0b5a118c2ce401f805a01b4003847508d2007c34d802723c6122c7f38171238e020c75a88e5050244c400a803309a21c643b680290842108c0228d3b037a33ca022c4a7064900a660392c321524b32013c00700da007c0ca869b005a11a465795e706ce0a4c1fb8cb3004e03bc0148267087232bc1b38226804f06541498caf06ce579c2f28475279e32ac24c8029197a009c09b816f010232b4912863f10d2332444580c480531a2c03f86610de6421a013c4a7195e0d9c2f28539004e00a466388e7128a18fc66485d716dd00a69e78cab094e1a2c1498caf06ce0b2c4e6827d1992422c1ef938d118a25145ae83952599009e65783670a72009c66388e729e1009e1498caf06ce2734664938d29e1007e016806d003e4cb48f1848b1fce05c48e38c691d6a239414080332262134467f8d470eda050c051831106ce04d200fc02d00da) (q (ReplayFast.packedGroup 6 0x14402f8d9d013e157469589a12156250c16c405f80a2002424b804708ea0fb404b90ab00be337c5238cd080bf42ac04f82e7002e12ac02b89b702fe4e5c8a68421083e13bc02f8d2d1342250c094405f82664aaa028c00905ce017c291805700be0024036809f29da34a4217805080db017c004806d013e34aa036c0472902017c0048497002e027c8558d291a0a08fc29e405f808e4f3c0048497091a025c2ae90b100b3336c1118cca805300a467c40519a5633ac68281ff2581011e00482e704ea0024173801700d600241738017008e26cc186809d198226dc0c78caf17660aec24b847507da012e142868d0459011e004809d2bce0024173809d13664f3c66081b7197d00de244805f094e14e423886910a8605c42f28c2d08d6457401b4045928605c4120402b9b7625b4269401fa7fa0cba00ecd7519ee2b1c688401383aa0c4a004c06d000e11a4004801d003e003404a80130a7e00ac245816b1d6a4b3c472807300320ab4097932b06060eec04480f50dce18a42d08321008a2f9c66b8c050095011606084b3019201440a7877a8057004c006809b036632e41708be9004a207400b82d50962021c6628e2d0ff60fdc34582931966099401580e90cc22294661402b89624a6c6e883bd0ece1b72009c00d012a11d41f6804509163ad447280130056335c6688ccb180a041402580170149004e1f68475008a122c4728eb5008e1b1400b9175223e0054024817f00de01c409b82810026341c69d8c09181a33b46a380a306ce1a2c42f8493084600f444b81190cc2072c43981f103de209429a840910d218cc961818b117d004e23a83ed007e004c308805907ee108c68680a30b2d016644a8cf2802734640098cfe808f0fb423a80450916239402380519a92009469d404787da11d40228eb50192003404a80471a3635fc3948bd6808f00940828d0c808b003404d81b3195e32e4170813d0926009440e801705aa45d42588cc5009238b40bf83670d16217c0288873111209ec204862d20b61be42ee84bc803f01b4004801d000e007c29f8045091605ac32d40458a7e018c0d980770956015ca0a8bb3136e2a54166804501360c642448b2508e203d402c80471cce0ada023c691195a14fc659804703f20a2c18880e50246160c05982f513d901160d9847519620a4401c8045237633ac03480c7100501162558b25091234a4698842f0275007e234800700da002400e801f0916239475a80af012a02d4a0a8045005502d600f848b11ca3ad405a8d0719da1ca469f40b5812a007c75a80b5005602940828cca816b007c24588e51d6a2ecc15d80b501760a8c0628421085e12dc519862d281a3662062d42b180d02ee68c8cff020a36d205acbb3059a12ac02b8a95136e0ab40bd851d01e64f048208b3311224f0c17e81b0815f001c1f68d051a3e33ac1b381ed0516004c0a180a3062202bc41287f8815f00fc40a883510d202ec100928902fa038c11c8102803f06cca0a881d092e2ecc15d953108ea0fb4057809b195e0a0c09e83670d1a007c0288cb304f60a940ba401f8366505440e809b0d1a0a0c24b8bb305760a2c082822d195a007c13d40af9962203c6824081869a524c02e407f8956521202ec61114dd01660a9814f1959013629f8169160d012e6058ce2808b332c3948cda805b34eca038cf2803f015ca9884af0a720184244817508e20c1c34884e3251a121c59089b70d5e0b8c9e0841f0ce21904391831525410076004806d000e11a400f802d003a30c418e80451b463144a0a8d7708460fdc5338d40808b00946bb8057009653b467c8d9d166e3642014d2891b210076016801f001201b40038469003a00a4026804501cd013600b885108ea032c04a8ccb0ef2060c66d40458a8a12b400b885100824ccc0b392db2532069c0d091f108b60ef404486f500ba011404a8cd10fa23382022cd1f0fa234ba014c01d002e11d41f6941522ea447c0408087001a314c0108015034a124c2118157008a1de405a802923e2059c0eb8cfa80530fb4ab68028808b069461e8a011b521fec0b380d723e213446a3803f259500761f680af05e20074052817901ce0ac4022885100b202544ef8cde808b0bc4156848d008a025403f8cca808b34b40f08cea803b0bc400e869b0ef201141588059009a031426d82350c9d013623a83ed056a36ac345804c818b094408f8cfa808b00743bc847507da059c02592db23e2003422c815725320d9408789df03bd007617880c50562016400e8db519fe01146d4401d85e20ac402c82ad091a4ae4019801d2a36032406e8d7f084607ca06ec2f1004a07846bc40c99a020094679401da5720054156848d00e642ac031847507da54c42558bb3136e53cc54a82bb033e049c23886870d22032400e8d491b56318c0f68495239900765d982cd2a62125c07d801d0c92369c519842118bd0076a44801d02720f6c2958dac819333ec676858926b501666998d2d00b233aa062c0770082012c95c80c0815f11d405782b1018a029406488510196174c04a8ccb0ef2178426d82a6819711d46758779030634a2064c2ad2156032404a8ccb19a2136c1458ccb19b6042c27380fd133103266678d1f19d60d3442280c790d24a2469440c58a8a12bc0d2860703520ef471689b70b660b448e2808881832f0c6be40af8a8a) (ReplayFast.packedGroup 6 0x2ee0008d82816b00047c540b380023e52057c0011f0902960008d3c814300047c9406f80023b8a036c0011c1d01260008f988013000466c40078002001c050855d201638cc80c8f6d1f6a2684893906d1fa2406c7c9828108660022005c4a70a7211c2003c001000e0b9c2ae809709f6000417386c51fce1104021826d07ea026c19782df13fa2ab2003c0950002025c245800b1eae3b6c73b8f7111ca3d4c0038f73009201b2003c001091623947a9860b000d002e0008fe70086002c996806f1dce3a2c7dc80491f09002e7f38043014a00047ea90291246002a052c4130002478c1408fe70066362c3e5809a8143000475a8cba813f00046b9409d8002362204dc0011ac5025e0008cba812b00046c2407380023542038c0011a4d01be0008fa300db00049968f5c80d700047e8405f80023f6a02cc0011f9501460008e1c80970a3496240498c1a001a023d0bf193d011601a81da801b122c29f800c805b0a8c26d815d00f9009e26d81be803b135c4da4013862214b405180f6801b05ac2c0400b87ee3512004c03f0f95001e1a6949314dd00060008009000e11e4173800b1ac20fbc249809d0a26289465b89431a1600346b784b10026359c7f3942323c600540218d690502424c69c85310345004e0008009000e002c6b083ef09260b9c2898a25013a092465b400d8002001c173800b1ac2144c04e8cb7144a250c685849307de002423c800d1ace3f9ca1180431ad2098469c400d8012000400382e700163584289809d196e28944a18d0b09260fbc23c8a9c8017000400382e70a260004003834500ae002c254800d0002001c00480131ad2125451294eb136e2ecc8f18fe71a1605fc15d8281008614c43458d3923b6211c6b28027116616fca12400b8002001c1738513000200746b480091ade1a24006800705ce1a6c02b84ab144a53ac6858531048e002a00ec001000e0b9c0098512801b000400382e70a2600046b3800d000e004c1a280011ad212540048211000d00360008a25000d002600480011ad9002600e8001000e027c0068009091a42c485582e70a2634e467889430e2900a61428224803b0074000800705ce144a00ec0011ada0024050801d2156000400b8d6f000e0b0c0098d69092e015c1738d390a9e06343168799146635c42108a251d6a011200ec009215600046b380131ad2001c00b8d6f092e34e494b854f109218b444781871465004e0008007279e2892004c001068a001a000c0510002002417380df00523374009801d03b2337a014c00100120b9c06f801d19be00a4671401d8026000400482e701be00b466e8bed003a33940418522805b000400482e701be462c2918cdb0002002417380df19c61de414e84750306090c665814b264a3332013d15b0262110200ec009012e009c000800905ce037c0098cdf003a07642ae401d8002002417380df004e337c00e802992f2336a013c00100120b9c06f85230012025c004801d0d12004c01391c709a225ec0b8848b00020b9c06f891919a1009e00480970002002417380df092e33740138ccd264a0162013c00100120b9c06f8cdd003a125c23a83ed15390076004800105ce037c503401380020024173820e8003005c0238001002642ac6a4801d1b463ad40048d01013e025c0068ce5128623dc68d401d808e007400b80470002004c2468d7f084611d400490b1012e340467281b51286346a009c06b05ce0022000c0470026122401480011d6a4b3c0048019013e1f1c0064001802600a4023801700020024173809d136622ec1868cad004e3302014c013008e01248558eb50012027c04b800d005a012c0148cd111ee332a014c0492156004c0048047013e003404b802d00963ad4a1180290251012e5fe8bf90256341a014c047002601240048097013e003401684231d6a42ac00b951b0a6200a469f88f719ed00b6686802d19ad01260098017008e546c000800905ce02744d980e1061a0b846578cc10a6232f4014c47507da16fc202930a8027011c00e8013022a012c85580470012250c04b8cd717d62fbc0958cd08027011c009801d801a027c0044013809642ac24680092162025c02f8423003a004c10f401da156344c6a088f719f1004e02590ab091a42c402f8423002e011ca8d84750092004c25e888910ce00a400b80472a3611d425e888910ce007490c81cd007e33b2024c04b21561234858805f084600241738017008e546c23a84af03364c74a7181a90436012416e832907660f0485981e70b6a12f4444888710e2101c27785b30a52492202fc0471aee343469d8cf3038e08ac296803f0622136c05184bb15860852025c017008e546c000800900960b9c04e80e1197e32f400481cd01d2082499281248003003413a81b300020da2025c009013a32fc657852d197a011c004809d05c20b9c07080172a3611d40c281c2805b508c4d090ab005a35e2023c0170096011c6728051812e0022023c04b008e005c004809f215626dc6998d49031e0882025c00905ce012c291804b0012014402384ab013e42ac75a94851a3e33ac47b8d0480970024028804702e249d404b8eb51fce006432b857d0012005c34d80a100a2011c01b817124ea3ad47f380190cae04a400a82e7092e11d41f68bb3272e0aec21080cd05ce05c493a804b008a3472028c0470012)))) (q (q (ReplayFast.packedGroup 6 0x12e2718470800f001c046806c806f176c2e781288063135c08e402985520a4c4cc4007806e026c25280970096135423e806d0b9e001c018848d0e1a033401489870d0e47d41974031800e01b42e7847d09aa12940a6868900520dac066400780da13542a682a9000e139c084810b03162664855815109aa264c2e789b9029a1de401889bd071623244d3404b812e00dc0868094806f026c25280970096019426a847d014a00dc0a6870d011d012e04b804b05ce026c2088007094a01942a684d509ce01b42e780a503060424085818b02a226e42f685f3005a053403382ad091a469409c8e7b0a5a4f44066409190d6420c327406d800e01c2033c15101fa11f426a8bde806f00dc96f404b8136001c052809700e202742098441031a183403284d508fa261c1fc80cd10da1c340b385b1029a044c51f95d30aae012a032c077033a0252014c13f030249acaa6401b826a01d406540078036001c014809b025a0492019c109019e033200dc01b00da025c8558007005204942958073094a029410e809a8037001c03684a5013611f40588096800f001c03b81b9006601944d94007812a0244173846900da06e403b803300ca001c155802902de006c4c880bd08261104033809c812302540bb82e708d2026c0dc807700660194003806d0052006c22080770122098c155848102124894432906524b203340b2899101a6019e060873715fe019c521417780520492036c1770136053403b81b900ca00cc01481250b6e11f426a83ed00d9064e30892df0546464a040c195012d01b634487790cc900a604d807703720204032803300da11f42528193264a00a40664193813601dc0dc808100ca00cc03682c505ce13542a686c509ce04240ae8193019a058c114419388fa1294014406d80ee06e404080650066026c23e806d094a01cc058d0ab24e202940b1808f83a60332036c09b00da053403b81b90102019401983ed094a305405888c5119614a4296888321060334824819326621e54084808f138e129c4ad406d829a026c039807703720204032803309aa01b40849325224e0334052814b00f901b603b81b901020194019802d007a01b40528c6f0199023e3bc848309ae057400e85670b6a14a429685af03260332040c097011e06e403b8097000e11a404d8177010226cc30e865104c6099c15589c30842256c3a88a6d0cfe484499e8c43083249041aa86412c650206040809682ef01dc04b8195136504ce073894102650526aef81e8809711fc025414782ba2e7a00ec48300390406242814880fb0a8c03e40db802e0912027c47d009d03560a380d481b317a462240bd89720362056c32b015902c624195ea814f0fb443e40818136104c04093250072120406682cb03b5020633d810880db1a2426a847d07da129429680db028a028c03687f71036228405e406d8906117a025c3ed094a1a240534007800e36040bb400780da001c08081a1004712147b24007810201b402580070045029ea2092de80471294028802307da02c40e9852b02ea4c94093406d8f2e01b2025c097000e012c037810f090a0684053404b812e1e5c0258101800e0252053c10124dd012e146823324a1001e03889b30096068c2a6800705ce11a40b780a5032a0bbc04d80c1014e4c944bf80cc8097153400380a50136027420984810095036646f947f01b1068e084854d000e1e5c04d8481126e0686a048806832b05340ca809a80971834165804a833f05ac0d081ae833b00cc040819d1d6a06e4085816b014a06840cf81088343122c190871b0e4255ca0ceceb5033a029207fc09b01fe03320c5c18b0211067e07e81ae833b042408280cc81ff50e485f80fe831b11040dc810b013a042404d80fd09b20cbc30689ab0e3a26c205bcfdd024604cc8f780e6810300cc0dc81b2806f21b442480b680670254003c071000e00cc04b80810012256c252817124ea4cb43628183030e01cc05287bd006e0b14060818d024902067ee800902e2122c04d808112320292040c08100e60b1423f83ed094a1a240b8848b053225ec95a84d1118a471c9a28883024a17a482b80c08103122c47290b1014a02040844033800e025c75a8009094a05c40c18187033a0494019932d24ea1ef403980a501820b140c6c799031900ce0a6817109163f9c8f18919013600cc14095cb01490676084818702e21b1429c819d029a00dc93a8583014a0c4421c8b4a833b122c0b891310eda1a240b8848b23c6246404d828125fe0292000c001046106660008704831f00040e0418b80020662080c0010201062600091c0830f00046114185800240b20c1c001184d05f60008e3a82f7000471c4179800231820bbc0011bfd05d60008dec82c30004781414d8002362a09ac0011fd904ce0008f04826300047d1412f80023eea095c001203104a6000901e824f000471a41258002361a091c0011fad04860008fd2823f00047ea411d80023bc208dc00118ed04660008f00822b0004783410f80023bfa084c00119e9041e0008f088207000476d40fb80023b9a07bc0011fb103d6000902481e700046c640ef80023eda076c0011e5903a60008ed281cf000479f40e580023d02071c0011e3d03860008f3a81bb000479c40cd8002343a065c0011e6503260008f22818f000464940c580023be2060c0011b1d) (q (ReplayFast.packedGroup 6 0x1c405d84d503ee173c0484013800e0534004809b01be11f404091271286029400980cc803b001c00b80008037021c25782d520b650548198e2d235617e418092a104d6192a008c2e704e9001608488f70199000e0b78489095e066c29c82c92262458461690cd0662122403084af0a72012c88640018012025400080bb003a00140088003128626ec0c5810b09ce00c421c895b1355000e05d8001003a004400280030035009608a8a810189006e27380310872256c00d877905262e6457a909705522d841b38032803704cc0914011800a000c00889432902059c4dd843912b617b42e79622802300ac4dd85cf00360094008402b808242c4893816d20da11542398439050200ac01b819b115a00b411b403785ce11a40428e2d13ce008402982d105e6008c340891d018d00ae0c280e7150204d2002c0050372173c01b818b021600acaef85ed007d00de25580ad136e54c402b82e708d2010401580a90ff6059c5df80d723e2073a015c005136e05fc00185cf0162048c0738fdd130900160028071136e05fc02b8943263a0424066809b024a16dc972400580e22ecc15d89b702fe000c4a1906d05020534066814b03a1000e95c804109ce00c4001843912b600140858071031626aa002c2ad15ea4ae400a90ab128654844a28b6105160d9c0714003a572010401884e700320ab424682e708d254c401581b90b9e062c085803f000a000c18585ec805700ac9e98070805726dc0bf92b900820ab40848071019a026c01b8c86803b000400e80ba801f053400780f2803b00ac00e8042807f139c01889b8803b025c00e802b00ae53b4038815501e60494295803e808703cc012809e803b0074079403f89421a34032809a805700ac01f8111012e0a440849085024900fe0158097090a010c01f94e28087010c4568291008a045484280f4808b0a4408080e9210a0382021c485176600fe15d8109008a033201bc2e708d2104c3aa895a80570afc33a801d02fa03dca098196803b026c04b84f3019900060008094800700dc2f989b8800302ec0018000800b104c22089aa8003001406f8131000a037c00080710b9e048c01f811d22a20072008c0750309000604c8005154e173c00080f30b9e00ac0a688cb053a1a244df9083024a0644a4080cc8003055c0bd817d0002305434488cb137e3cd48418127002206441b295ad02e900160028072806306640184005808601c413a90ab021203cc0528005028d010e038827501e6123496d82850d1a010c04d4047a9020492021c157019a062429688ab293900160028818807f048c60a80f68057053460a80f28047018442b400590924a5a001c0bb0006037c035802301e601cc0a68c15118a4fd48458005178d008e06f806b01ee0144098812312863054241877901da2314465852d0296420c2e1856500b216dc9e78120800702ec01190ab012e03ac079848502be00ac0398109053600d40349085100e04944248003093a03341b28606805701cc015809f1c4a026a015c073000603340158bb280070b0c24293cb0006076a011c0f30046025401f809700e604244a18219019900fe4d080968047029407582910046121440382f710924a5c17480c8807b005c0914029835a093a009c77906ce0342003c007017500461e487790745001e00380f3002e05340148013013611fc0c3801100ee020c04a84d5053a1de401e9325019a14b40a5856711420b04b16403d830e020c04a87790136135423f84e70212057401e80cd0a5a159c45090650312460a01ec16311ea1e3ca194013805201dc03984690022010c0418013216211cc04a80a5005b026c3bc84d50d16064a009c469010600b412c803d09061de411580a5007e0474076803b09ae004a01fc19900f900f6035810f031e028406e8199007e011ca1c402d809e1de4241803d0d1600b40cc8192805b047408f802d107100f605a806f1a8a563401e868b05264c0a021c029008647c46378fe7026e033404a829300f6093a016d58d005900ce10b80ec805b182c05a401180ee00a4008802d0136049404a83ed08fe128c29585b70066029c893808e809f04ac0358433011900b6008802d0136049404a804f013d0236046806a805b00a403b81630022026c0928095005a0fb423f84a30a56028c0538c6f22b2029415d868b03da0a3c8e540a3824a14ac04d847f07da028c053c07301b6218406040a38efe023e0dd80a4805b026c09280950826027423f84a309aa14ac0164011824a01dc014809b08fe078c066848b216204241b385310526128c051814322464fac41480112675013e3bc804e80ef01dc4d98097032a00a6014807080c7018c29f8470805300a404740938a7e018c23884e3028100a600b809300e600a40538eb50916042c05e80b711ca029407f8108817b122c0b5877f014a122c0b5877f0316067c08440a780ee06ca014c02900e502361fb80a080530234014809a805b182434580a6805302541f6847d09aa025c014814d024a128c0ab868b263500a626a85cf005205340ab807d0ef2193c05288a911420aa4424906501e20a4c06680a90a8a059c9cc89fe8053135408584e7029a062c084802d0052029203ac07501c902c603a80cc811f001c079406d83da01ba033c15313f1001e003806c80cb11f41f692b72011001e049800700e5) (ReplayFast.packedGroup 5 0xa2c00b8115001a03a42978847104e006407d8179000e05c4a1180d90232009c083400f8516005c08a800d01d214bc4238827003203ec00384ab279e003c4db81190dfa009c000810702e230b200cc00d01d20d9c003811d002e49c49968137021e11f401295052339003600e816b0a7e00349cc8019259d003600d8eb502d655d426394e70019006e1258006801b3ad40038943001a05ac93a853f0b064a0404d848d0be201fc21c91a5062e1d2c04483b90776022c231921e80230f04716400f80ae453420f40098136004c0038009014a0044039810d012e00a40a6801b001d00a600880730372026c00480a5000e004c00b8489008623942558057012e0a440a98039090201a440387ff1092419401480cd009a004c00384ab0912018c00b80ad1cce0ebc1824011800e06e404d82e701be002405290ab002100260048012801701845e940098012002c015c007003f037c04d401b8276108400f91a4801700240a682a303da1a2c00580cd031204f413f88451092205440382cf012e3ad40c594ef0211002e004814d0546001c0fd800b02d23ad46e8809b012e0ae4314861100cd002e29f8009029a0a8c05d800703f606e40c5810b0212067c0a783110076025c00782b9289212c44cb8807289e0c841cf88490036016c37588b110a9002605d8183000e061c0dc8017091203cc004800b008612ac049818b02120a2c188814f17660aec8be8845102a02fc26c809a801700240dc800b1d6a09d2005c1fb0372062c0858109033e09d2004c01701e6122400380610306061c0dc80cd027a00240398297079255a45e28125062212bc29c810908e205cc13a4009800e005c0dc8043019a04f4079848900c2060c0c381890a5e211c41394f9024a002c004809702e604140844009802e03cc4bf809a800f001c004402983b64a4c06a40278942030a00dc01b13362c2c28d8b008037006c4cc85151609006e2848507133d000600380008027001c00e814d0012026c06f8183030e0254009810909b600ac016919110da2194435884920ca420c014807102a2009c61b92c9019a049406095df0036010a014c0070012250c0668145005100b600380090136007406f814d0bfe1824308802d013900ae003809b09b6053400480df012e02040ad829500e230ec974800f0bfe1824052858f0139004e003801d029a002404d80df012a00ac0098097010204ec0388421113a003a009c007003a0534004809b01be025400985ff0c2200b6052858f0001004e003814d0012026c14987790d1611f400986a900e22314465815720ca422c841802927ca011c066402b829a026c04e86090026))) (q (ReplayFast.packedGroup 4 0xc23482e70662002a001c003095e00640008539271a002e00c819b095e01e400d40038bce066c2578019000245e43d0917f0a720074001962700c24f3c1ef850d262e06a49ec84ff21de26a436386fb11c61a6415c84710af2094a001c003001611a408d82e701bd002e005801d279e43bc0cd85e72c4e12bc9ec4003803a002c00a84c30032139400190bc802b002c00e93cf21de066c2f39627095e1bb49ec400b803a066c2f39627003212bc98e8021002a015c02a8053000213fc29c88e30dd61bdc37d86ff271a453c011809b01be399498b933f0d320d4c00592870af2045c311401d8bce066c2d580190001006e16e94e28033005c98080df007a0064035813100361514076931d00ae00bc127401b91da005c00c9301095e037c02f803d026201ac241877126be0524144916301da27744624019a6020184484801e80230d9c0ac8035058627ec11e81da801f1ec40d58010800b001400b8eb5000100168558004801b00240384005801201c40078017000a000400680e306ce050c00b8049000e508c8f1932d01660a0405785312a324d72002c00f001a005c003801d28464cb400280ef025e501c064400f8012003400b8103023a045403680e900de14bc1458845108e20d4413801901f641bc0b0800f018a006c109810e8037) (q (ReplayFast.packedGroup 3 0x340018013012e061c00b80f3091200042f48787296e0334055800500e60044084816f2bc6026c06c841309a203e2000c0c1002e03cc00081250f32128400180970026001c148800500e63284469884313f64d749f180cc800b005c079868d000204942508003012e0a4400081250026001c04d937f07da120406680ab031214c405c4003800a000c03980131d6a0434005809b08fe0fb400380f302120294006868900ba00044a18833024a4ac4066400b800e000c009800900e60c3c0384005800a0532001c007000a0b9c00f4001800e4f3c00c8001001640bc0018019095e06a48e2800e8017006416480008007) (ReplayFast.packedGroup 0 0x180010055000e0008003012e00240ca80708003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41413 : (runProg 6 (evenMask 217) (s41413,get4 s41413 0) p41413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h85 h98 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s41413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z7788,(R u1 Z3 1)⟩,⟨Z904,Z5103,Z904,Z904⟩,⟨Z1765,(R (R Z5969 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2544,(R Z6939 u108 108),Z2544,Z2544⟩⟩,⟨⟨Z345,Z3666,Z345,Z345⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨(R u37 Z1912 37),Z6580,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2697,Z7089,Z2697,Z2697⟩⟩,⟨⟨(R Z589 u4 4),Z3883,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5473,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),(R (R Z6762 u4 4) u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7267 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z726,(R (R Z4678 u56 56) u120 120),Z726,Z726⟩,⟨(R u30 Z1506 30),Z5710,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2379,(R (R Z6855 u4 4) u68 68),Z2379,Z2379⟩,⟨Z3192,Z7482,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R Z7808 u104 104),(R u65 Z25 65)⟩,⟨Z926,Z5128,Z926,Z926⟩,⟨Z1818,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1818,Z1818⟩,⟨Z2585,(R Z6996 u98 98),Z2585,Z2585⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨(R u30 Z1112 30),Z5312,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u37 Z1972 37),Z6676,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2774 u56 56),(R Z7136 u98 98),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z644 u5 5),Z4150,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1358 u94 94),Z5506,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,(R (R Z6781 u4 4) u68 68),Z2242,Z2242⟩,⟨(R u121 Z2982 121),(R Z7333 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z763,Z4981,Z763,Z763⟩,⟨(R u30 Z1523 30),(R (R Z5770 u56 56) u120 120),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2417,(R (R Z6871 u4 4) u68 68),Z2417,Z2417⟩,⟨Z3240,(R Z7643 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z970 91),(R (R Z5153 u56 56) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R Z6024 u4 4) u68 68),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2630,(R Z7017 u108 108),Z2630,Z2630⟩⟩,⟨⟨Z484,Z3789,Z484,Z484⟩,⟨(R u21 Z1151 21),Z5401,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u57 Z2070 57),(R (R Z6726 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2804,(R Z7155 u108 108),Z2804,Z2804⟩⟩,⟨⟨Z676,Z4276,Z676,Z676⟩,⟨(R u91 Z1393 91),Z5606,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R (R Z6800 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,(R Z7375 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u8 Z785 8),Z5033,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1597 91),Z5799,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2441,Z6892,Z2441,Z2441⟩,⟨Z3270,(R Z7671 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3616,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1019,Z5177,Z1019,Z1019⟩,⟨(R u101 Z1895 101),(R Z6202 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2662,Z7047,Z2662,Z2662⟩⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨(R Z1198 u85 85),Z5444,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,(R (R Z6744 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2858,Z7203,Z2858,Z2858⟩⟩,⟨⟨Z698,Z4562,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5663,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2350,(R (R (R Z6839 u4 4) u68 68) u98 98),Z2350,Z2350⟩,⟨(R u121 Z3142 121),(R Z7453 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z824 u72 72),Z5082,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1653 u94 94),(R (R Z5869 u56 56) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2461,Z6913,Z2461,Z2461⟩,⟨Z3303,(R Z7755 u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z7795,(R u1 Z9 1)⟩,⟨Z910,(R (R Z5111 u56 56) u120 120),Z910,Z910⟩,⟨Z1788,(R (R Z5973 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2553,Z6944,Z2553,Z2553⟩⟩,⟨⟨(R Z350 u72 72),Z3690,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1099 21),Z5248,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),(R (R Z6602 u104 104) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2703 37),Z7109,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z612 u68 68),Z3891,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5481,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2227,(R (R Z6767 u4 4) u68 68),Z2227,Z2227⟩,⟨(R u57 Z2952 57),(R Z7271 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,(R (R Z4714 u56 56) u120 120),Z739,Z739⟩,⟨(R u30 Z1510 30),(R (R Z5734 u56 56) u120 120),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2385,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2385,Z2385⟩,⟨Z3201,Z7510,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3447,(R Z7812 u104 104),(R u65 Z29 65)⟩,⟨Z930,(R (R Z5134 u56 56) u120 120),Z930,Z930⟩,⟨Z1823,(R (R (R Z6002 u4 4) u68 68) u108 108),Z1823,Z1823⟩,⟨(R Z2592 u98 98),Z7004,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3747,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1133,Z5325,Z1133,Z1133⟩,⟨(R u101 Z1996 101),Z6700,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2778,Z7140,Z2778,Z2778⟩⟩,⟨⟨Z650,Z4160,Z650,Z650⟩,⟨(R u91 Z1379 91),(R (R Z5547 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7339,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z768,Z5010,Z768,Z768⟩,⟨(R u27 Z1559 27),Z5774,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z6875 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3251,(R Z7648 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R u91 Z979 91),Z5159,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),Z6044,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2642,Z7023,Z2642,Z2642⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨(R u21 Z1163 21),(R (R Z5408 u56 56) u120 120),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2102 121),(R (R Z6730 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2827 u56 56),Z7162,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z680,Z4319,Z680,Z680⟩,⟨(R u27 Z1402 27),Z5610,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R (R Z6804 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,Z7383,Z3100,Z3100⟩⟩,⟨⟨(R u8 Z797 8),Z5065,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1620 30),Z5841,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2445,Z6896,Z2445,Z2445⟩,⟨Z3277,Z7680,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3635,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1030,Z5181,Z1030,Z1030⟩,⟨(R u101 Z1899 101),(R Z6268 u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2670 u56 56),(R Z7060 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1204 8),Z5454,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6748 u4 4) u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7232,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z704,(R (R Z4576 u56 56) u120 120),Z704,Z704⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5670,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2355,(R (R (R Z6843 u4 4) u68 68) u98 98),Z2355,Z2355⟩,⟨(R u121 Z3150 121),Z7459,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z829 u72 72),Z5086,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,(R (R Z5956 u4 4) u68 68),Z1657,Z1657⟩,⟨Z2477,Z6917,Z2477,Z2477⟩,⟨(R Z3312 u120 120),(R Z7771 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R (R Z7800 u104 104) u108 108),(R u1 Z17 1)⟩,⟨Z916,Z5116,Z916,Z916⟩,⟨Z1801,(R (R Z5982 u4 4) u68 68),Z1801,Z1801⟩,⟨Z2560,Z6958,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z357 8),Z3696,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5261,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z1958,(R Z6614 u104 104),Z1958,Z1958⟩,⟨(R u101 Z2732 101),Z7114,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4126,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u30 Z1324 30),Z5491,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2231,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2231,Z2231⟩,⟨(R u121 Z2974 121),Z7285,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z753,Z4911,Z753,Z753⟩,⟨(R u30 Z1514 30),(R (R Z5748 u56 56) u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2394,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2394,Z2394⟩,⟨(R Z3209 u94 94),(R (R Z7539 u104 104) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R Z7817 u104 104),(R u65 Z34 65)⟩,⟨Z934,Z5138,Z934,Z934⟩,⟨Z1830,(R (R Z6008 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2606,Z7008,Z2606,Z2606⟩⟩,⟨⟨Z455,Z3753,Z455,Z455⟩,⟨(R (R Z1142 u85 85) u94 94),Z5353,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u101 Z2000 101),(R (R Z6716 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2796,(R Z7147 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z668,(R (R Z4174 u56 56) u120 120),Z668,Z668⟩,⟨(R u91 Z1383 91),Z5588,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R Z6790 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7357 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z773,Z5015,Z773,Z773⟩,⟨(R u91 Z1580 91),(R (R Z5779 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2433,(R (R Z6879 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3259,Z7656,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,Z5165,Z989,Z989⟩,⟨(R u37 Z1885 37),Z6080,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2647,Z7029,Z2647,Z2647⟩⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨Z2117,(R (R Z6734 u4 4) u68 68),Z2117,Z2117⟩,⟨Z2845,Z7176,Z2845,Z2845⟩⟩,⟨⟨Z684,Z4343,Z684,Z684⟩,⟨(R u91 Z1422 91),Z5636,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2332,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2332,Z2332⟩,⟨Z3105,Z7399,Z3105,Z3105⟩⟩,⟨⟨Z807,Z5070,Z807,Z807⟩,⟨Z1631,(R (R Z5849 u56 56) u120 120),Z1631,Z1631⟩,⟨Z2449,Z6901,Z2449,Z2449⟩,⟨(R Z3288 u56 56),(R (R Z7742 u98 98) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3642,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1040 u68 68),(R (R Z5187 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1904 101),Z6286,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2681,Z7068,Z2681,Z2681⟩⟩,⟨⟨(R u91 Z555 91),Z3863,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u8 Z1218 8),Z5462,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2175,(R (R (R Z6754 u4 4) u68 68) u98 98),Z2175,Z2175⟩,⟨(R u121 Z2936 121),(R (R Z7249 u98 98) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z712,Z4610,Z712,Z712⟩,⟨(R (R Z1495 u85 85) u94 94),Z5691,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2367,(R (R (R Z6847 u4 4) u68 68) u98 98),Z2367,Z2367⟩,⟨Z3172,(R Z7464 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5091,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5960 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6926,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3316 u120 120),(R Z7775 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z7804 u104 104),(R u65 Z21 65)⟩,⟨Z922,Z5121,Z922,Z922⟩,⟨Z1813,(R (R (R Z5991 u4 4) u68 68) u98 98),Z1813,Z1813⟩,⟨Z2574,Z6979,Z2574,Z2574⟩⟩,⟨⟨(R u8 Z367 8),Z3718,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R u37 Z1962 37),(R Z6636 u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2748 u85 85),(R Z7132 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z639 u5 5),Z4136,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1354 u94 94),(R (R Z5499 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2236,(R (R Z6776 u4 4) u68 68),Z2236,Z2236⟩,⟨(R u121 Z2978 121),Z7301,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z758,Z4957,Z758,Z758⟩,⟨(R u30 Z1518 30),Z5759,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2406,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2406,Z2406⟩,⟨Z3219,(R Z7544 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7826 u108 108),(R u1 Z42 1)⟩,⟨(R u27 Z944 27),Z5147,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R Z6016 u4 4) u68 68),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2621,(R Z7013 u104 104),Z2621,Z2621⟩⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨(R (R Z1146 u85 85) u94 94),Z5377,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u8 Z2020 8),(R (R Z6722 u4 4) u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2800 u120 120),(R Z7151 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z672,Z4182,Z672,Z672⟩,⟨(R u91 Z1388 91),(R (R Z5594 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6796 u4 4) u68 68) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3073,(R Z7371 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z777,Z5022,Z777,Z777⟩,⟨(R u91 Z1590 91),(R (R Z5785 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2437,(R (R Z6883 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3264,(R Z7663 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1013 u4 4),Z5172,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1891 101),Z6100,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2655,Z7037,Z2655,Z2655⟩⟩,⟨⟨Z508,Z3824,Z508,Z508⟩,⟨Z1194,Z5436,Z1194,Z1194⟩,⟨Z2132,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2132,Z2132⟩,⟨(R Z2854 u120 120),Z7190,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u30 Z688 30),Z4476,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1426 91),Z5653,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R (R Z6825 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u121 Z3132 121),(R Z7427 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z815,Z5076,Z815,Z815⟩,⟨Z1649,(R (R Z5857 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2453,(R Z6909 u104 104),Z2453,Z2453⟩,⟨Z3294,(R (R Z7746 u98 98) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3649,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5191,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1908 37),(R (R Z6540 u98 98) u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2689,(R Z7075 u108 108),Z2689,Z2689⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨Z1238,Z5466,Z1238,Z1238⟩,⟨Z2214,(R (R Z6758 u4 4) u68 68),Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R Z7257 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4660 u56 56) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1502 30),(R (R Z5698 u56 56) u120 120),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2375,(R (R Z6851 u4 4) u68 68),Z2375,Z2375⟩,⟨(R u30 Z3178 30),(R Z7469 u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R Z878 u85 85),Z5096,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1733,(R (R Z5965 u4 4) u68 68),Z1733,Z1733⟩,⟨(R u121 Z2525 121),Z6932,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7789,(R u1 Z5 1)⟩,⟨Z906,Z5106,Z906,Z906⟩,⟨Z1773,(R (R Z5970 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2547,Z6940,Z2547,Z2547⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1096 21),Z5214,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1913 37),Z6588,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2698 u120 120),Z7091,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z590 u4 4),Z3885,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5474,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2222,(R (R Z6763 u4 4) u68 68),Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R Z7268 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z728,(R (R Z4680 u56 56) u120 120),Z728,Z728⟩,⟨(R u30 Z1507 30),(R (R Z5713 u56 56) u120 120),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2380,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2380,Z2380⟩,⟨Z3195,(R Z7502 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨Z927,Z5129,Z927,Z927⟩,⟨Z1819,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1819,Z1819⟩,⟨(R Z2588 u98 98),(R Z6997 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3743,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1113 30),Z5315,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z1973 37),Z6692,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2775 u56 56),(R Z7137 u104 104),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z645,Z4152,Z645,Z645⟩,⟨(R u27 Z1364 27),Z5507,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2243,(R (R (R Z6783 u4 4) u68 68) u98 98),Z2243,Z2243⟩,⟨Z2998,(R Z7335 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z764,Z4992,Z764,Z764⟩,⟨(R u30 Z1524 30),Z5771,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2420,(R (R Z6872 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3245,(R (R Z7644 u98 98) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z5154,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1873 37),(R (R Z6026 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2632,(R Z7018 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z485,Z3799,Z485,Z485⟩,⟨(R u21 Z1152 21),Z5403,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2093 121),(R (R Z6727 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2805 u120 120),(R Z7157 u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u30 Z677 30),Z4278,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1394,Z5607,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R Z6801 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3093,(R Z7376 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u8 Z786 8),Z5039,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1598 91),(R (R Z5812 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2442,(R Z6893 u104 104),Z2442,Z2442⟩,⟨Z3271,Z7673,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3620,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1022,Z5178,Z1022,Z1022⟩,⟨(R u101 Z1896 101),(R Z6256 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2663,Z7048,Z2663,Z2663⟩⟩,⟨⟨(R u27 Z520 27),Z3837,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1199,Z5447,Z1199,Z1199⟩,⟨Z2162,(R (R Z6745 u4 4) u68 68),Z2162,Z2162⟩,⟨(R u57 Z2929 57),(R Z7207 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z699,Z4568,Z699,Z699⟩,⟨Z1446,Z5664,Z1446,Z1446⟩,⟨Z2351,(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),Z2351,Z2351⟩,⟨(R u121 Z3143 121),(R Z7454 u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z825 u72 72),Z5083,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1654 u94 94),(R (R Z5870 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2464,Z6914,Z2464,Z2464⟩,⟨Z3306,(R Z7761 u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R (R Z7797 u104 104) u108 108),(R u1 Z10 1)⟩,⟨Z911,Z5112,Z911,Z911⟩,⟨Z1797,(R (R Z5974 u4 4) u68 68),Z1797,Z1797⟩,⟨Z2554,Z6945,Z2554,Z2554⟩⟩,⟨⟨Z352,Z3691,Z352,Z352⟩,⟨(R u30 (R u21 Z1100 21) 30),(R (R Z5254 u56 56) u120 120),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1940 101),(R (R Z6604 u104 104) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7110 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4082,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5485,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2228,(R (R (R Z6769 u4 4) u68 68) u98 98),Z2228,Z2228⟩,⟨(R u57 Z2954 57),Z7278,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z750,(R (R Z4718 u56 56) u120 120),Z750,Z750⟩,⟨(R u30 Z1511 30),Z5736,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2388,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2388,Z2388⟩,⟨(R Z3206 u94 94),(R (R Z7523 u98 98) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3449,(R Z7814 u104 104),(R u65 Z30 65)⟩,⟨Z931,Z5135,Z931,Z931⟩,⟨Z1824,(R (R Z6005 u4 4) u68 68),Z1824,Z1824⟩,⟨(R Z2593 u98 98),Z7005,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1134,Z5328,Z1134,Z1134⟩,⟨(R u101 Z1997 101),(R (R Z6713 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2779 u56 56),Z7142,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,⟨(R u91 Z1380 91),Z5552,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),(R (R Z6787 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7341,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z5012,Z770,Z770⟩,⟨(R u27 Z1565 27),(R (R Z5775 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,(R (R Z6876 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3252,(R Z7650 u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),(R (R Z5161 u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z6056,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2644,Z7025,Z2644,Z2644⟩⟩,⟨⟨Z495,Z3814,Z495,Z495⟩,⟨(R u21 Z1164 21),Z5409,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2829 u56 56),Z7165,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u30 Z681 30),Z4322,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1403 27),(R (R Z5613 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,(R (R Z6805 u4 4) u68 68),Z2325,Z2325⟩,⟨(R Z3101 u108 108),Z7385,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z800,Z5066,Z800,Z800⟩,⟨(R u30 Z1621 30),Z5845,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2446,Z6897,Z2446,Z2446⟩,⟨Z3280,(R (R Z7733 u98 98) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z290,Z3637,Z290,Z290⟩,⟨Z1033,Z5182,Z1033,Z1033⟩,⟨(R u101 Z1901 101),Z6272,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2675,(R Z7061 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1207 8),Z5457,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2168 u98 98),(R (R Z6749 u4 4) u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2933 121),Z7233,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z706,Z4578,Z706,Z706⟩,⟨(R u21 Z1461 21),(R (R Z5676 u56 56) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2356,(R (R (R Z6844 u4 4) u68 68) u98 98),Z2356,Z2356⟩,⟨Z3155,(R (R Z7461 u104 104) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z830,Z5088,Z830,Z830⟩,⟨(R Z1658 u94 94),(R (R Z5957 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6920,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3313,(R Z7772 u104 104),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R Z7801 u104 104) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z918,Z5117,Z918,Z918⟩,⟨Z1808,(R (R Z5984 u4 4) u68 68),Z1808,Z1808⟩,⟨Z2561,Z6973,Z2561,Z2561⟩⟩,⟨⟨(R u8 Z361 8),Z3708,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5266,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1959 37),(R Z6616 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2734 101),(R (R Z7129 u98 98) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4128,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1347,Z5492,Z1347,Z1347⟩,⟨Z2232,(R (R Z6773 u4 4) u68 68),Z2232,Z2232⟩,⟨(R u121 Z2975 121),Z7286,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z754,Z4912,Z754,Z754⟩,⟨(R u30 Z1515 30),(R (R Z5749 u56 56) u120 120),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2401,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2401,Z2401⟩,⟨(R Z3210 u94 94),(R Z7540 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7818 u108 108),Z35⟩,⟨Z935,Z5140,Z935,Z935⟩,⟨Z1832,(R (R Z6010 u4 4) u68 68),Z1832,Z1832⟩,⟨Z2616,(R Z7010 u104 104),Z2616,Z2616⟩⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z5359 u56 56) u120 120),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2009 u104 104),(R (R Z6717 u4 4) u68 68),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2797,(R Z7148 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z669,(R (R Z4176 u56 56) u120 120),Z669,Z669⟩,⟨(R u91 Z1384 91),Z5589,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2294 37),(R (R Z6791 u4 4) u68 68),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7362 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z774,Z5018,Z774,Z774⟩,⟨(R u91 Z1584 91),Z5780,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2434,(R (R Z6880 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3260,(R (R Z7660 u104 104) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3598,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R (R Z5168 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6084,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2649,Z7030,Z2649,Z2649⟩⟩,⟨⟨Z504,Z3820,Z504,Z504⟩,⟨Z1183,Z5432,Z1183,Z1183⟩,⟨Z2126,(R (R Z6736 u4 4) u68 68),Z2126,Z2126⟩,⟨Z2847,(R Z7180 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4355 u56 56) u120 120),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1423 91),Z5637,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2333,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2333,Z2333⟩,⟨(R u57 Z3111 57),(R Z7403 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z809,Z5071,Z809,Z809⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,⟨Z2450,Z6902,Z2450,Z2450⟩,⟨(R Z3290 u56 56),(R (R Z7743 u98 98) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3644,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1041 u68 68),(R (R Z5188 u56 56) u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1905,Z6288,Z1905,Z1905⟩,⟨Z2683,Z7070,Z2683,Z2683⟩⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5463,Z1228,Z1228⟩,⟨Z2193,(R (R Z6755 u4 4) u68 68),Z2193,Z2193⟩,⟨(R u121 Z2938 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z715,Z4614,Z715,Z715⟩,⟨(R Z1496 u94 94),Z5692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2369,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2369,Z2369⟩,⟨(R u30 Z3173 30),(R Z7465 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u65 Z859 65),Z5092,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5961 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6927,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3317,(R Z7777 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7805 u104 104),(R u65 Z22 65)⟩,⟨Z923,Z5125,Z923,Z923⟩,⟨Z1814,(R (R (R Z5992 u4 4) u68 68) u98 98),Z1814,Z1814⟩,⟨Z2578,Z6980,Z2578,Z2578⟩⟩,⟨⟨(R u8 Z368 8),Z3726,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u30 Z1109 30),Z5297,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1969 37),(R Z6640 u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,(R Z7133 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R Z640 u5 5),Z4142,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1355 u94 94),(R (R Z5503 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2239,(R (R Z6777 u4 4) u68 68),Z2239,Z2239⟩,⟨(R u121 Z2979 121),Z7303,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z759,Z4958,Z759,Z759⟩,⟨(R u30 Z1519 30),Z5761,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2407,(R (R (R Z6868 u4 4) u68 68) u108 108),Z2407,Z2407⟩,⟨Z3232,Z7552,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z7835,(R u1 Z43 1)⟩,⟨(R u27 Z945 27),Z5148,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z6018 u4 4) u68 68),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2623,(R Z7014 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨Z1148,(R (R Z5378 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u8 Z2029 8),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z2801 u120 120),(R Z7152 u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z673,Z4184,Z673,Z673⟩,⟨(R u91 Z1389 91),Z5596,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z6797 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,(R Z7372 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u8 Z782 8),Z5026,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1591 91),Z5789,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2438,Z6884,Z2438,Z2438⟩,⟨Z3265,(R Z7665 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u4 4),(R (R Z5174 u56 56) u120 120),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1892 101),(R Z6138 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2656,Z7041,Z2656,Z2656⟩⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨(R Z1195 u85 85),(R (R Z5439 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2135,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2135,Z2135⟩,⟨(R Z2855 u120 120),(R Z7194 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨(R u91 Z1427 91),Z5656,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,(R (R Z6826 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u121 Z3136 121),Z7432,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z816,Z5078,Z816,Z816⟩,⟨Z1650,Z5860,Z1650,Z1650⟩,⟨Z2454,(R Z6910 u108 108),Z2454,Z2454⟩,⟨Z3296,(R (R Z7747 u98 98) u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3661,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5192,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1909 37),(R Z6548 u98 98),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2694 u120 120),Z7080,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z572,Z3875,Z572,Z572⟩,⟨(R Z1249 u120 120),Z5468,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2217 u108 108),(R (R Z6759 u4 4) u68 68),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),Z7260,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4662,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1503 30),(R (R Z5702 u56 56) u120 120),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2376,(R (R Z6852 u4 4) u68 68),Z2376,Z2376⟩,⟨Z3179,Z7474,Z3179,Z3179⟩⟩,⟨⟨Z883,(R (R Z5098 u56 56) u120 120),Z883,Z883⟩,⟨Z1734,(R (R Z5966 u4 4) u68 68),Z1734,Z1734⟩,⟨(R u121 Z2529 121),Z6934,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,Z7793,(R u1 Z6 1)⟩,⟨Z908,Z5108,Z908,Z908⟩,⟨Z1786,(R (R Z5971 u4 4) u68 68),Z1786,Z1786⟩,⟨Z2548,Z6942,Z2548,Z2548⟩⟩,⟨⟨(R Z348 u72 72),Z3670,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5215,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1914 37),Z6590,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2699 u120 120),Z7092,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z592,Z3887,Z592,Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5478,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,(R (R Z6764 u4 4) u68 68),Z2224,Z2224⟩,⟨(R u57 Z2949 57),(R Z7269 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z733,Z4684,Z733,Z733⟩,⟨(R u30 Z1508 30),Z5714,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2381,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2381,Z2381⟩,⟨Z3196,(R Z7504 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨Z928,Z5131,Z928,Z928⟩,⟨Z1820,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1820,Z1820⟩,⟨(R Z2590 u98 98),(R Z7001 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z6696,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2776 u56 56),(R Z7138 u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,⟨(R u27 Z1377 27),Z5508,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2244,(R (R Z6784 u4 4) u68 68),Z2244,Z2244⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7337,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z5002,Z765,Z765⟩,⟨(R u30 Z1525 30),Z5772,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2421,(R (R Z6873 u4 4) u68 68),Z2421,Z2421⟩,⟨Z3246,(R Z7646 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),Z5155,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1875 37),Z6038,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2639,(R Z7021 u108 108),Z2639,Z2639⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨Z1158,(R (R Z5404 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u121 Z2096 121),(R (R Z6728 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2806,Z7158,Z2806,Z2806⟩⟩,⟨⟨Z678,Z4286,Z678,Z678⟩,⟨(R u27 Z1398 27),Z5608,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z6802 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R Z7377 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u8 Z792 8),Z5041,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1603,Z5820,Z1603,Z1603⟩,⟨Z2443,(R Z6894 u108 108),Z2443,Z2443⟩,⟨Z3274,Z7675,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1026,(R (R Z5179 u56 56) u120 120),Z1026,Z1026⟩,⟨(R u101 Z1897 101),(R Z6262 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2667,Z7049,Z2667,Z2667⟩⟩,⟨⟨(R u27 Z531 27),Z3840,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),(R (R Z5450 u56 56) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6746 u4 4) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R Z7228 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z701,Z4572,Z701,Z701⟩,⟨Z1447,Z5665,Z1447,Z1447⟩,⟨Z2353,(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),Z2353,Z2353⟩,⟨(R u121 Z3144 121),Z7455,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z5084 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1655 u94 94),(R (R Z5871 u56 56) u120 120),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2465,Z6915,Z2465,Z2465⟩,⟨Z3309,(R Z7762 u98 98),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R (R Z7798 u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z913,Z5113,Z913,Z913⟩,⟨Z1799,(R (R Z5975 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2557,Z6950,Z2557,Z2557⟩⟩,⟨⟨(R u8 Z355 8),Z3692,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1101 21),Z5256,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1941 101),(R Z6606 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7112,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z614 u108 108),Z4122,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5487,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2229,(R (R Z6770 u4 4) u68 68),Z2229,Z2229⟩,⟨(R u57 Z2956 57),Z7279,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z751,(R (R Z4719 u56 56) u120 120),Z751,Z751⟩,⟨(R u30 Z1512 30),Z5737,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2389,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2389,Z2389⟩,⟨(R Z3207 u94 94),(R Z7526 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7815 u104 104),(R u65 Z31 65)⟩,⟨Z932,Z5136,Z932,Z932⟩,⟨Z1826,(R (R Z6006 u4 4) u68 68),Z1826,Z1826⟩,⟨Z2594,Z7006,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1137,Z5330,Z1137,Z1137⟩,⟨(R u101 Z1998 101),(R (R Z6714 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,(R (R Z7145 u104 104) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,⟨(R u91 Z1381 91),(R (R Z5583 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),(R (R Z6788 u4 4) u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7354 u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z771,Z5013,Z771,Z771⟩,⟨(R u27 Z1566 27),Z5776,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2431,(R (R Z6877 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3257,(R Z7652 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),Z5162,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1882 37),(R Z6070 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2645,Z7026,Z2645,Z2645⟩⟩,⟨⟨Z497,Z3816,Z497,Z497⟩,⟨Z1180,(R (R Z5412 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u121 Z2109 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2830 u56 56),Z7167,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z682,Z4330,Z682,Z682⟩,⟨(R u27 Z1404 27),Z5615,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,(R (R (R Z6819 u4 4) u68 68) u98 98),Z2329,Z2329⟩,⟨(R Z3102 u108 108),Z7387,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z804,Z5067,Z804,Z804⟩,⟨(R u30 Z1622 30),(R (R Z5847 u56 56) u120 120),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2447,Z6899,Z2447,Z2447⟩,⟨Z3283,(R Z7737 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3639,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1038 u68 68),(R (R Z5183 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1902 101),Z6276,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2676,Z7062,Z2676,Z2676⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1209 8),(R (R Z5460 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6750 u4 4) u68 68),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),Z7234,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z708,Z4580,Z708,Z708⟩,⟨Z1489,(R (R Z5683 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2358,(R (R (R Z6845 u4 4) u68 68) u98 98),Z2358,Z2358⟩,⟨Z3158,(R Z7462 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5089,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5958 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6924 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3314 u120 120),(R Z7773 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R (R Z7802 u104 104) u108 108),(R u65 Z19 65)⟩,⟨Z920,Z5118,Z920,Z920⟩,⟨Z1811,(R (R (R Z5989 u4 4) u68 68) u98 98),Z1811,Z1811⟩,⟨Z2568,(R Z6974 u104 104),Z2568,Z2568⟩⟩,⟨⟨(R u8 Z362 8),Z3713,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u21 Z1105 21),(R (R Z5273 u56 56) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1960 37),(R Z6620 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2738 101),(R (R Z7130 u98 98) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,⟨Z1349,Z5493,Z1349,Z1349⟩,⟨Z2233,(R (R Z6774 u4 4) u68 68),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R Z7299 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z755,(R (R Z4917 u56 56) u120 120),Z755,Z755⟩,⟨(R u30 Z1516 30),Z5754,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2403,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2403,Z2403⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z7820 u108 108),(R u1 Z40 1)⟩,⟨Z936,(R (R Z5144 u56 56) u120 120),Z936,Z936⟩,⟨Z1835,(R (R Z6012 u4 4) u68 68),Z1835,Z1835⟩,⟨Z2618,(R Z7011 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨(R Z1144 u85 85),Z5361,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2016,(R (R Z6719 u4 4) u68 68),Z2016,Z2016⟩,⟨Z2798,(R Z7149 u104 104),Z2798,Z2798⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨(R u91 Z1385 91),Z5591,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2296 37),(R (R Z6792 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3052,Z7365,Z3052,Z3052⟩⟩,⟨⟨Z775,Z5019,Z775,Z775⟩,⟨(R u91 Z1585 91),(R (R Z5783 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2435,(R (R Z6881 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3262,(R Z7661 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1011,Z5169,Z1011,Z1011⟩,⟨(R u101 Z1889 101),Z6088,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2650,Z7032,Z2650,Z2650⟩⟩,⟨⟨Z506,Z3822,Z506,Z506⟩,⟨Z1184,Z5433,Z1184,Z1184⟩,⟨Z2128,(R (R (R Z6738 u4 4) u68 68) u98 98),Z2128,Z2128⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨Z686,Z4362,Z686,Z686⟩,⟨(R u91 Z1424 91),(R (R Z5647 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2336,(R (R Z6823 u4 4) u68 68),Z2336,Z2336⟩,⟨(R u57 Z3117 57),(R Z7424 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z810,Z5072,Z810,Z810⟩,⟨Z1641,(R (R Z5853 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2451,Z6905,Z2451,Z2451⟩,⟨Z3291,(R (R Z7744 u98 98) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z298,Z3645,Z298,Z298⟩,⟨(R u21 Z1044 21),(R (R Z5189 u56 56) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1906 37),(R Z6320 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2687,(R Z7072 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5464,Z1229,Z1229⟩,⟨Z2207,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7251 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4638,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5694 u56 56) u120 120),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2371,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2371,Z2371⟩,⟨(R u30 Z3174 30),(R Z7466 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u65 Z866 65),Z5093,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5962 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2490 57),Z6928,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3321,Z7782,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R Z7806 u104 104),(R u65 Z23 65)⟩,⟨Z924,Z5126,Z924,Z924⟩,⟨Z1815,(R (R Z5994 u4 4) u68 68),Z1815,Z1815⟩,⟨Z2580,(R (R Z6993 u98 98) u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u8 Z369 8),Z3727,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u30 Z1110 30),(R (R Z5308 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1970 37),Z6656,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2758,(R Z7134 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R Z642 u5 5),Z4144,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1356 u94 94),(R (R Z5504 u56 56) u120 120),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2240,(R (R Z6778 u4 4) u68 68),Z2240,Z2240⟩,⟨(R u121 Z2980 121),Z7308,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,Z4959,Z760,Z760⟩,⟨(R u30 Z1520 30),(R (R Z5764 u56 56) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2409,(R (R Z6869 u4 4) u68 68),Z2409,Z2409⟩,⟨Z3234,Z7559,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7836,(R u1 Z44 1)⟩,⟨(R u91 Z964 91),Z5150,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z6020 u4 4) u68 68),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2626,(R Z7015 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,⟨(R u21 Z1149 21),Z5379,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2032 u56 56),(R (R (R Z6724 u4 4) u68 68) u108 108),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R Z2802 u120 120),(R Z7153 u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u30 Z674 30),Z4188,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1390 91),Z5601,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3075,(R Z7373 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z783,Z5027,Z783,Z783⟩,⟨(R u91 Z1592 91),Z5793,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2439,Z6886,Z2439,Z2439⟩,⟨Z3267,(R Z7667 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3604,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1015 u4 4),Z5175,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1893 101),(R Z6140 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2657,(R Z7043 u98 98),Z2657,Z2657⟩⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,⟨(R Z1196 u85 85),Z5441,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2137,(R (R Z6742 u4 4) u68 68),Z2137,Z2137⟩,⟨(R Z2856 u120 120),Z7196,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4538 u56 56) u120 120),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1428 91),(R (R Z5659 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,(R (R Z6827 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u121 Z3137 121),(R (R Z7445 u98 98) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z5079,Z819,Z819⟩,⟨Z1651,(R (R Z5863 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2455,Z6911,Z2455,Z2455⟩,⟨Z3297,(R (R Z7751 u98 98) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3663,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5196,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1910 37),(R Z6570 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2695 u120 120),(R Z7085 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5469 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),(R (R Z6760 u4 4) u68 68),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),(R (R Z7265 u104 104) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4666,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1504 30),(R (R Z5704 u56 56) u120 120),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2377,(R (R Z6853 u4 4) u68 68),Z2377,Z2377⟩,⟨Z3186,Z7477,Z3186,Z3186⟩⟩,⟨⟨Z896,Z5099,Z896,Z896⟩,⟨Z1735,(R (R Z5967 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2537,(R Z6936 u98 98),Z2537,Z2537⟩,⟨Z3341,Z7786,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,Z7794,(R u1 Z7 1)⟩,⟨Z909,Z5109,Z909,Z909⟩,⟨Z1787,(R (R Z5972 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2551,Z6943,Z2551,Z2551⟩⟩,⟨⟨(R Z349 u72 72),Z3689,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1098 21),Z5221,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1915 37),Z6592,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2700,(R Z7108 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z603,Z3888,Z603,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5479,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2226,(R (R Z6765 u4 4) u68 68),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z7270 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z737,(R (R Z4710 u56 56) u120 120),Z737,Z737⟩,⟨(R u30 Z1509 30),Z5715,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2382,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2382,Z2382⟩,⟨Z3198,Z7506,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R Z7811 u104 104),(R u65 Z28 65)⟩,⟨Z929,Z5132,Z929,Z929⟩,⟨Z1821,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1821,Z1821⟩,⟨(R Z2591 u98 98),Z7003,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1115 30),(R (R Z5323 u56 56) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1995 101),Z6698,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2777 u56 56),Z7139,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,⟨(R u91 Z1378 91),(R (R Z5538 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2245,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2245,Z2245⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7338,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z5003,Z766,Z766⟩,⟨(R u30 Z1526 30),Z5773,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2427,(R (R Z6874 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3247,(R Z7647 u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3522,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u91 Z977 91),Z5158,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1876 37),Z6040,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2641,Z7022,Z2641,Z2641⟩⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,⟨(R u21 Z1161 21),Z5405,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2100 121),(R (R Z6729 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2817,Z7159,Z2817,Z2817⟩⟩,⟨⟨(R u30 Z679 30),Z4302,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1399 27),Z5609,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R (R Z6803 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R Z7378 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z5057,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,Z5821,Z1606,Z1606⟩,⟨Z2444,Z6895,Z2444,Z2444⟩,⟨Z3276,Z7676,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3633,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1028,Z5180,Z1028,Z1028⟩,⟨(R u101 Z1898 101),(R Z6264 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2668 u56 56),Z7050,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z5452,Z1201,Z1201⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6747 u4 4) u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R Z7230 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z702,(R (R Z4574 u56 56) u120 120),Z702,Z702⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z5668 u56 56) u120 120),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2354,(R (R (R Z6842 u4 4) u68 68) u98 98),Z2354,Z2354⟩,⟨(R u121 Z3149 121),Z7458,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z828 u72 72),Z5085,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1656 u94 94),(R (R Z5954 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2471,Z6916,Z2471,Z2471⟩,⟨(R Z3311 u120 120),(R Z7770 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R (R Z7799 u104 104) u108 108),(R u1 Z16 1)⟩,⟨Z914,Z5115,Z914,Z914⟩,⟨Z1800,(R (R Z5976 u4 4) u68 68),Z1800,Z1800⟩,⟨Z2558,(R Z6951 u104 104),Z2558,Z2558⟩⟩,⟨⟨(R u8 Z356 8),Z3694,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1102 21),Z5257,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6610 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u101 Z2729 101),Z7113,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4124,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1307,(R (R Z5490 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2230,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2230,Z2230⟩,⟨(R u121 Z2973 121),Z7282,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z752,Z4908,Z752,Z752⟩,⟨(R u30 Z1513 30),(R (R Z5747 u56 56) u120 120),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2392,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2392,Z2392⟩,⟨(R Z3208 u94 94),(R Z7531 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R Z7816 u104 104),(R u65 Z32 65)⟩,⟨Z933,Z5137,Z933,Z933⟩,⟨Z1829,(R (R Z6007 u4 4) u68 68),Z1829,Z1829⟩,⟨Z2600,Z7007,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1140,Z5342,Z1140,Z1140⟩,⟨(R u101 Z1999 101),(R (R Z6715 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2788,(R Z7146 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z666,Z4172,Z666,Z666⟩,⟨(R u91 Z1382 91),Z5587,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),(R (R Z6789 u4 4) u68 68),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7356 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z772,Z5014,Z772,Z772⟩,⟨(R u27 Z1572 27),Z5777,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2432,(R (R Z6878 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3258,(R Z7653 u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z5163,Z985,Z985⟩,⟨(R u37 Z1883 37),(R Z6076 u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2646,Z7027,Z2646,Z2646⟩⟩,⟨⟨Z499,Z3817,Z499,Z499⟩,⟨Z1181,(R (R Z5414 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2112,(R (R Z6733 u4 4) u68 68),Z2112,Z2112⟩,⟨(R Z2831 u56 56),Z7169,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u30 Z683 30),Z4332,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1421 91),(R (R Z5634 u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2330,(R (R Z6820 u4 4) u68 68),Z2330,Z2330⟩,⟨(R Z3103 u108 108),Z7390,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z806,(R (R Z5069 u56 56) u120 120),Z806,Z806⟩,⟨Z1626,(R (R Z5848 u56 56) u120 120),Z1626,Z1626⟩,⟨Z2448,Z6900,Z2448,Z2448⟩,⟨(R Z3285 u56 56),(R (R (R Z7741 u98 98) u104 104) u108 108),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3641,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1039 u68 68),Z5184,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1903 101),Z6280,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2677,Z7064,Z2677,Z2677⟩⟩,⟨⟨(R u91 Z554 91),Z3862,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,Z5461,Z1212,Z1212⟩,⟨Z2170,(R (R Z6752 u4 4) u68 68),Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7236,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z710,Z4594,Z710,Z710⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5689 u56 56) u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2365,(R (R (R Z6846 u4 4) u68 68) u98 98),Z2365,Z2365⟩,⟨(R u30 Z3167 30),(R Z7463 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5090,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5959 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2485 u104 104),(R Z6925 u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3315 u120 120),(R Z7774 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z7803 u104 104),(R u65 Z20 65)⟩,⟨Z921,Z5119,Z921,Z921⟩,⟨Z1812,(R (R (R Z5990 u4 4) u68 68) u98 98),Z1812,Z1812⟩,⟨Z2571,Z6976,Z2571,Z2571⟩⟩,⟨⟨(R u8 Z363 8),Z3716,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u30 Z1106 30),(R (R Z5294 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1961 37),(R Z6628 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2740 101),(R Z7131 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,⟨Z1353,(R (R Z5495 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2235,(R (R Z6775 u4 4) u68 68),Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z7300 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z757,Z4953,Z757,Z757⟩,⟨(R u30 Z1517 30),(R (R Z5757 u56 56) u120 120),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2404,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2404,Z2404⟩,⟨Z3213,(R Z7542 u104 104),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7822 u108 108),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),Z5146,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6014 u4 4) u68 68),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2619,(R Z7012 u104 104),Z2619,Z2619⟩⟩,⟨⟨Z475,Z3760,Z475,Z475⟩,⟨(R (R Z1145 u85 85) u94 94),Z5376,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u8 Z2018 8),(R (R (R Z6721 u4 4) u68 68) u98 98),(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨Z2799,(R Z7150 u104 104),Z2799,Z2799⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨(R u91 Z1387 91),Z5592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2299,(R (R Z6794 u4 4) u68 68),Z2299,Z2299⟩,⟨Z3069,(R (R Z7370 u104 104) u108 108),Z3069,Z3069⟩⟩,⟨⟨Z776,Z5021,Z776,Z776⟩,⟨(R u91 Z1586 91),(R (R Z5784 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2436,(R (R Z6882 u4 4) u68 68),Z2436,Z2436⟩,⟨Z3263,(R Z7662 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1012 u4 4),Z5171,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1890 101),Z6092,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2651,Z7036,Z2651,Z2651⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨Z1193,Z5434,Z1193,Z1193⟩,⟨Z2130,(R (R Z6739 u4 4) u68 68),Z2130,Z2130⟩,⟨(R Z2853 u120 120),Z7183,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u30 Z687 30),Z4474,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1425 91),(R (R Z5649 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2339,(R (R Z6824 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u57 Z3118 57),(R Z7426 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,Z5074,Z813,Z813⟩,⟨Z1642,Z5854,Z1642,Z1642⟩,⟨Z2452,(R Z6907 u98 98),Z2452,Z2452⟩,⟨Z3293,(R (R Z7745 u98 98) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z300,Z300⟩,⟨(R u21 Z1055 21),Z5190,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1907 37),(R (R Z6538 u98 98) u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2688,(R Z7074 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1232,Z5465,Z1232,Z1232⟩,⟨Z2211,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2211,Z2211⟩,⟨(R u121 Z2940 121),(R Z7252 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4658 u56 56) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1501 30),Z5695,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2374,(R (R Z6850 u4 4) u68 68),Z2374,Z2374⟩,⟨(R u30 Z3176 30),(R Z7467 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u65 Z872 65),Z5095,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1726,(R (R Z5963 u4 4) u68 68),Z1726,Z1726⟩,⟨(R u121 Z2516 121),Z6931,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R Z7807 u104 104),(R u65 Z24 65)⟩,⟨Z925,Z5127,Z925,Z925⟩,⟨Z1817,(R (R Z5996 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2582,(R Z6995 u98 98),Z2582,Z2582⟩⟩,⟨⟨(R u8 Z373 8),Z3739,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1111,(R (R Z5309 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z6660,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2771,(R Z7135 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z643 u5 5),Z4148,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1357,(R (R Z5505 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2241,(R (R Z6779 u4 4) u68 68),Z2241,Z2241⟩,⟨(R u121 Z2981 121),(R Z7312 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z761,Z4963,Z761,Z761⟩,⟨(R u30 Z1521 30),Z5765,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2415,(R (R Z6870 u4 4) u68 68),Z2415,Z2415⟩,⟨Z3239,Z7563,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),Z5151,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z6022 u4 4) u68 68),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2627,(R Z7016 u108 108),Z2627,Z2627⟩⟩,⟨⟨Z482,Z3786,Z482,Z482⟩,⟨(R u21 Z1150 21),(R (R Z5399 u56 56) u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u57 Z2067 57),(R (R Z6725 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2803 u120 120),(R Z7154 u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z675,Z4206,Z675,Z675⟩,⟨(R u91 Z1391 91),(R (R Z5604 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3076,(R Z7374 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z784,Z5029,Z784,Z784⟩,⟨(R u91 Z1596 91),Z5797,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,⟨Z3268,(R Z7668 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3613,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1016,Z5176,Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z6168,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2661,(R Z7045 u104 104),Z2661,Z2661⟩⟩,⟨⟨Z511,Z3833,Z511,Z511⟩,⟨(R Z1197 u85 85),Z5443,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2140,(R (R Z6743 u4 4) u68 68),Z2140,Z2140⟩,⟨(R Z2857 u120 120),Z7200,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u30 Z691 30),Z4554,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1429 91),Z5661,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,(R (R Z6828 u4 4) u68 68),Z2348,Z2348⟩,⟨(R u121 Z3138 121),(R Z7451 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z822,Z5081,Z822,Z822⟩,⟨Z1652,(R (R Z5865 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2458,Z6912,Z2458,Z2458⟩,⟨Z3302,(R Z7754 u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3665,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5210,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1911 37),Z6578,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2696 u120 120),(R Z7087 u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z584,Z3881,Z584,Z584⟩,⟨(R (R Z1251 u72 72) u120 120),Z5470,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),(R (R Z6761 u4 4) u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7266 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R u30 Z1505 30),Z5705,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2378,(R (R Z6854 u4 4) u68 68),Z2378,Z2378⟩,⟨Z3187,Z7478,Z3187,Z3187⟩⟩,⟨⟨Z898,Z5100,Z898,Z898⟩,⟨Z1737,(R (R Z5968 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2541,(R Z6938 u104 104),Z2541,Z2541⟩,⟨Z3372,Z7787,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41413 ok41413)
