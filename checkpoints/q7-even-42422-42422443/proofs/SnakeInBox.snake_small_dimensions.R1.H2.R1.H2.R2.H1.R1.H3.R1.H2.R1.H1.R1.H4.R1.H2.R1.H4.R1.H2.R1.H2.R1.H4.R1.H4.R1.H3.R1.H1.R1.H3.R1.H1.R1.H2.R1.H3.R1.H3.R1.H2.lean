import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9298185943824139583560) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454243881)) (node (node (lf 113260302033030) (lf 3293511) (lf 113260302033030) (lf 113260302033030)) (node (lf 1433647) (lf 954846691403137048) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (lf 110620845065368920025317422)) (node (node (lf 88520954929301) (lf 3539327) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 900805694897848348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 87971265249306) (lf 14832853147) (lf 14832853147)) (lf 1040503)) (node (node (lf 122606218076303) (lf 878300894926897196) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389042205) (lf 9150593959243499175976) (lf 8389042205) (lf 8389042205)) (node (lf 70925010280481) (lf 990888681219489840) (lf 70925010280481) (lf 70925010280481)) (lf 141304358887615))) (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 123158389456992) (lf 11745419427) (lf 11745419427)) (node (lf 15570903238) (lf 9298276029010826690656) (lf 15570903238) (lf 15570903238)) (lf 128108608659625)) (node (node (lf 14161207443) (lf 3293533) (lf 14161207443) (lf 14161207443)) (node (lf 1071953480082833550) (lf 8264852999531353325596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134155184283858) (lf 720654011610693646) (lf 134155184283858) (lf 134155184283858)) (lf 62129722695729)) (node (node (lf 10404369013426501148690) (lf 1135014318682636312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 792721499911225376) (lf 68725718556701) (lf 68725718556701)) (lf 1153058410315284712)) (node (node (lf 35736342732825) (lf 1008913530592428078) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 7379508371979579588652) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 1062977062656868420) (lf 15504007331) (lf 15504007331)) (lf 70927023743041))) (node (node (node (lf 122887) (lf 3326251) (lf 122887) (lf 122887)) (node (lf 101716705222821) (lf 1135043458626453624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 12013797408) (lf 1794253) (lf 1794253)) (lf 893035)) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583834161) (lf 9297915703657241051164) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 127552879132686) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056439)) (node (node (lf 51129505521685) (lf 1135014318951071772) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711688377) (lf 6420223629252828135454) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 792723698934480932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816699)) (node (node (lf 864779649745649816) (lf 1116999922052169780) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 8412616116499787612212) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132963) (lf 15838576728) (lf 130307766132963) (lf 130307766132963)) (lf 141304358969569))) (node (node (node (lf 4899282969) (lf 3309887) (lf 4899282969) (lf 4899282969)) (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 2023492) (lf 1695823) (lf 1695823)) (lf 110016824881924623630630988)) (node (node (lf 10268893331) (lf 3375481) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 7379508363183486566428) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 792714902841458708) (lf 48933972287513) (lf 48933972287513)) (lf 8389566549)) (node (node (lf 34636831121435) (lf 878296496611885096) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362559517) (lf 6862999535715749363752) (lf 4362559517) (lf 4362559517)) (node (lf 9371954918371161194702) (lf 1071946878650351652) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527069)) (node (node (lf 55528357437477) (lf 963877535526600768) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 900825486107148352) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 140753327095916) (lf 131407277777123) (lf 131407277777123)) (lf 3260675)))) (node (node (node (node (lf 286727) (lf 3227927) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 1035944475614822484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 1117002666804641864) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642341)) (node (node (lf 270351) (lf 3260747) (lf 270351) (lf 270351)) (node (lf 7449600047) (lf 9150548914451132366872) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 16577839214) (lf 14430134419) (lf 14430134419)) (lf 1144045712696983758)) (node (node (lf 828750302635278484) (lf 878294296514854936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 8412670146501176623132) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 96767358402586) (lf 14698569883) (lf 14698569883)) (lf 2089207)) (node (node (lf 8191075032088930599054) (lf 1026927928967725100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900732827557789724) (lf 1026913081534218280) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 141302345490653) (lf 108857557303364) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099734106302))) (node (node (node (lf 873787397950718084) (lf 3260709) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515783) (lf 1035953271707844708) (lf 15503515783) (lf 15503515783)) (node (lf 630851) (lf 1117019159479058534) (lf 630851) (lf 630851)) (lf 136904835899593)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 9297870667660967264284) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 96766553096206) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 111225898279995991999184944)) (node (node (lf 981871590655615122) (lf 878297595318222876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 9298185919634883772444) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726917660) (lf 1062937480237973536) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 1153058410315186360)) (node (node (lf 53330676293657) (lf 1116999921649516590) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 13288276038) (lf 59930162520101) (lf 59930162520101)) (lf 70926889590849))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173604) (lf 6641530511643681980440) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925327) (lf 12013830180) (lf 1925327) (lf 1925327)) (lf 16846266603)) (node (node (lf 117110136348821) (lf 3342701) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 7822194192156302082076) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348821) (lf 990869989521817614) (lf 53332287348821) (lf 53332287348821)) (lf 2056403)) (node (node (lf 10805813403) (lf 878300893987373086) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 783713204097630238) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 90165859614756) (lf 53332690001951) (lf 53332690001951)) (lf 2072701)) (node (node (lf 1008911880453062808) (lf 900827140340645946) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695649) (lf 7822320309438543102010) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132901) (lf 127558113624156) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809))) (node (node (node (lf 11544002692) (lf 3522881) (lf 11544002692) (lf 11544002692)) (node (lf 368677) (lf 9371783742546483036184) (lf 368677) (lf 368677)) (node (lf 7449862223) (lf 135805658841156) (lf 7449862223) (lf 7449862223)) (lf 139104127590573)) (node (node (lf 10671546515) (lf 3473785) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 8264979100320919928860) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 81369766592532) (lf 66526963769369) (lf 66526963769369)) (lf 7852433461)) (node (node (lf 86440483642843358226989070) (lf 878307491728326696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389091381) (lf 8264979106917989695528) (lf 8389091381) (lf 8389091381)) (node (lf 9371954918370892693662) (lf 1062946276330995760) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153060609606910172)) (node (node (lf 88253503491431971867082756) (lf 107215269527616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 1135012667536048192) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1062977062656868440) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 9298167936022699835476) (lf 7047028807) (lf 7047028807)) (lf 66527500738601)) (node (node (lf 1204243) (lf 3293523) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 1134990677303492632) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076869) (lf 135805658841176) (lf 51133264076869) (lf 51133264076869)) (lf 1144045712428351662)) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 9371900838335818137628) (lf 1466519) (lf 1466519)) (node (lf 53332555817045) (lf 120956614574106) (lf 53332555817045) (lf 53332555817045)) (lf 70926621024345)) (node (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 1116985074618597416) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 14764703812) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401))) (node (node (node (lf 565253) (lf 3408169) (lf 565253) (lf 565253)) (node (lf 57727649128485) (lf 1144039662764933220) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 12013699092) (lf 745551) (lf 745551)) (lf 1117020816129425608)) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 6862945485923151052828) (lf 4362477615) (lf 4362477615)) (node (lf 52232775721031) (lf 9530015758) (lf 52232775721031) (lf 52232775721031)) (lf 1007733)) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 9298194926834138529820) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 122056528871456) (lf 139103322218709) (lf 139103322218709)) (lf 8389615675)) (node (node (lf 106113677910173) (lf 878307492533633076) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 9298059827641410191404) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 129755660517446) (lf 57731139018789) (lf 57731139018789)) (lf 70926621089889))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432255142) (lf 6641602569237720039448) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1053962173398220994) (lf 135801497747504) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1941613)) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961004) (lf 8264925057125391384604) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348809) (lf 8781695092272004923406) (lf 53332287348809) (lf 53332287348809)) (lf 1728691)) (node (node (lf 10805813397) (lf 954870333990141982) (lf 10805813397) (lf 10805813397)) (node (lf 4228341787) (lf 9298167906335885885470) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 11006574628) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389501021)) (node (node (lf 811043) (lf 1026927929907249210) (lf 811043) (lf 811043)) (node (lf 1153027620231119008) (lf 8265096210403906191418) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1062977070778040484) (lf 127558247841886) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1157564759124410560))) (node (node (node (lf 112161730035844) (lf 3227973) (lf 112161730035844) (lf 112161730035844)) (node (lf 59926672416805) (lf 8265042148516679974936) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 2023512) (lf 16040714439) (lf 16040714439)) (lf 1135037413930401964)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 9150422815860589019164) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 9932832788) (lf 6376104027) (lf 6376104027)) (lf 16712114357)) (node (node (lf 122606352326811) (lf 1008913530189774888) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362510381) (lf 9297996775047603634216) (lf 4362510381) (lf 4362510381)) (node (lf 70925010329693) (lf 8781541988576371720240) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 88255274414894044227608580) (lf 954873085252239432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115943859833552900) (lf 8265105225299742343240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9076870067985174806694) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 7047159881) (lf 9150593984532266614870) (lf 7047159881) (lf 7047159881)) (lf 62129453998121)) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 131403384938639) (lf 6420178592157042720796) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 5903651735997144842254) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946225)) (node (node (lf 10404224882845128286226) (lf 1008913529116033048) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 8412724189696705167388) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 130852219371546) (lf 68725987057749) (lf 68725987057749)) (lf 113643491687329514818043960)) (node (node (lf 53328528793625) (lf 878307492130979886) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 140752589652128) (lf 15972810820) (lf 140752589652128) (lf 140752589652128)) (lf 70927023808625))) (node (node (node (lf 1220741) (lf 3195179) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 1144040762276560998) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876635) (lf 135800021352474) (lf 876635) (lf 876635)) (lf 1117020816129196200)) (node (node (lf 83418980840616371656237060) (lf 3359079) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703085) (lf 8412471988117571960860) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 108861181181966) (lf 122609976631495) (lf 122609976631495)) (lf 2056437)) (node (node (lf 1946378261) (lf 1026927927893983260) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 1144000075715706908) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 140748226822176) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980599003)) (node (node (lf 106113677893785) (lf 1008913530995081268) (lf 106113677893785) (lf 106113677893785)) (node (lf 8657575985) (lf 9371846805035894243374) (lf 8657575985) (lf 8657575985)) (node (lf 107598678076773038304280644) (lf 8707854103567829532742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 116061638510497148122693696))) (node (node (node (lf 2751668231) (lf 3178813) (lf 2751668231) (lf 2751668231)) (node (lf 1342130966160048162) (lf 7822194189957278826520) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7315628109) (lf 135802974158916) (lf 7315628109) (lf 7315628109)) (lf 62129722662957)) (node (node (lf 2080579607) (lf 3539313) (lf 2080579607) (lf 2080579607)) (node (lf 483379) (lf 9297942725255005323292) (lf 483379) (lf 483379)) (node (lf 48934106505241) (lf 738671707312914452) (lf 48934106505241) (lf 48934106505241)) (lf 8121131109)) (node (node (lf 990879889489084564) (lf 107212987826206) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078618) (lf 7084324435803647606824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 129753378816036) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180253)) (node (node (lf 1017911383462019235) (lf 1135014320964337722) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 129757942218856) (lf 1892455) (lf 1892455)) (lf 1157563659344150720))) (node (node (node (lf 5301985295) (lf 3162439) (lf 5301985295) (lf 5301985295)) (node (lf 130304007577765) (lf 9371846792941266337816) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 16577708126) (lf 16040714383) (lf 16040714383)) (lf 62129856897103)) (node (node (lf 48930482233365) (lf 3383707) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296319124) (lf 7822320292945868685340) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 129752305074196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16443547861)) (node (node (lf 122606352326799) (lf 1116999921246863400) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389140525) (lf 9150485872852442087464) (lf 8389140525) (lf 8389140525)) (node (lf 70925010329633) (lf 127555160834096) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634616894)) (node (node (lf 99517413531813) (lf 1035937878545055816) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 9371954905720602493000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273498697) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 9371972920119112007752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500755017)) (node (node (lf 113261375774854) (lf 3162443) (lf 113261375774854) (lf 113261375774854)) (node (lf 3288719375) (lf 9298113859841822457880) (lf 3288719375) (lf 3288719375)) (node (lf 14698586323) (lf 15838666860) (lf 14698586323) (lf 14698586323)) (lf 110621361578709332567638062)) (node (node (lf 101715631349909) (lf 3211649) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 9298059818845317169180) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 720660608680460314) (lf 14967070931) (lf 14967070931)) (lf 974951)) (node (node (lf 122606218043535) (lf 837764093187670060) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658630516849915559964) (lf 9298167911833444024360) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 12987084341976450695256) (lf 8781695110963702595632) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 141304358756543))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 15570903238) (lf 1035953266137808996) (lf 15570903238) (lf 15570903238)) (lf 136904835915977)) (node (node (lf 14161240211) (lf 3342685) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410574) (lf 8412426952121298173980) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120960574963860) (lf 6493992582353198022670) (lf 120960574963860) (lf 120960574963860)) (lf 70926084186161)) (node (node (lf 102815008792731) (lf 1144021517937393688) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715726983244) (lf 96767761055776) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9445854497302812360888)) (node (node (lf 4362346525) (lf 1026927929101942830) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 7822230229749414133804) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 1071984262045827140) (lf 15772442787) (lf 15772442787)) (lf 70927023611969))) (node (node (node (lf 188423) (lf 3359023) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 1144050657881211000) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925325) (lf 16577200160) (lf 1925325) (lf 1925325)) (lf 909419)) (node (node (lf 117108525703317) (lf 3244397) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191848) (lf 6641602571436743295004) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108003719927611542) (lf 129751902421006) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023651)) (node (node (lf 6241394717) (lf 1144021518205829148) (lf 6241394717) (lf 6241394717)) (node (lf 12416524441) (lf 756691606333358110) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 96768029491236) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16846250171)) (node (node (lf 1008894837821505688) (lf 1135014320561684532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 9298059832039456702516) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425509) (lf 15972810840) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969537))) (node (node (node (lf 9740205152083657146372) (lf 3350935) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 3288703013) (lf 9150395792063801491480) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 12013207620) (lf 6375989319) (lf 6375989319)) (lf 110016382146554406048989228)) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 7084387479601361141788) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 96766955749396) (lf 66526426865689) (lf 66526426865689)) (lf 8389566517)) (node (node (lf 52229017165851) (lf 878297596123529256) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389140539) (lf 7379508369780556333096) (lf 8389140539) (lf 8389140539)) (node (lf 8265145767599913156766) (lf 11811717168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513900345131228)) (node (node (lf 29139809902597) (lf 1008913531800387648) (lf 29139809902597) (lf 29139809902597)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 140753461313646) (lf 131407277777095) (lf 131407277777095)) (lf 3293443)))) (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 116561319690324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 1144024264971518024) (lf 57729259987013) (lf 57729259987013)) (lf 62129454227529)) (node (node (lf 401423) (lf 3293515) (lf 401423) (lf 401423)) (node (lf 7449468943) (lf 9150593950447406153752) (lf 7449468943) (lf 7449468943)) (node (lf 8043744303020015894674) (lf 17181892736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144045712696983726)) (node (node (lf 101165338640532) (lf 878297595049787416) (lf 101165338640532) (lf 101165338640532)) (node (lf 2023609) (lf 954848890426392604) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 10335322138) (lf 16846119067) (lf 16846119067)) (lf 2023655)) (node (node (lf 8191210140627843104918) (lf 1035935128222482476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658900736126092673052) (lf 9150611973642008690728) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 123710025212065) (lf 1044943972181000260) (lf 123710025212065) (lf 123710025212065)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 125357412712548) (lf 1384489) (lf 1384489)) (node (lf 745549) (lf 12013649934) (lf 745549) (lf 745549)) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 3342687) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 9371657643955939688476) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283796) (lf 792711605648752654) (lf 134155184283796) (lf 134155184283796)) (lf 13577312605488510992432)) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 9371972895929856196636) (lf 4362543145) (lf 4362543145)) (node (lf 105181121517887267174711324) (lf 108862389141536) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 2056315)) (node (node (lf 6510092321) (lf 1135014320159031342) (lf 6510092321) (lf 6510092321)) (node (lf 12819325087) (lf 8264979109117012951084) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 120959567364166) (lf 55531981545509) (lf 55531981545509)) (lf 70926889525345))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 8560118009301034123428) (lf 7379400274593406222360) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794243) (lf 11006828580) (lf 1794243) (lf 1794243)) (lf 16040943843)) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 8264916049926136627228) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106603593) (lf 999877188910776334) (lf 48934106603593) (lf 48934106603593)) (lf 2056371)) (node (node (lf 121506840682651) (lf 878304192522305566) (lf 121506840682651) (lf 121506840682651)) (node (lf 516155) (lf 8412616104405159706654) (lf 516155) (lf 516155)) (node (lf 69825498701855) (lf 990882084149559332) (lf 69825498701855) (lf 69825498701855)) (lf 70926889492573)) (node (node (lf 1335331) (lf 954870335869190202) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 8412616119798322495546) (lf 141300197630113) (lf 141300197630113)) (node (lf 134705812644005) (lf 129757136912476) (lf 134705812644005) (lf 134705812644005)) (lf 141304224555201))) (node (node (node (lf 13691486340) (lf 3547567) (lf 13691486340) (lf 13691486340)) (node (lf 7315234853) (lf 7379562404179991855128) (lf 7315234853) (lf 7315234853)) (node (lf 6375989263) (lf 13289021510) (lf 6375989263) (lf 6375989263)) (lf 1135037413930598604)) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (node (lf 7852171285) (lf 8412553052910864777244) (lf 7852171285) (lf 7852171285)) (node (lf 66526426767385) (lf 1044916484390289428) (lf 66526426767385) (lf 66526426767385)) (lf 16980582645)) (node (node (lf 86441664369572614550798350) (lf 900827139132686376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 3959791645) (lf 8412553059507934543912) (lf 3959791645) (lf 3959791645)) (node (lf 9371950412022486253726) (lf 1071953475719954480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1139548161054703836)) (node (node (lf 88255274414894044227608610) (lf 1116999922857476160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 8412670170690432434248) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266394310) (lf 9445732885811436437596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 1008923977362178134) (lf 3154452519) (lf 3154452519)) (node (lf 57730333745221) (lf 9298185950421209350228) (lf 57730333745221) (lf 57730333745221)) (lf 57731139051561)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155279) (lf 1143997876692451352) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076821) (lf 1112519964609069148) (lf 51133264076821) (lf 51133264076821)) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 900827138058944536) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 8265105201110486532124) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 122056126218266) (lf 68725718605909) (lf 68725718605909)) (lf 113643749955258445950943320)) (node (node (lf 1318945) (lf 1144021519279570988) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 1134999473396514856) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095008) (lf 14898937924) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841393))) (node (node (node (lf 2483200005) (lf 3424553) (lf 2483200005) (lf 2483200005)) (node (lf 3825541157) (lf 126456924340326) (lf 3825541157) (lf 3825541157)) (node (lf 876623) (lf 16577101844) (lf 876623) (lf 876623)) (lf 1117020816129425576)) (node (node (lf 83418980840616371656237074) (lf 3391845) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446959) (lf 7379454319987958022172) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 1044913185855406094) (lf 52232641372183) (lf 52232641372183)) (lf 958563)) (node (node (lf 18143888236565) (lf 954870333855924252) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 9371981903129110954012) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 127554087092256) (lf 123709890928797) (lf 123709890928797)) (lf 8523833403)) (node (node (lf 123705863954589) (lf 900827139937992756) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 9371846803936382615596) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 130855172161606) (lf 64328745918501) (lf 64328745918501)) (lf 70926621089857))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432255140) (lf 6862963498122637312024) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679437) (lf 12013928496) (lf 1679437) (lf 1679437)) (lf 68727060930667)) (node (node (lf 7822230220957683957892) (lf 3441009) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105564995961000) (lf 8412499009715336232988) (lf 105564995961000) (lf 105564995961000)) (node (lf 66526963769431) (lf 8781713106670514438158) (lf 66526963769431) (lf 66526963769431)) (lf 9224480056518695862450)) (node (node (lf 121506840682645) (lf 1008913529518686238) (lf 121506840682645) (lf 121506840682645)) (node (lf 8254873627) (lf 9298275992726942973982) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862871) (lf 120957285662756) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658419804)) (node (node (lf 11208532131) (lf 1035935129162006586) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231053472) (lf 954865383100809274) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099005867797004452) (lf 129757271130206) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171569856))) (node (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 8412616101106624823320) (lf 7315267629) (lf 7315267629)) (node (lf 13893165199) (lf 14765416540) (lf 13893165199) (lf 13893165199)) (lf 1135037413527748780)) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (node (lf 134702322458773) (lf 9297996768450533867548) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869851) (lf 120956211920916) (lf 6241869851) (lf 6241869851)) (lf 16980549861)) (node (node (lf 88521357582479) (lf 1026927928699289640) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362510365) (lf 8412616109902717845544) (lf 4362510365) (lf 4362510365)) (node (lf 53332690051105) (lf 11811881008) (lf 53332690051105) (lf 53332690051105)) (lf 70927023726655)) (node (node (lf 99517145063587) (lf 963880284506996808) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3227913)))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 15570903238) (lf 9298167937122211463254) (lf 15570903238) (lf 15570903238)) (lf 66527500509225)) (node (node (lf 10403094675) (lf 3178845) (lf 10403094675) (lf 10403094675)) (node (lf 131404458745999) (lf 6862900449926877265948) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 84671925010446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926084202601)) (node (node (lf 10404368998033204142098) (lf 1035935126880305176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 8486511165991677591580) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 140747824168986) (lf 53332555767837) (lf 53332555767837)) (lf 113643749955258445145505848)) (node (node (lf 4362346527) (lf 900827139535339566) (lf 4362346527) (lf 4362346527)) (node (lf 8523341883) (lf 7822203208151649861676) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 17180917828) (lf 6913040483) (lf 6913040483)) (lf 70927023808609))) (node (node (node (lf 1351813) (lf 3244331) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 136352529055856) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175328519692063703106) (lf 12013748250) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 1117020815994978472)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477609) (lf 8486258964412544385052) (lf 4362477609) (lf 4362477609)) (node (lf 122609976631447) (lf 9530179598) (lf 122609976631447) (lf 122609976631447)) (lf 2007267)) (node (node (lf 51129237069845) (lf 1035935127148740636) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 999887084515426336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980598971)) (node (node (lf 123705863938201) (lf 1026927929504596020) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575969) (lf 7084387492795500675124) (lf 8657575969) (lf 8657575969)) (node (lf 107598678076773038304280612) (lf 14764703832) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002361))) (node (node (node (lf 335897) (lf 3244349) (lf 335897) (lf 335897)) (node (lf 1342130966965370924) (lf 9297933715856727310360) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15906611405) (lf 557107) (lf 15906611405) (lf 15906611405)) (lf 68727060930637)) (node (node (lf 5838675991) (lf 3359091) (lf 5838675991) (lf 5838675991)) (node (lf 1482931) (lf 9371729701549977747484) (lf 1482931) (lf 1482931)) (node (lf 66526426882073) (lf 90169885884436) (lf 66526426882073) (lf 66526426882073)) (lf 8121131093)) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 137451504287898) (lf 9297933724652820332584) (lf 137451504287898) (lf 137451504287898)) (node (lf 140202699612375) (lf 130852890460196) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719085)) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1116994970223247418) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 130857453863016) (lf 61029942616135) (lf 61029942616135)) (lf 3162371))) (node (node (node (lf 9961593105864873598982) (lf 3211591) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 15906250925) (lf 8265096191712208519192) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 15570722920) (lf 5839167571) (lf 5839167571)) (lf 62129856897071)) (node (node (lf 5972893717) (lf 3408255) (lf 5972893717) (lf 5972893717)) (node (lf 1098977826827436180) (lf 8265042150715703230492) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967087323) (lf 130851816718356) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 122608365609119) (lf 1135014319756378152) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389140509) (lf 9298059825442386935848) (lf 8389140509) (lf 8389140509)) (node (lf 70925010313305) (lf 129754184122416) (lf 70925010313305) (lf 70925010313305)) (lf 141304358985967)) (node (node (lf 125905692598437) (lf 109964249923656) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 8486529204579442917448) (lf 127008023060679) (lf 127008023060679)) (lf 57731273498665) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 1035937872975020104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500754985)) (node (node (lf 113261375897743) (lf 3195211) (lf 113261375897743) (lf 113261375897743)) (node (lf 7449485359) (lf 9371900836136794882072) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 16577822828) (lf 14295916691) (lf 14295916691)) (lf 140203773485231)) (node (node (lf 828750302635278484) (lf 878287699444989976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564857) (lf 9371846795140289593372) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 90170288537626) (lf 16846151899) (lf 16846151899)) (lf 974935)) (node (node (lf 122608365592719) (lf 878307491996762156) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900736126495391788) (lf 9371954888128416448552) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 12987084341976450662432) (lf 8781713125362212110384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 140204578824415))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 1135030264486920288) (lf 11745419399) (lf 11745419399)) (node (lf 1900745) (lf 9150621013826612281444) (lf 1900745) (lf 1900745)) (lf 136904835915945)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 711654510547943452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 90169483231246) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926084153393)) (node (node (lf 120407194837147) (lf 878288799225069596) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639465) (lf 8486529180390187106332) (lf 3825639465) (lf 3825639465)) (node (lf 105180088500219139439820828) (lf 792721501253402656) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1153058410315284664)) (node (node (lf 4362346521) (lf 1035935128356700206) (lf 4362346521) (lf 4362346521)) (node (lf 12953575583) (lf 810742498443296812) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 1153049056546455620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590897))) (node (node (node (lf 319495) (lf 3440943) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 1144052856904466556) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695939) (lf 98417297096740) (lf 1695939) (lf 1695939)) (lf 16040960235)) (node (node (lf 99516071190661) (lf 3260781) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 6862963500321660567580) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 130851414065166) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023635)) (node (node (lf 6241361941) (lf 878294296917508126) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 9297915704756752678942) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 8781442902787499622436) (lf 1826911) (lf 1826911)) (lf 16846119099)) (node (node (lf 1008911880453079196) (lf 1144021519816441908) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115288670369) (lf 9371846808334429126708) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307497681061) (lf 17180917848) (lf 130307497681061) (lf 130307497681061)) (lf 141304358772929))) (node (node (node (lf 11611119749) (lf 3375425) (lf 11611119749) (lf 11611119749)) (node (lf 401453) (lf 7379535382582227583000) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 135804450734148) (lf 7449731143) (lf 7449731143)) (lf 110016824881924623630434348)) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 3825639445) (lf 7379535384781250838556) (lf 3825639445) (lf 3825639445)) (node (lf 66526963769417) (lf 792714904183635988) (lf 66526963769417) (lf 66526963769417)) (lf 7852564565)) (node (node (lf 52229017165839) (lf 878300894658461736) (lf 52229017165839) (lf 52229017165839)) (node (lf 3959857197) (lf 7379535391378320605224) (lf 3959857197) (lf 3959857197)) (node (lf 9371954918371161194654) (lf 96762929381424) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153060609606975724)) (node (node (lf 55528894308389) (lf 1026927930309902400) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 9298059838636526469184) (lf 1859779) (lf 1859779)) (node (lf 128108608413863) (lf 1153042459476590680) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 9372062992111659581512) (lf 4899528773) (lf 4899528773)) (lf 62129454227497)) (node (node (lf 3288604687) (lf 3342667) (lf 3288604687) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 9298167903037351002136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 120958292295768) (lf 1744981) (lf 1744981)) (lf 1076488969238724782)) (node (node (lf 101165808427158) (lf 878300893584719896) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564851) (lf 9150539909450900865052) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 108861986488346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023639)) (node (node (lf 8191210140627843104910) (lf 107213927350316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 1035920280788975656) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 1062958370958917700) (lf 141302345490593) (lf 141302345490593)) (lf 9408965512754617893054))) (node (node (node (lf 172037) (lf 3326245) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 1117018065000661092) (lf 2751782949) (lf 2751782949)) (node (lf 876621) (lf 16577052686) (lf 876621) (lf 876621)) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 6346436651858344083484) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 8117360104038119899150) (lf 1761367) (lf 1761367)) (lf 13577380161132323209264)) (node (node (lf 981886983818403986) (lf 878304192388087836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 1035913683719208988) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715324264476) (lf 10738139168) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8523849851)) (node (node (lf 87046201075363972919820312) (lf 1144021519413788718) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 122059079008326) (lf 59930430971973) (lf 59930430971973)) (lf 70926889525313))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915957412) (lf 6641584554839210524696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1925315) (lf 16577232932) (lf 1925315) (lf 1925315)) (lf 16846282987)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544936) (lf 6862972507520915324956) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526426882133) (lf 1152999578523074574) (lf 66526426882133) (lf 66526426882133)) (lf 1859795)) (node (node (lf 10537361557) (lf 878307491057238046) (lf 10537361557) (lf 10537361557)) (node (lf 483355) (lf 9371846796239801221150) (lf 483355) (lf 483355)) (node (lf 69825364418591) (lf 1062939679261229092) (lf 69825364418591) (lf 69825364418591)) (lf 8658067565)) (node (node (lf 303139) (lf 963877535123947578) (lf 303139) (lf 303139)) (node (lf 869299194036617376) (lf 9298059835337991585850) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134706081079461) (lf 130856648556636) (lf 134706081079461) (lf 134706081079461)) (lf 141303956119745))) (node (node (node (lf 13691617412) (lf 3178821) (lf 13691617412) (lf 13691617412)) (node (lf 892973) (lf 7822320290746845429784) (lf 892973) (lf 892973)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (lf 1135037413930598572)) (node (node (lf 10671546503) (lf 3539321) (lf 10671546503) (lf 10671546503)) (node (lf 64324987297813) (lf 8486340029205837201436) (lf 64324987297813) (lf 64324987297813)) (node (lf 103971162662587912732344344) (lf 1062930883168206868) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16712114405)) (node (node (lf 88521357615247) (lf 954870334661230632) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091373) (lf 837761897184313384) (lf 8389091373) (lf 8389091373)) (node (lf 1843297) (lf 1153018270220582960) (lf 1843297) (lf 1843297)) (lf 1153060609204256988)) (node (node (lf 88255274378863047984037892) (lf 1135014321366990912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 9298113886230101524552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266394278) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 5973286981) (lf 1135023662652325972) (lf 5973286981) (lf 5973286981)) (lf 66528037642313)) (node (node (lf 1812111379) (lf 3359063) (lf 1812111379) (lf 1812111379)) (node (lf 131404458762415) (lf 6198817663272125448220) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 1112516666208354398) (lf 48933972254741) (lf 48933972254741)) (lf 62129856946281)) (node (node (lf 50029859659795) (lf 954870333587488792) (lf 50029859659795) (lf 50029859659795)) (node (lf 1564823) (lf 9150548916650155622428) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 127553684439066) (lf 68725718605853) (lf 68725718605853)) (lf 113643749955258445950943288)) (node (node (lf 2214846489) (lf 878300895061114926) (lf 2214846489) (lf 2214846489)) (node (lf 8523358271) (lf 1144006672785473576) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564941984) (lf 15570108484) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841377))) (node (node (node (lf 4630683653) (lf 3457321) (lf 4630683653) (lf 4630683653)) (node (lf 7046766629) (lf 1117019164512288870) (lf 7046766629) (lf 7046766629)) (node (lf 745539) (lf 98416223518740) (lf 745539) (lf 745539)) (lf 1049465172316979368)) (node (node (lf 83418980840614172431630340) (lf 3457381) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583703087) (lf 7822176177757792567324) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038939215151174) (lf 1062927584633323534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 111830139851395718072385586)) (node (node (lf 2214830107) (lf 963877533110681628) (lf 2214830107) (lf 2214830107)) (node (lf 12953526453) (lf 1116978477548830748) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 129753110380576) (lf 139103322218653) (lf 139103322218653)) (lf 17114833147)) (node (node (lf 106113677910169) (lf 954870335466537012) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 9298113870836938735660) (lf 1581121) (lf 1581121)) (node (lf 59930162274341) (lf 140750776959046) (lf 59930162274341) (lf 59930162274341)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 3959808045) (lf 7084324427007554584600) (lf 3959808045) (lf 3959808045)) (node (lf 6241755205) (lf 16577331248) (lf 6241755205) (lf 6241755205)) (lf 68726792478821)) (node (node (lf 7822230220957885309060) (lf 3457393) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995944616) (lf 783712104586002460) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332287348761) (lf 84672327663636) (lf 53332287348761) (lf 53332287348761)) (lf 2007157)) (node (node (lf 14832378013) (lf 1026927928028200990) (lf 14832378013) (lf 14832378013)) (node (lf 104466155454618) (lf 6641602578033813061672) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025162911) (lf 122056797306916) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768237)) (node (node (lf 15235063971) (lf 107214866874426) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 9298113878533520130106) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 130856782774366) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157564759124213952))) (node (node (node (lf 3154370575) (lf 3293509) (lf 3154370575) (lf 3154370575)) (node (lf 7315234853) (lf 9150485864056349065240) (lf 7315234853) (lf 7315234853)) (node (lf 16040845519) (lf 16577691740) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 5972893719) (lf 3416479) (lf 5972893719) (lf 5972893719)) (node (lf 828761849185206420) (lf 9371783744745506291740) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376087579) (lf 122055723565076) (lf 6376087579) (lf 6376087579)) (lf 16980549845)) (node (node (lf 122606352326807) (lf 1035935127954047016) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140533) (lf 8486403086197690269736) (lf 8389140533) (lf 8389140533)) (node (lf 70925010329689) (lf 120958090969136) (lf 70925010329689) (lf 70925010329689)) (lf 69827243663455)) (node (node (lf 99517413499043) (lf 1008916280780783688) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 9371909869724328706120) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243941) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 1144031966183538774) (lf 11342766215) (lf 11342766215)) (node (lf 1646790) (lf 9298185957018279116896) (lf 1646790) (lf 1646790)) (lf 136904835916005)) (node (node (lf 14161191059) (lf 3244381) (lf 14161191059) (lf 14161191059)) (node (lf 855780697969049742) (lf 7822131141761518780444) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785941) (lf 693632413846421518) (lf 121510330785941) (lf 121510330785941)) (lf 70926084202545)) (node (node (lf 10404369013426501156891) (lf 107212585173016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023575) (lf 1008892085954936860) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 999883785980543002) (lf 68725987057693) (lf 68725987057693)) (lf 141303956283625)) (node (node (lf 6509830175) (lf 954870335063883822) (lf 6509830175) (lf 6509830175)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 127550328864836) (lf 15504023779) (lf 15504023779)) (lf 70927023808577))) (node (node (node (lf 11074183301) (lf 3260715) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 138551552344176) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695949) (lf 16577151002) (lf 1695949) (lf 1695949)) (lf 1925227)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 756690506821730332) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 120955809267726) (lf 122609976533143) (lf 122609976533143)) (lf 2007251)) (node (node (lf 6241361947) (lf 107212853608476) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 9372062967922403770396) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 1153009474127724576) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816747)) (node (node (lf 123708011454621) (lf 1035935128759353396) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268019740704) (lf 7379535397975390371892) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 107598382910851810972958756) (lf 14898937944) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304359002337))) (node (node (node (lf 598041) (lf 3277117) (lf 598041) (lf 598041)) (node (lf 1342130966965354530) (lf 7379481339386699038744) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1810637) (lf 1466436) (lf 1810637) (lf 1810637)) (lf 68727060930605)) (node (node (lf 5838725143) (lf 3391859) (lf 5838725143) (lf 5838725143)) (node (lf 1532083) (lf 6862999529118679597084) (lf 1532083) (lf 1532083)) (node (lf 66526963769429) (lf 738671708655091732) (lf 66526963769429) (lf 66526963769429)) (lf 8121131061)) (node (node (lf 18144022454295) (lf 1135014319085289502) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362559541) (lf 6862972514117985091624) (lf 4362559541) (lf 4362559541)) (node (lf 122610245099679) (lf 140748495257636) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719069)) (node (node (lf 29139809902627) (lf 900827140743299136) (lf 29139809902627) (lf 29139809902627)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 108203214782563847118798886) (lf 140753058660456) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195139))) (node (node (node (lf 113811198697607) (lf 3227975) (lf 113811198697607) (lf 113811198697607)) (node (lf 15906218149) (lf 8412670144302153367576) (lf 15906218149) (lf 15906218149)) (node (lf 5839151123) (lf 16577790056) (lf 5839151123) (lf 5839151123)) (lf 69826572574767)) (node (node (lf 5972959257) (lf 3441023) (lf 5972959257) (lf 5972959257)) (node (lf 466983) (lf 8412616103305648078876) (lf 466983) (lf 466983)) (node (lf 14832853203) (lf 140747421515796) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 87421577519247) (lf 1144021519011135528) (lf 87421577519247) (lf 87421577519247)) (node (lf 3557138461) (lf 9371846801737359360040) (lf 3557138461) (lf 3557138461)) (node (lf 53332555800609) (lf 130853695766576) (lf 53332555800609) (lf 53332555800609)) (lf 141304358985951)) (node (node (lf 125906229469349) (lf 1117002671837872200) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 1026930673720262728) (lf 127007083520135) (lf 127007083520135)) (lf 66528037642343) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 1026937276360065108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (lf 57731273269289)) (node (node (lf 927837191354310790) (lf 3244363) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7449468967) (lf 8265105198911463276568) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 15973376110) (lf 14698602707) (lf 14698602707)) (lf 140203773452463)) (node (node (lf 87971199107220) (lf 878288798956634136) (lf 87971199107220) (lf 87971199107220)) (node (lf 1515687) (lf 8265096193911231774748) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 792718201376342042) (lf 14967070875) (lf 14967070875)) (lf 2040055)) (node (node (lf 7010483411371519295630) (lf 900827139401121836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11658900736126495326236) (lf 8486529186987256873000) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 12987084341976316444704) (lf 13288128580) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 9445881521099734106334))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1144037463741677664) (lf 15503581351) (lf 15503581351)) (node (lf 647245) (lf 1117018059967430756) (lf 647245) (lf 647245)) (lf 128108608430249)) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 1071961176664227982) (lf 9150296715071022415900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497172) (lf 792711604306575374) (lf 134154714497172) (lf 134154714497172)) (lf 13577380161132323242088)) (node (node (lf 837756402579759250) (lf 878294296783290396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 9150611967044938924060) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983196) (lf 10737975328) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1121531563521933496)) (node (node (lf 6509830169) (lf 107214061568046) (lf 6509830169) (lf 6509830169)) (node (lf 17114341567) (lf 9150395803058917769260) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1153051255569743940) (lf 1876069) (lf 1876069)) (lf 70926889590881))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 6346382606463792283672) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794255) (lf 11006271524) (lf 1794255) (lf 1794255)) (lf 15906726115)) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 7084324429206577840156) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 140747018862606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056419)) (node (node (lf 88521223397525) (lf 878297595452440606) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 11006410788) (lf 69825498701911) (lf 69825498701911)) (lf 9372081034554964132026)) (node (node (lf 1008911880453079192) (lf 878307492936286266) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695665) (lf 9298023806540972556346) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081112293) (lf 122060555403356) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841))) (node (node (node (lf 13758734493) (lf 3440961) (lf 13758734493) (lf 13758734493)) (node (lf 7315267629) (lf 837753101091291160) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 135805256138820) (lf 5302181903) (lf 5302181903)) (lf 110016824868412175078228012)) (node (node (lf 14429659287) (lf 3449251) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 7822257242551085383708) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287234073) (lf 9932668948) (lf 53332287234073) (lf 53332287234073)) (lf 7852564533)) (node (node (lf 52228882915343) (lf 878304193193394216) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857181) (lf 7822257249148155150376) (lf 3959857181) (lf 3959857181)) (node (lf 9371954918371161129118) (lf 1044931877553078320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153060609606975708)) (node (node (lf 55528894341157) (lf 1035935129564659776) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 9371846814931498893376) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1153043558988234840) (lf 131407143526599) (lf 131407143526599)) (lf 3326211)))) (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 9372081006510169096264) (lf 5973286983) (lf 5973286983)) (lf 66527500738633)) (node (node (lf 401441) (lf 3277139) (lf 401441) (lf 401441)) (node (lf 97318524477583) (lf 1116976278525575192) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 135804584968280) (lf 46734814781461) (lf 46734814781461)) (lf 1144045712696787118)) (node (node (lf 101165808427156) (lf 878304192119652376) (lf 101165808427156) (lf 101165808427156)) (node (lf 1466535) (lf 9298113862040845713436) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 10335485978) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 8191210140627843072142) (lf 1116999921515298860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 9150620980841263448104) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 720964) (lf 141302345474209) (lf 141302345474209)) (lf 2105473))) (node (node (node (lf 303109) (lf 3375401) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 1135032463510175844) (lf 3288670245) (lf 3288670245)) (node (lf 647235) (lf 1112510063769780238) (lf 647235) (lf 647235)) (lf 136904835670185)) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 6420223628153316507676) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721043) (lf 8781442890692871716878) (lf 52232775721043) (lf 52232775721043)) (lf 13577380161132188991536)) (node (node (lf 981886983952621714) (lf 878307490923020316) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 9150620974244193681436) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 120957017227296) (lf 139103322218715) (lf 139103322218715)) (lf 8389615707)) (node (node (lf 88521357631641) (lf 878304193998700596) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971941) (lf 127556637229126) (lf 59930430971941) (lf 59930430971941)) (lf 70926889394241))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 7822176175558769311768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925339) (lf 98418102403120) (lf 1925339) (lf 1925339)) (lf 1126030764565946594)) (node (node (lf 7822230220957885309074) (lf 3309935) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318457409704) (lf 7822203199355556839452) (lf 97318457409704) (lf 97318457409704)) (node (lf 48934106603545) (lf 9445723835731228196878) (lf 48934106603545) (lf 48934106603545)) (lf 1859763)) (node (node (lf 14832345243) (lf 900827138461597726) (lf 14832345243) (lf 14832345243)) (node (lf 1007675) (lf 9298113863140357341214) (lf 1007675) (lf 1007675)) (node (lf 105784551419033653416149022) (lf 108862657576996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658067549)) (node (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 9371846811632964010042) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008067021611234) (lf 140752253354076) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564759124410592))) (node (node (node (lf 13691617436) (lf 3195205) (lf 13691617436) (lf 13691617436)) (node (lf 3288703013) (lf 7896107267041817853976) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 1466456) (lf 14966972615) (lf 14966972615)) (lf 1067481769849749676)) (node (node (lf 14429708439) (lf 3187075) (lf 14429708439) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 837755300114546716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 108861583835156) (lf 1794139) (lf 1794139)) (lf 16712114389)) (node (node (lf 105014166282395) (lf 963877533915988008) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389091357) (lf 9150422822457658785832) (lf 8389091357) (lf 8389091357)) (node (lf 53332690051161) (lf 108863462883376) (lf 53332690051161) (lf 53332690051161)) (lf 2089087)) (node (node (lf 88255274414894044026257412) (lf 1144021520621748288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076843046387410583718) (lf 3178761)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 117660831318102) (lf 6912598055) (lf 6912598055)) (node (lf 7047028805) (lf 9298276022413756923988) (lf 7047028805) (lf 7047028805)) (lf 66528037642281)) (node (node (lf 5570207763) (lf 3211609) (lf 5570207763) (lf 5570207763)) (node (lf 131403519221903) (lf 6346391615862070296604) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995510293) (lf 81373390077966) (lf 51132995510293) (lf 51132995510293)) (lf 70926084202605)) (node (node (lf 50031738707987) (lf 963877532842246168) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023615) (lf 9371909845535072895004) (lf 2023615) (lf 2023615)) (node (lf 53332555767885) (lf 129752707727386) (lf 53332555767885) (lf 53332555767885)) (lf 113643749955258445950812216)) (node (node (lf 35736342749209) (lf 878304193596047406) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341807) (lf 9298275998224501112872) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668512) (lf 15838576708) (lf 140752589668512) (lf 140752589668512)) (lf 70927023841345))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 7046832169) (lf 1135033563021803622) (lf 7046832169) (lf 7046832169)) (node (lf 876611) (lf 990890334245060628) (lf 876611) (lf 876611)) (lf 9150634525732254580904)) (node (node (lf 83418980840616371454885892) (lf 3539301) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 8264898035527627112476) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 1071934784022282254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023669)) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 1134992876326748188) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 130852622024736) (lf 139103053717661) (lf 139103053717661)) (lf 16980599019)) (node (node (lf 123708011454623) (lf 963877534721294388) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362477601) (lf 9298185928430976794668) (lf 4362477601) (lf 4362477601)) (node (lf 64328208785445) (lf 1153030364848652358) (lf 64328208785445) (lf 64328208785445)) (lf 70926084087873))) (node (node (node (lf 335879) (lf 3522871) (lf 335879) (lf 335879)) (node (lf 1342104577880981538) (lf 7379472332187444281368) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7315497029) (lf 1112510066051481648) (lf 7315497029) (lf 7315497029)) (lf 68727060930661)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 434227) (lf 9150368772665060474908) (lf 434227) (lf 434227)) (node (lf 66526426882121) (lf 87970862596116) (lf 66526426882121) (lf 66526426882121)) (lf 8389599349)) (node (node (lf 14832345237) (lf 1035935127282958366) (lf 14832345237) (lf 14832345237)) (node (lf 137451705688242) (lf 6862963506918730334248) (lf 137451705688242) (lf 137451705688242)) (node (lf 123710025097375) (lf 127554355527716) (lf 123710025097375) (lf 123710025097375)) (lf 141304224768221)) (node (node (lf 15235080355) (lf 1116999922454822970) (lf 15235080355) (lf 15235080355)) (node (lf 1153027619828400288) (lf 1008908578629353530) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099008067021611172) (lf 140752387571806) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1157564758855778496))) (node (node (node (lf 5301854223) (lf 3342661) (lf 5301854223) (lf 5301854223)) (node (lf 11879686309) (lf 9298059816646293913624) (lf 11879686309) (lf 11879686309)) (node (lf 14966972559) (lf 14899634270) (lf 14966972559) (lf 14966972559)) (lf 69826572574823)) (node (node (lf 2214797333) (lf 3359103) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296319140) (lf 9298023790048298139676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255135771) (lf 127553281785876) (lf 8255135771) (lf 8255135771)) (lf 16980549813)) (node (node (lf 105014166282383) (lf 107213658914856) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362444829) (lf 900812291967615016) (lf 4362444829) (lf 4362444829)) (node (lf 53332690018337) (lf 122057602613296) (lf 53332690018337) (lf 53332690018337)) (lf 115457138711704186634747966)) (node (node (lf 125906229436579) (lf 1026930679290298440) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 9150593976835685220424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755045) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3178785) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 15570903238) (lf 9298194964217533874272) (lf 15570903238) (lf 15570903238)) (lf 128108608659657)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410598) (lf 7895918118056491204636) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134705007206549) (lf 87970459942926) (lf 134705007206549) (lf 134705007206549)) (lf 70926084186217)) (node (node (lf 10404369013426366930962) (lf 1116999920173121560) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 9150593952646429409308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556749) (lf 90170691190816) (lf 68725718556749) (lf 68725718556749)) (lf 141303956185273)) (node (node (lf 53330676293663) (lf 963877534318641198) (lf 53330676293663) (lf 53330676293663)) (node (lf 96114251527134608856825886) (lf 7084360466799689891884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772475619) (lf 1062970465587003460) (lf 15772475619) (lf 15772475619)) (lf 70927023743073))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 139651063988336) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679555) (lf 1112511164086730778) (lf 1679555) (lf 1679555)) (lf 7449976939)) (node (node (lf 86321931657349) (lf 3178861) (lf 86321931657349) (lf 86321931657349)) (node (lf 7583703081) (lf 9150341751067296202780) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951430) (lf 122055320911886) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2007219)) (node (node (lf 2214830101) (lf 1116999920441557020) (lf 2214830101) (lf 2214830101)) (node (lf 12953526425) (lf 9372080982320913285148) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 8781713116566119088160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114816731)) (node (node (lf 123708011454617) (lf 107214464221236) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 7822320306140008218676) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304034852) (lf 15570108504) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304359002305))) (node (node (node (lf 598057) (lf 3309885) (lf 598057) (lf 598057)) (node (lf 1342130966965370914) (lf 7379508360984463310872) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1941709) (lf 974916) (lf 1941709) (lf 1941709)) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 7084360458003596869660) (lf 1466531) (lf 1466531)) (node (lf 53332287332377) (lf 8781388850795878055956) (lf 53332287332377) (lf 53332287332377)) (lf 8389566565)) (node (node (lf 18144022454287) (lf 1144021518340046878) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362559533) (lf 7379481348182792060968) (lf 4362559533) (lf 4362559533)) (node (lf 140202699579551) (lf 1062939679261392932) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 8412616123096857378880) (lf 680003) (lf 680003)) (node (lf 108203214755541699262988326) (lf 130857722298476) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227907))) (node (node (node (lf 95668115988614) (lf 3260743) (lf 95668115988614) (lf 95668115988614)) (node (lf 129754184655012) (lf 8486457120597125791768) (lf 129754184655012) (lf 129754184655012)) (node (lf 102157552558725185994768402) (lf 15838576691) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 69826438291503)) (node (node (lf 84628054252200188107210772) (lf 3473791) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 319511) (lf 8486403079600620503068) (lf 319511) (lf 319511)) (node (lf 16846135515) (lf 990873288056700948) (lf 16846135515) (lf 16846135515)) (lf 991351)) (node (node (lf 105014032031887) (lf 878297596391964716) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389042221) (lf 9298113868637915480104) (lf 8389042221) (lf 8389042221)) (node (lf 70925010313249) (lf 140749300564016) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887647)) (node (node (lf 99517413499013) (lf 1135017070347386952) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 9150611991234194735176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129454243913) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p29201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e474b4f1b9dc21194233846308c21d2422e8f1b0e923b842318f2b1e5b023c6984f2b88ba11942308e931e53023c69b4e63806a10bc21380f7081a398a78dcc2d197e331427d8f1a9e471dfc7914f278afa1492792c02108a13c8e3ea87cf06820f340c2829b0ace113c3474e939dae060c74947f18fe21ffe47887fe9e430c541e64e4d81c6393274ac70d1d29200646f88009e3f204478ec8ef10d93b8677082a91e263be4772c45d02aa3b947654ea589f63a92411c86310453c6e76b877f0a723a542b04f199e2e1142749c4fb0b121dfc29c85610e1a3a4a78bc64d0c961b4a78ac1791d813c4e6d887511b553c4676c834d1e1f20f440b811c9e1b3aec18f871f0fb1224e6d984691b59202e40588929e1702540574ee19dc2022c65c4ec18b1a3b02784c6bb0d8e1daa783c77f0d1d3c163ea85670fae1ce4781c6eb0ed53bf639d83569de30f943694eeb869a0e1a770c4611dc23bbc695813f02863bc2770cee11df23bf4781815b02da3baa781c4610102007400a8d0d1ddb0524776806a9dfb3b840888efd08c202141408ee10866109c77d8db09e030cfc1e64eff869a3b641c3883711de216277ec15b1dd53bee33288bf11de20dc76c4ef9811e34aa77bc33d079d3b662198ed89deb0ec414f4ef39c5e22fa777ceef02da343409e81391de336ac7228cee9ddf04c476d80811b56007400a813d00d63434776c44102513a5e2188e969dd710cc21884271b623434774c665117e23bc4088ee7869a0472772c06f007609fa771cd2b026a3432770c2731b613b7e466885c9dbb1dfc27d845d02ae162429d8561093a130a76dcecb002a020276cc34d04b53b5e27d877f0b12159a76ac58b08ba055427d85670a7614fc3c28ed38dea1d92768c1430a513b3e04d8ecd8a0e04a2765c45d02aa01aa764c2730cc93b1e220843d1d8b1c3438485609d87178c3464817919a205a760c77f0acd3afe221843d0bc61a2275ec8c711413aee1e183c9063d3ae621f8eb785c20b7c0144eb59d6a373c2b78dd69d6b15d42bd8dc69d67005c758c45f00e13abe0b98177063d3ab610a8dec918f22a44634569868604322b2c569088e1592755c0eb098139be38483ad1cdd1e2e384878a9d531cb438087930cfa1dda753c2db01820ce417c435585ba0d520c8c309060a0642752c58b0a7d2236446843a86ab0eac1aa47258e0e1c9271ec7071c793a061d383ce8fe7237c3f947298e0e1ca247bce8111ed38563838e149d470d1c70a418786120c140c34ea190ca3a7e47c88f69d3b1c1c1a287229d3713d40b3811a9d3306f41e94e97812a046a437c8f110dd38f63178e3c9d2b03bc749c48109853a461d7829c9d1f087c2f74e8987463a22746c31502093a2e2e086d29d13086c164829c9d0f1c1c31587229d0b1a8c34e8dde9cdb1c1c736489587621a32427c6ff0db612dc38c8e8111291fae3f5884e8f0f1c2439a87869d070b6c19a86f705f13a0647c88e0906b235c41a4e7f90ce239647388e49cfb1bcc3b3484580ea211273dc7e911d50bee16d82fa9cf31cd43b24e77906a235c4744e7585b60cd417c418d9096238a0c4c189062a0632434c7eb10d139ce05380fe91b71c1c3768e71060e1c8a405c8f510151fb63f688db0d6939c62ce85ee909723d44254e6f8e821e2a428c7ed10a20c02419c8e7106522e647c88b89cdb1bac39148d591ae2352735c7350da5203639a876681e303c418f47e98fd22032734c2dd0e121d0436942f785b60bda733c8b911f220ba732c8f911290a8e39a878885430a8418982a29cc70fb40588e6190e6200e46688029cbf1204253476d8a0204a217ac2db05e91da63b686b90ed1397616e873b06b5396e38386ed1c7138ce16e83548baf1bd43b545d18e0e38ca1ebc70b044616842f6410f8ba21aec2eb4107821e0c2408343d387ae0c141e94e59860a0c4c1274e578df2173a72ac7c5074e1e2a729c10d021639460a88e4f807201aa726c33f036a04321e3c3c707820c7a725c27d08be00ec0364e49918621c646f88709c8f0c4c1e74e4588ba00e4721c15700d539061a0872890ab21bc4788896908b0a34180884511ce2152201c3e1080538fe3838e3d868a1ca2255c33d0686071a251c4a30d7a12aa71dc6b90d921282129c27700d90936126830704a538e61a287269c6f031c2534e35868e1ca2719c3470e4d38c637687209c571a847154e2f91de20da716c3db08ae16b401883ee9c57115c2d686629c530cd41e84e27919a227a712c3db08ae16d401b83ee907f1bcc36947e58fca20fa711c64508a1388601b83db07de07bc70fc875105722a44154e1d8a061b4a70dc3af063d20e647888389c13382441c4e198a0e114270bc643050a096270ac6eb0e49384e01b82310b6207b2708c33f07a9383e47a88dc90f323bc43c4e0d8c82198a6dbc40d1b6d02fe1d98735017d1fe647787f89c1723bc4084e0991e21fea413c8df104d22b645788ac896f11ec25b40bf8e1215643de878a817702ec05f80289c0f11d43484e058e16087c18f4e03875a1d041ac4e0188f2021a6ffc33f037204226fec7090d0e37ee11385f09bf337e4614860d171d37e62fa85fb172137de2fa85f9181137d62fa859b0b7537ce07384c09be3091c11f831e9bdf014c2024ded8b361772389c6ff0e25298e191832d14c5) (q (ReplayFast.packedGroup 6 0x398e2c480a9055211847018ed704ca3c8c0ad81810e923b8c7314ee98faa3c0c3eb48139e5a3402213c8f11025027e2308431084e310c6978529114222a442f838706920d346808507025e027c2b54ee19a6a1d446974edd9dba04f40a18d009dbb34bc09a8d109db318ec31c859d0be13b5620e86349d0b3a146f14e979a6a1a8c69c42c38e1a110c098853b09020b0c78b8f311881398e6958d0d076e3cb271acdb10d4636d2701cdb10d3236ca5cbc50703022e5a5f4c3e308a12f9616e8e029733278c4f7879b13d510be01a8431085e109c24b852b07da227e44f88cd10e52e5e731812896c31cfc3c5485d8ea21992423cb9717061e6c5cc48379e3a20da408cf2102090d6616e83ab06b11a4e3838e3489871b1c32685ef0d250e1616e835886af0b741ab42c38902127c261831103871b4c78b83e508a105d640880b111de1ff2054c0a91dc21194233846308c2070c6168cbf198a330c161817102ea326c1c28131027204f464b8cbd1dba11742c584fb0a7614fc37a849d0eca130c3c28560870b119c2318cbf02e2326c0ad8273086610c421383851dd232f21c2c46708c632fc0b88c9b02b609cc219842708ba055475287490cca22fc47788111d2e0e12161cee108ca119c0e18cc508c632fc0548461108e04c41618cbd027a051464d8ecf192d211e77084670386330c1398465198a118c65f80a908c210cc2188427058632f43a88665118a233442e889f0a5214ac2b6884719362d841da8eea96c307140a888c1992e124c65d48478292141c0958ec10692331c1dc838685873b5c76a41c381523b8423182a917d2070c0bc816d1a263b9409e8dc68387118477080a91db611945f48081002a00747768efb08c60214140813100d2098476c88e7084e10cc7998665118223c4423806b05520a6c2208f15038610743b48b6117ca0b0a799cdcb027a345a5f2c05b00be29dc0df8be49df7373409e8d1897d302a47708463055210cc218842717d2056c0bc816d1ba6344c77282651b8e3ba63a88ee897d302a4770846308c23b6c0408085003a00541408eed04ca2fa476cc433084e374c6e38efb1a252fa623080a9010a3b842328f3304ca020400a801d1dda0a0476d8433084e2d844738be90cca3bfc68b4be99dc21184054808505021194799826516c23b6c473829b0552230447888470586016c79c876917d20f3c19f8a9091cf3b646e5874f11cd3cee1a68d169db31d343a88f391b9d2d8605484610102005400e8eed010a0a6c7198265050201340278edb0866109c1dc88e705762d8433288bf11de20dc79c8ed91a353ce6040804d0b1a1dfc78a85650a063cde38684c296c30ed41b183750ea231d46398dcf063e163425581c706722d82473c081009a32146f0858d0efe3c542b28503098522f647388bc9e6711840408015003a3bb404282811db610cc2138ddf1b9a34641398efb8ea23bea0e1c1c503860cfc1e748dd835614a244bc8dd0d6902a67708463086610c421380a9112e371c6e98d310ea2050c1398665118a233444f85290afa36f2796c34d1e3710c478d4897912e3c92795c28104b53c960478d34912f023c44b4ee7869a346a481c01f0411225e13980a91dc2119c2198431084e34bc64f87510cca22fc46288ef119a204441b885d113e225c0ad81811a0204f477348979dc2119c64f80a91a5e11844818897070e0d241a68d010a0e3c660978e63803a0202481c131027a05146808ecf19ad225e77084651a6e0ee469c877f015234bc2308431084e14a42b685670a0e34042198431069a1ee678c811e8d0b1d343a88dce81531a1473180a90b2d0e167228c96813f028c04f84c281533b843428e63011e15b42338461086610c42138d351a72327c139874d0772199445f88c1118a23bc47888cd102220dc44b890310ba1ee43b78e93070e0e14054815b030234040908f19801a0972054cd2d09f615ac256840f1c8a335c05680a909d93a4e27d8349069a34040c08f189cc73b8434284630b123cb2342cee108ce118c1548433084e3a4c1e9845d0d0a32fc6618c9f198e13ec13983b70e9a199446288cd10ba398c0988135027e14fc29d8c9b192e1bd404d87650e7604b2731c46308ce32fc27d8465198a30ac616845d08c20e1c1a4834d1cc6326a78cc14f02551a1623186851e59398e0a78af7125e04b429d845101461bd478b468585520f4c78c8d35076e09942328ddf09f6117423084310d0a056c0c08d17026a398c3a4834d1e370e1c08e8e0b10b1398e09a845d0a7e14e40ab848d1b2e398c67c46858ace021434289e908a13c660478f189cc702547314f1984e611942308433084e34e469b874d0cca22fc47788111e32056c0c08d011c8a3caa78cc4fb08ba159c04280810d0a3c92749cee108ca119c23184611e3232146e98cc31bbe34d476b83b702b606040c18d17026a117476e8e9319f21d2474b881111de21641328eea9e333b84232846708c61184219842704e63c6c33288bf118a23bc466881110ba11747998c2d185632fc6628c9f09f61dfc76b83b70ac2056c0778edd192e04fc74b838719360d240a7812d0a7e0094051875d1e313cce7998f3588c63cb2799c427086609cc33288bf11de20440478f2e9e6304d409f8cd49e5f11942308c431a6e3b5c0ad81810306340476e8f2b99ae) (ReplayFast.packedGroup 6 0x10cc5f486d29eaf0ea44474f558fca20127a3c4551e8d3d4e23980829ea3125c0584f4f892a0fb27a4c40b1e913d3622d8f4b8ebe19aa7a4c5b107dd3d1e24b83ec9e8b1cd43c64f43875a1d043c64e8b8b8e3a2a7a0c7bb0ecd3cfe21e84490cdd3cf6040804d063d3cee40b843a8fcf0f6c023840d0fce21dc1f64f398c8a19ba79ac4f5111a206c08d4f3389e2149277ec4f11df9229e2d8840b114d3cc643c886c9e5f16c420b83ee914f0fbc2ed886d10f20fe243fc54f114e21fa796c6f50ecd1fbe43c87ee9d7f1dfc75f4f29807609dc0344f238b6a07343338ef304b13c863bf85609e3b025409d811a81d303a4076802882df05bc0968357111e1b2435c8f15894e1502704c07b1c120962789c15508ba01ba788c03900d13c3637c84a88cab125c01a8459102a382c438889b1d4619542954f05839a09621ffc5e307fd3bfe43684f30fc13bf62b785249c3311d470c4eef88b21d2c35186649dd70964420888c9dc709dc45945c383aa170a770c6c91e6d3b5e14582589d8712441f64ec183a600a2756c4f302393aae1e582d29d53141c4574ea3892e0fc2731c77f0fa9233e01e8e628d03233c3404e9789e21f82749ce0b09e6047c00787e09c6f13cc6fbc095023d37b62ed83f8972f1a04467888091f3026c09448f5852e020a479cdf105a523c62388ec282030404081831e91df11c420045c38b8617842d248df852e11e404248d78c820a0c12d48cd8bc6100a45ac47300a20202459c24305a9130e36084c2909f133442748af88ea3b02454c4791e291c0e3818eac91331bf471b48978e0637b22efc7030bbd177638185dc87db0f6c1f643f187b60fc21f5c3db07d50fbe1ed83ee896b1c1425a44b78e0a12da38bc6ff0e2d1c6e37f871a8e2b1bfc38a47198dfe1c623bcc7010ef11dde380877687f30f741fc48918bee37da177c2d705dd0fde1ee83f6911f0b7477e486b88ee2e5a431c4751dad203e435880e8fcf218c3f3484190c62102416c8631059206e431881a900f218c403485391e2214a3eec8f10fb913e645784f89117235c45a488991ea225a443c8f511e5221647a88b2908723e4421481d91f220721cfc8a9073d217e454885e88ff233423f40df91be037a3efc8df0fbd21f646f887c8fc323bc3f047db91de1f6a27cc89909f111fe447847e9107224423f443b911210ea430c8870875214e442843a9013222c21d47e1910610ea1cfc861073d0c06429830081bf202406f40138fc2004a3eec7dd00251f9e3f380128fc71f8c00947df8fbe004a3edc7db0025204e1ed84170b5a00c422b88129d1f1c1c7514e87873a3aa2742c70b1d1d39c62448eaa85471c2415148db868a3a1a30ec61d11b5399e3858e709cab1c2472a4e318e0e38c2720c7071c8138e63838e389c5b105c716440587c210121ffc3e107fd37be1f08dee94c70cbc531435b85ba0d6a3c6c7090f191e26384878889170f8c24547278e0e1c9a391c7070e451c863838720814b0b8405242f985b60be22f7c70b0bdd37ee3858dfa8be31c2c2f845eb8e1617aa2f6c70b0bd910061f084008b4b0f942d241d985be07626f9c70d1be512fe38684be898f1c3426344c18e1a1302262c70d09890a6623c82989cb718ac72d48a7919a229a731c31f02060bc40654e3588e21142219c4ff0865383e147831e919f22a44674e0388f20a5c3464c77807a0822473ce670471204e1f787f79c92198a35ac8630fed09163a8852881530c0435a8e0f10a5027e054809f048a38d42318dd30d46375a122c0a9013e0994230881311ce31dc231824502b605b46868eef069a10c41598f1a848b02a404f881311ce31dc231846104ca02140408281003a00547778eed048a343263bc265055231dc0ad816d1a263b946e3813d1c060acc218c4311e2131de2308265055202140408281003a00547728eed1b8e344c09e824585823bfa107c245063d081e1078019040d239e409809f0152071c230874911ce163c14c8c7708c636c46358c6d0d42398c6d74c77853231dc63c8dd30d423744731ce6302ee05cc7864299809e0a640414e63810a020414c829b009a3c32701cf2d1a25321e379876a978f05f418f48e79e26118c6e388938ea2374a409c09f1e6a3be2219c4fd0da5071e449846308ca375204fc0a90552118404f8179010a020400e8015038e38d42328e85053610cc3b488e705820afc7768e3310262f1c77b8b7090273b9c3518f3a8867027c1548ee4838f118404f817901020134027808508663ce42c680a908c2380c2328c871bbe322475d86a11bb63c142c68ebb038e1e0c3be831f1e1a12ac1a3876b0d761bcc6fd863288671184161c1791db5027e054809f011e3a5a04fc4610586027c0988b971db9027e05482650586027c0ad8181011e3b8421888131a020acc788409f88c202a4219877f04ca0b0c1548e630ada0b040478ee1013d398e0408015003a021414d877f1e46159c22085070a0a01ac77485d702b20f3419f833501a110ce0548ee31c050b0e154846109f61624775877f1dae3c8c2b081810eba1d5c219813105861174035801b08a110ce2c484611dd60aa40548f230e923b5c0c0815b04ca398c219808f102510ce21982b3076e3a4c7978f1784b63c0e3f288189df70d346804eeb9dc6398a42bc30110d6215a771c4651e51))) (q (q (ReplayFast.packedGroup 6 0x148a846c3a3053d422e07784c0a11305b445a508782f222d2811c3272045421606e84b69f070ca438b405380a63e0a808c14f2021420e1a780a8a10308e473bce770e31126e23d849a909b08e442682eea0ff370420a8d969c6b0f8471a4a4985d2292283ec05108e610021ffc47107fd41ee19f83d0a0f3039c79b5077862a0c140865075910a238a835c33f1d1b3a341e85055831a0bba5ddc3ab06ad2e7e2339054973b138c36d871686fb0ddc1be836b17752b1e5ce8b7915860d745634b79973a0d841b38b9e96eb41ac5bc85fd16e92ea62f1868d053a01442608404973b2b145ce8373175141ce20a840f1b0d362e6d48c19881a363a5fbc0dd109d006600c806a81cb10542078d8a81c30394070802897e708c417481f097e320ac0f44a89904e2052543c3ef1c3e07c2219c5c1086529d66b18a6f811632c2275c08b1add13660458cc089af135c26c84eb14e2134c53a44eb89b613545fb44d989ae2fc453784e917e5135e26b84d9150e139454444d989d6139c60c44d789a2135c26c8a8aa0e30124233807a9bdf179c6f74bcd87020d9c5e650639b26059c6584543a0c6150a7dec6dd1f7941be47288d2a0db1814596506b8c2e18046034b8f8bfe185430c8b8ea0d31c2c3848688a0cf014c2015065882210646d44099807a033c06682db0131418e83190650c32182c5c55065a0c62e443098c26a0c7185430d860f1711150e2a1906317fa184460450638c1a185c5ff454396ee2de43048b728a7b14f42208542a0c31cec1ac505f9c4e14b282ec501029e01ac29f8017202b04b480a81288aa31dc42a8505b825a416600b806aa0af0d0c127505580920fda829ce37016e0da429550518ea214aa78ec4f31e3901e644f852a80ef01e403b843091bb2064705885f113623741c3504f82060f140e4504d87da227c292504b860e042a824c45f1c9d05be0b78128a08f190412e5045808e0fda821c01d0a02053c096876d202a14fa820c031082a3d3a7d8c45f1f6119ce36c87128cdb19b422186729cab1cd42a98e549d6f141c0954e1b80523adc110831e8e731b2c36082271c351cde39b873908a140fe1ce8776a07b17dc44b503b853605dc0425039850a096a81bc45d02aa14ea71cc7d70faa1bac71c50358dba1c62819c3a1070940c60de83d09ea701447a9502f8e5a1dda816c4cd096d40ae35b86c5094d40a626e8716a04f1bdc753502581b2138c811c0ab01fd0d660918358a0431914338501f8e6a1e2a80ec4fb08ea11427f7c3dd1fdd381e3bf8e0680e309dc038501b87661e32323c48b0c8d40660a7806ea02f1f8445f866484a700ec129484d906a21327d9cfb311f120c611c88310b7540561d5888ea027113c33750118a0214ea418c8851061403e227853aa01b01341e3500b8b123c82804c03902ae01c2803c507200b053447c500386ae04ba800c1551eed3ffe280812c9e4311d47904ffd8876389c2914ffb828e05c447c4ff98e0e18ca323c6730cde1cdc3234f6d8a0e3db27fbc47702f202027fac75f0b1e14fc227866a9fe70a040424ff181f602c2464c3cb05a920b641688c89fdf37b431f887c83db07340f64e678c8a0a5c23c82991cce19ba79ac0951e693fb60bc88de9fd711740354fe98c8a1a3a767c1811d9d3f3e37d8fce8133026418f46818d0220227f3cf3b023d3f9635088129fc700e40364fe19c3e07b2715c2671c553f7e018845509221054793889f07d93f7611582ce9ec711947b14fdb9c1e3f660c180809faf16743694fd588ee02021f8c0370b6a0fc27e9c6410fc121f643e88609fa300e40a6806a9f9f080417b4fcd8c82214a7e5c77f0d113f26320826704b13f1e32082589f8311547e083ec9f8b11740a7806a9f87115424b8f471f83227c7994fbf8e9615fc2964fbd86521c5241bc83707dd3eee04a80351efe3e8c3fe842b1c16046a7dcc45707d93ede29f853b0dea1cdc3694fb58e863e7a7c6c0951f193ece1d5812c9e8f00d47a34fb184f601b27d7c3b503593eb61458e089f57389c21d4f2789223c9a42ac0ef098913b61f6885509d938ae3208e2a9f5313d47d3c4690fc1383e0408e0f01053e9619c82f89f4712547bf8e6107d93e8640388a29f3f0ea41ab4f9d92d618444fe4f9b810e3e660c18185063d383e1d78e0e9f2f122479b4f338ae63cca7cac09b02593e4e228812d0e860d5a25dc4bb09153e4625c848a83ef07dc0144f8f860a062a7c6c1631f1713d408d4f898c8609627c3c47901013e16026804f063d37b62328dec978f05fc5e348e7842a239c3814741875a1d041ab4f7987c23de27bfc4951efd3e0e02a831e9f0302540584f7f81f202c27bec63f0cf6198a70cc6451c31233619c810c910711c446643538ae2148a1a8c35106a602a2257c4af11053dee22f827d007601c27bcc6451c693dde22f827b00dd3dd640088149ec31bc47b04f738b1e14fa47ac47911e93dc632486478c8e1b4a7b7c6fb05f53db60b881289ed71d7c3384f6990fa22727b3c4b107ed3b5e32181cd1dad3d9621986d30c921142452c85311493d8e3218852914f11944534e679cce1a32478c64511e13d8619d872498ef008c10440d598ee0be2067c0d5002e033a7afc5090da53d7646f8297053205dc0b98eaf1be20f141694f5b917622142dd4f5988b619ac5f4c7610eb2) (ReplayFast.packedGroup 6 0x153e27a88a50a9d3e8e04a81331f45424e0018e0b212545c62da8fe0a13b0e941e64fe789ea3f9a791c6411e453c5e78b8118896700dc2da82710fed06360fc909c81e7063484d40df8126012c07984b301bd45be1409166a2db038c18f516b9c4a45a643a87e522cf19041358f049f9316b432082671f9200143fb51659c4a00dc8b1c5b522ae21d28b0c63f0fed457e279813d2129457627991429f9338ac7798fc8a2b70ea414f512d88e644b28acc1810109455e13888c70c82455c7064f51826e00c407b80951ea12176139885c9e3311dc0c08f189c1b099c70651578fca20ac0f682af1e0943be27990ee8b9b173460c51558c8207b48a9c82d0ccd405e31f8699202d45462068db0a29f00ec7e250ef826e149211ed0ef11360912107c23d041d453622e914b829e14042a0417581ee3e34099809502e9452620a8d72a28f231c333454f82c613d42a75145882a370a8a1c1352129450620a8dbca27f050424b8f328b9b173489251198a0e446289ec5cb0da51736239840700a2100c2f285cd220322d48808f52a277105c2068dae9c6b117471a4203852602141d282d083ef080c0fb4c77802e31da103c24105e2081a7ecc04d1fb144e66a98fc31aa944de6a98f891b9944d6220844f0ce144ce0278e0ea2630a4c042512f80a222d40b98e0ea25b1c2c3868051080944ae24084a09e3f0a4c0bb807e991b3d1c78f8f1c986f0f1412382d4986b30dc24b8491186930de61b8495191903b614b911d2076191423c868f01da0b4436583cb0f1544a60e68fe09f1307347c44f6588b63d92886c43d2219449e2329044a24b105420b8dbe9f4f13c43218fa6a213011c884512389e613c4689484389ea058c08e428d905e210c146512188ee0604040511f8df2129a7afc50b1ebd447623b81790109446e79b856aa233026c09751178742223a88ac6fb05ed3cf635c86c70ba5380e7578f3c81db0a5c23c86451c0623d434782cf05a2021407683b3067a38127fcc70b1ff1444e31682d4a22305f46f8510f859e0b4419e824ea20b1bcc2e950dd904e07ba859c0e31c1d410e07181089fc300dc7f04e93827a3a4a5f9c03317e51f9e01887e69f4700d47d14f2384d63c8a650c4571941409613290b287ef118c1fb4b7988ba410a1bec37d16f13fd622d8ff4914f0c9c81244af806e229a1efc3df095d3dfe01a8f7e9f7704cc7dd46558872195285ac45722093bf622a8efca13f13cc84f50738b1a42d27f2c7a521b910de00884369d8700c47614d8b84ce3f9260cd0731b152e3e2078c1881cb10640724b75971e2dd2818c335206140a636d90289e9300dc7a44f2f805e3cba23fc3df08fd235e13388d69d4700d47514691874a1a427d2c4c91f4943a62fa90e8a1870e6c861509b8dba426a6f7c4711bdd0fc622b83f0a06b0ca481a503b88f240ea754c1711d5138de09d8e368e0717ec38147f788ae1fdc1f7500988ba4022747c7c71d1d170e32585c29ce31c3473848db8dda236a886c4490ce1442e321825c81ab03541034e358a0238d2884c40b1bd9441e37d85ce912b225434440139006004a7e1c1411f85441624a83f0a20712b42b15101875e0a7a87fc3470e4943f62798f2788aa3c9a87dc129088e020287cc82710751a0623486809dfb124477e50f7817a00a287acdf105a943ce27885289de30f8c77850f1802e006c3b6817f1f253e360998f8c9d9f05347674f8182663e027eec2811fb943be1ee84f108c61f82876c68d0d160ecc32685590f153fee2838ffaa02311748084fe19fc20fba875c4111bd91a460da907a8d171a44224868a9fcf0d343218fe6a10b026c0934ec187c201547604f6788c63d9a7d2c5492109031e37e80c71f4943a610b867b112d439e36c861121cb0cc438a4b9d86662e72871c3310c2e1c6a870c6750eed43061cd90c0a1bf20ac3f150dd8dae185c38a50db866a436637b82f6a1af1f241a08e14a1ab03040844c99869a3262869c4e91f071b747c150d18a6a1da2867c72d0ef143361d4868ea1973d8471f820aa1931bac40650c79c5e382c12d82570872003408f50c5865a240443483bca1871ccc3bc4d1d82ca3472860c7330a961de2393c6f10e4d42fe1d283d0a17b0cec17c472786761c9a85dc33b0de20bda69dc1cd03d1332e37e80c91ce920ce4198238994309ac321828b1e45057e0af8ca102c6332a0afc16702be34ea430c87110c142e61f083e320f142de1a087c31d01204619f81b910213bb60b681491dda01ac00e843d010142d63c1817b0acd42ce279834d213e3c0c81c50b1839a385a857c4f3069a427c0068ff2a14b0ee485250398c8640e2161c477058542b619c82f49d270d343218e92a15704640cb8382a1530a5c7a94903802a240a853c46521212e5e2328b972121234642088d08fe3018c3f880ae8fdf1fbc03150a58e9e0e1a21bc435001e10dc84f834d21472064850c7e504b9427e1a6813d023d427619b82f48b9b014444145c58b9a171436950138882404a84dc32905dd177e2cd85dea13311e402885e708053b0e20a8ec29fcb19047f250978c8a116c80e8b6108a14256320826d069a10ec40488170fca047c006904687ef103c02384b110fe0fda849c4f3026e046a122c1430ae613c422c82449fe7382c717811d04ae056c7f95091808e0fe2847c3ed113e)) (q (ReplayFast.packedGroup 6 0x3ec1788ddf0086056c45a8db1008e1fbc7b34043990631fc6468dcb1e26098427a809501f6125411783db0c860a140e68f05107620f43f28801104e1f7c40b83df016a07b4021804502420b9c17642f19fee374c27a80951b8203ec24a822f190a32046418c7f07b611e481d82990102020c701815b05020c8413181cd05e210b4782883b107a1f9440088270fbe205c1ef80b503da010c022812105db0bb42d5835085e3073404a8dc1092a320c63f83db20821f9c7f0887510da21cc6d885b70b561f943ed918f04ae010c02284ad08fe0d42011c5cd1d9646d401188b505e220e48bc84f32392115c1ed917d041e18fc34c84910966353c232919d04ce0a14775886d237d20e67658479010a0a048e088391ae6350c8b488ce907313cc22b820f02ef12440bb42f18b9a008c45a91b508ae3b2c1ed82f1107235cc6ba8d7d238e35ba41cc2f10b9a008c45a91b508ae3b2c1ed809f107213cc09e91c29073115c1ed8dcd0d3218fc139834d050a40e43f28e2f1072202445f88cb09de13d476486831b8e1d343b78477235e373a178c5cd004622d48da8ecb08f240ec14c808501020a0400e804d05e235cc6ba813d04da474a178c45707b6027c139915f05e1033e24880ce85e331d46398641069a096c41d8871234e45d2011c0230b9a05e48da8ecb05e235cc6ba8d431aee474471242f18b9a46d40ad80231d960bc46469173236d233e22b8ec285e3115c8b28d52841f115c8b28d50804717340bc91b51d96083c8e780231aea47346bb420f8b9a05cc0bc815b236a115c76583db237613cc646813d0ea2405c72891c500a244b48808eb9060e3aba011c4571d96473c011849109e605de09e8751019f01e48cd4023853211e40b9817902ee056c7658dc718ea31cc27a8e031b1637242e1820f2372054408082f1019e233c71d8023013a44f410551b9a2ea46e467951cf822205dc719829908f2056c6388c6f1b76380c646813d0ea20d34678815102020bc40678af31c76175a8dac5cd1af637048e78ecb1b9646d4140813d04ca474e1a690c710da466a8e7c179239e374a8e8c8731c4e04f477e51cf9d96372c6e091cd827a466c44f8efca37302544368e0b2371471e8cd84f3238d3d3e01a8f4ea39703ec09d80b0a393115c1ed8d431afa35bc71291c7a33a21b28bccd531b9a45e46ba51c5a38635f46b784652129470e04f9094a383115c6a991651ae910be14c8ecb1a2230ec61e84570c82099c3a8842f19aa054446782f1004600c46c591a51a2a169c107820a885f0f6c7a38145085e21828bfc45707b635dc6a18d7d08d245fa8dfc00507d9405e6718cf519f609cc2349016a377115c1ed8d751b8e373427a863f08d2202444687e5103646ec679815100d209848dec34d207146ee04a91b98272046a8dbc45719c6459466d51b5916a36c422a911d010a374c21e84791ca2377c67c91ad191a3d1c2a48f31224d46ce34c863f1e8e392442e51b18d0e18ca8bfc4f50c7e45fa8d7c58d0acd46b67a3889f0a4946ae0ad88b4a1f7005400b816d029243ea8d3c151119d0706040801d01960cd40e0452589e6125c09d8524a2e705448b945658e1a1c242b251298b62098c894517f90c238928b7c7bf0545416e06382f90dee14f2757c3e108e63d4c45a81771d5e386c1138e710809411627990949e4b0e8c1e745cd8b9a3c946bd8d2308ae41146a18e250b6a21d4463905b1aea09d43a886410ccd416e6bd8d4322de35dc8bf905b1a11458e01880f705d204fc8b18e20a0b7053c280845d1c4a21d43f2864104d6073412e834920b545fe712886d1c163e348d5516f9af6350c71288750fca11dc8bf8d090302053c3b6801d22de021a8bfd17f1af53c2e09a80f705d23c2a8bfc45722fe46aa822cf251af6348c8228d77234e35d427881432205469e01d91a6a08b3c946918d7b235a35d48228ce31d9e3424279813722073f7c6b9504588ee115c8cb8f470282342443681810a0e21e445a8d6f0ea2464c217856d220641128d6c03b1e4a35ec8d3c4571a4635cc8d391ab9c8a338a8d3cfa31f8a34228d2c45707de453e72486669e4b00c4792808f1a6a115c8a78d3508ae34c469691a51a5e13c476184910ade21cc71385238ea2148a8d2cd2d1a6a469c8d251a9808e3d9a8d3c03b08ae00c407d8495208221cc40191a11f8a34028d2ce4519ad468e1dc8d38a2c70034057514fa2c6347a792c08f1e4a453c7678d011a5a115c8d18d2f1d86124427988731c4e3b7482851a3811e3c94722914f9a5a115c0188cd701f6410424a887310ee200c35a914f1a3e16d4138822f1fc20024031514f9a5a335c07d8107234234040c0914f094629b445a841ca343025409c80b0a2eb115c8ba8cf31d8633c28cfc0fd01ee33c28cec63f08ca1f82429c63f08ca214a8cdc4551d85466624a8f80a32f3d1c7308f50a15f04f4857519582862bea8c9cf47092e050482fd05f10e546463a1835aa31f100420285e30849463609a918b869a210a8c4c1391bed461e21284029d93190476451858bc61012332c63f0cc9460e3c287469f2b05347ca4f5b8b363d6c2ee51818ed61f428bfcfa31ae545f622b91651ab545ee15f89e8a2f318fc34c84b2a2ef0f8420d5175806a3d1c7dc84951b7545ce13f8068a2c7458c7124fc98d423f22452c1811169) (ReplayFast.packedGroup 6 0x53c04b812d03de0d244128e2f23b1024e22e8e45008e103401b83dd095e024c13d806f00da053c00b85ab0b6e0fbc43a87e50c8f09a47be45b78262169c134834d23b219b441e87491cba14d476f838703562eaa2d5c40d006e335461d82e9039a09a47108fdd0b4e220433691270ec214dc256864681271174722803718fe32046418cf91bb203dc09f82e9039a09a40098e21012202542db85ab1a2e14040a7876d012604b41d5883b111e20042a0848d01710d3e1748095069a476441d883d1002205c76f90ab23b50c06279834d111a21048ec4287895a449a119c0f7027e0ba424b90fb1e8d025e17480370b6e16ac1f480931eaa02e2049c2e904d247647c4834906960d3c14380928027004c8ed40938122025c049812f111205f40bf83011be20c8411982f5020a293228fc7ef07ba365c693804708be09ec037806d039a005401c8ce7210636440178d2719ce03dc1448d950262073462e815905d209a48908d9310723f7440280b90a3e43c41408f89107620f44138edf03d20e2c11583b505a943c616882cf00fe0e948884fdd839a20ac3f281e91fba3e2241cc4f10c8611941ee880b1dd61d241408838a10700bc0a78d0b1e1602540094ded8302446241cd10d01051fbe41c87ef1bda115c23283dd1a3e39146a987510286202c6aa8ecf22ba34127bec34d23b137b63f783f318323894436887908ca42441358e2510ea231c2da84571efa45aa3f7cd270fde20e25c7c74d237d292e169804f078d199622c86648fdf11941ee8e451b2211640a187511016364c767915d1a1519867168f31221116ce3a586608b5311747e28501029e43c2144c411008e08d43f78dec845b0ba40e68033100a1ff441587e50fb607bc0f491672216025c04985a90b6608b41198289210520e65c78a4b1072349a7d1c331047129de0a28a5f8ea214b241cc4570ca2347c41c8a7694972e3c52f8a4b1f45429e7128873100616d422b827522c53e8e22b8fa31aa1292e5c78a4b08ae336c7d1c5b514ef389443a886d22d609ac46388791efa429a525c3f3083a115c5c7810701f200d47a784951f4621cc5368803094604fc52580b9029e0ba46824a5f9b1e2e3c08383f314bd202e7d3889b101529ae37b82fa94bf351c673841d01f20ba452f82fb05ea0cd435c86f7060a29ac1ab8a7706c629928f0cf031bed22ae40d88aaa3bf44846804f6b889210f47b551dd930207944c451db806604fc17480ae898b039c26251d9839a442a8ebc4f502720d340e6864304d2428c6fb51d584da2ed28e9c26b03d94746749886ca39f0a4c70d51cd9a0a3e8c6a8516984da45a27ecc4771fb1452601b826b22911b0e36185d2a3930f9421f844d0ce244143374837806e20dc7c451c785d207ba0e4c3cb0b1e072231bc7070e161adc3618636a38b15fc6e351c39a5e34c47d38d3696ef2dd46048c050c0a2dda8e0c0751d5946fe1dd83868477090411d831ea37713cc2954bbb97761db28dcce1b044a0c7a8dbc0fb092a29b202cc1e9000e016405751b58dd61d9a0a3c09b028e04b28d7c3a105a5191e8098646a34f1d54369455188da13d40b38550a31f3d8439286ed041510be1d3868e852b0a4414a42e185c210ba8c0c70b0e0e18e28bfc2db05be081214ac295063d42ce8598080a2fb169c76151799be20b3a8bac23503d945ce70a87250dde1502173c2db05cd45a61a69047001a04628b2c7c71ec145863a683bb071545262da916721f207b2360c6b70d821c248c047f78c7e16b434a87f6a283143422850f38f1e43cc34f8ddaa1030cc4840513d8b6a46926dbc4151b6d44062f183ff20ce1a2444a84c10d921e2a332c74b0cc943ee4398803017143ce34a86971bb918de2ea8636a0a30ba456150178876389c29547638d921d8a77fceff1e8d3f9e27187188cc318fc34b86609f531c2434546658d2e1992776c74d23493b0e34b91609d731c1c38487d69d5f072407181c4902718fc34a88129bd3124424b8cf08b3b11c42f18de920ce16746f84eab850208ac7554e9788d63a5a724c88f0e821f52080c1010de618ea6f4c4710bc6220c31c906700aa1c7c18f859d852a1e0434541018c7618e42ce85d48133040404c4d8b882a32ea6afc5b50ccd233e04a8fe69197089470d48399a6a16d468f480b8ae643ca340c34d218d17366f485b11abd12ce24b84f120a1126e0a9853c88ff1a643508dda83ab0f940ea8028885f0b6c06843df8b6a16b46ab43518de61752178c8f70eed0bb607f880b09350b9e19a831e841f16c47f0402387b61734011840700860b9c83f8c19228a115c0288473210e100c7a9863f0bb20a048a082ed041e1a648a442ed882a343a173c023080e306402888832249083e27a8680808b3d4c11391008047173401180450086345c6878d091a32115c31f86990966341401d8ecb1a22217446188711d85011601185cd0086345c6878d0908ae01148b28d04808b0a6423c903b008630ec61e8e03061200ec2178ecb087213bc688826709e2344c4548d1b233639247774043a1f63bb2011c5cd0046005401d80391fee010c022917f08ae0f6c8be91b7041e18fc34c8f4f096621b47d48d54808b010c2e68023002a00e401d8479010246dc0ad8c8d238209fc78940438b9a008c00a8ff7007200ec0158d7b1b82356467c8dd3045e)))) (q (q (q (ReplayFast.packedGroup 6 0x162175c2dd05b60b04172c9bf05bf0d744ea428f8cd21752144c82703d1074636786bf05be0b6c13b803b03a2173c10642879c4221d43f28369208d074613b803b03a108ce0e68033238d082617482691741081e1a68b4683a3090c8bf41cf80723ec20e5c5071e31058e066833901a505862e38f648233050c52f40df9b9e15cc6eb40a989462962009c01300723ec4722801f08ca0f7469380a91a5e34d47948455026205348228d008153007c14340938b8e10ca00fc01300723ec4722801f08ca0f746c88d9701be11648ae8f29029a342a01ec33f0219007e00980391f62007c0098e450fde0c046ac401f8c8600c4206846507ba392c794825304ee04c40a68453087e024c00f866104da1d448ae91a5101630ec61e8d150b4e344c1218fd90079007e3218031081a11941ee8c81190a345c1a684f31d26007c7b1886d1ba621ec1f78fd92212169c6ec82430079024e129843f08a63ca40a682771c963914018840d08ca0f7463a8c731b963444330826d2286372427a82431b8e3f64147803d22fa373a01ec477007a081c104890318ee074c8e78f9a803f13d479d88428027007c11980a9063a004c00f80f702c600b406f80931aa6072c6ab40a9863a03dc016845d0026007c06f87ef02c209ec037814f0152024e049828918f902a607b802d008e04fc1ee8c4b188e355c682851f012a0d3443d87ff084e1f7405780b11bee04640e781d105d60b9424784f701510c7600f82879a3e310c0494097839a025a009c01f002608ce619809319b5004e0098163803e103406f4013803e037c00f80130fde0582009c01f01ee004c22f827b00da00540b180930e160c7418586b70d8a1c2463a81050952125c53f8a850cee2a020b1cd532272465c8908d048027007c00980df87d2351a009c13f08ba17cc00f867501ee1fbc1198161085609ec037806d029e005400d8013189a312468280df0eda0d3423b84fb060e0c141238df7010211441438e3305aa382c0ad86910c921e246ae83b5103e29a4533879f0359004e09f8013095d037e07b8047006a04fc1ee82a91896311c6828d55012a0d347c6816302ea206440a8499091e1fcc40080df0fbe018c05781cf03a208ac1928239059e0b544178281076a1fb44288775073d08ce22e801f0fde058413d806f08ba007c3f7816104f601b400a80f7027e053c119847701060a042088c4d187a09a42db88368823007c0a7809323990a1e23b82031fb213ec2c48ec5012631246f883c705a908ce0a7845d04f601b400a8017006a11941ee82870466011c2238f3f221a169c2e085c70eb214dc1f7886d10ee21e435a912700c612b4115848b059e0b5414983d106160c0c369428788ba09ec036801508ca0f747b58233840602040c5831d012634144678d5482c3007c6ac8c850465007e7258f2904a610f4229844108ba007c143841102c2349c69986611a6910466738cf70cc233e2143c3f3227610446ca416188ca05846ca8d971b22011c2ed86950c7e29347f78b9709e60a048ac8d0a82c305846e58dd903973d1c798851e82c319846e48f47232e3f0c4368d151ba221e41438880803f094c22e82771c9600ec41c85cb02c2007c6938d2f1a6a10340e58f4682c320e42e585a704a6114c13b8e4b0076339c67c840d0062222200fc8390b4e09dc01d824322fe094c22e844108a610f47948e4b07ba007c2068d9718c2364431f8a4d1fb20a3c6cd85b3117e38bc8ce84f31a16060478c8085069209b4795401f8486094c22e84531e5204c413b8e4b007600b407b88b31b96365c0b091971f860b8c68b8dd3003e0812459c8390b4e09dc01d824322fe094c22e844108a610f479483dd116631846c88a4d1fb20a3c6cd85b3117e21e48ce912709e612b44408d0a851f090c1474a4d82620f746c98751101522ce01688390b96169c129845304ee00ec444c3ef039721d43f281ca910306043f38f188397090c45982cf1cea0a0410281cb04da3f1a41cc3f3048600ec13b8c771206075433a8253087a020c6fd8ed482c3372c6cb849702bb43ec1f640a982c2057405447f58672416a3f3c7410ad5007e00f9120851f22cc167828f078d1db623b8fda8b57016c0f4451f808e43aa1f4cc6101271fbc28f8093046600e47d8830188ca0f746e584550c8609a41f483011a2d0fa6321846507ba3b3c04d814d1ba6393c2788441111a04b4420834923b108ce049840d07ba19d41198d3519ae34bc22f827b08aa125c7a381cd00da1f9c4368015012a477c8e1423381261034119845f04f601bc0368015026200dc33a8159039a09a42d5845519e631cc07b82e9051237248788fdd0502201489b80b910760fa486e45ab84d20734890840d0b5633cc41c8cf48b5709a401b82e90b563f7443a45ab9e8e41046dd4233806e33e41198dca8127011c01b83dd1c8a11740498d3519ae09ec0e6826900de053c6808097812a0d343ef883b23b1024e22e8e45012610ac04b827b00de01b4098814f002a12bc0098269069a476441e8817023a462c0ad8fd519e9004e023803707ba03dc04a81cd002512be023840d006e335407b82e9039a09a47ee87f5100a018c05c822b07d20b3c0f78281104a38bc7c4409781263914023803707ba31fc6408c8319f203dc09f82e9039a09a414480131bb2024404a8d170a02) (ReplayFast.packedGroup 6 0x2e3622e825295f323e419c86bb16ea11047ca812b036a0412466c33905ce3cc446582ce81ab035421286068bcb3ca446640d58bca04c419c80d51e52445229dc43f089614ea2f2c5e50262090c466d0ad018a01a206ac5e506720b6c7fc88cd0c661bc485d80d51ec2074c1e348cd95f217960988339059623347e783bf0c0e0ce479482f721761adc21282e70c66179420e4b759e52393c8564b018426420257fc2131f460cc436d8e768c0f031c19c8aff0dee2c0485680c116ea181a564cac915ce0db45874b75970a14f2303caff0df6031c58090ad01821bc437b86b707fa23e416d8c07119a0efc0da908516ee2dd43038b89a24a36525bbcdf10c752dd66e4813d1a29181e3038dc8965b2a8c03a8ad296032ffc57fc33905ee3a9c7944af997f60b3a498c7070e121f3a30cc74f0e9a367a303caf91606146457d45ff8bfe2c0455989310c022c4c57f45ff8bfe24f455e8b130c0e2cb22ffc6190bfe249c5898aba8c372e245bb8b750c06186c5c64b2f965e308c55d85fd1579308e30b906c965f2afc59a8601165d122e24587470da5301e0df88cc980b1c241d382e697ff0ce4179810a97f70e8c385822705cd2e265bb8b751852181c5c84b85837e0432448c1b921a90ff619c810d07fa06e479445439122150c60386091809216e2d38df91b011aee0608dfe8c2b1e445c2460f8672042a052c2f90d7a02921fec85b07f9182e305860f18461854612460f8c0617fc613460b97fe2fec2fe8bfc8a87182c3078c2887fb0ce42f9824f215a0ce417b86bb217644542f98b890bde0f842a183fd0b423caa42dd0ad018a0ce488a90bb017a0b6c702885b16262e227b3cb2f0bf62afa589c223162538161898f631c0a3d961f085f3084241944fb889113f13d8e1f085f3083e41947ce89f69bf3184430489769b0325e451d860d14592e265c38df9184e2e246124b1786720b6c1f080531e552c4e1148f2a91f30e845898e4d11f12c4e7b18ea691f33d941d08b1311f238ca589c447089611046c04a9f87420d5a2a6ca9f162e2c4c2a68b22962f152c2a48b16953f2a8454f854715553d9619c83a105f23d8e35c83569e8b358c34c8d9880ff013c03f43fb87f63cda79fc67b1eb53cee3a88145092e2c3a0fbc1f722293cc619c82db063e1a5410e82191e57031487b485b843a216a793c4091dfa3da47b34f21805a124c8e54f19839a437c0f64f1188b23efa783c5b1046a3f82718c13100dd388e44a901e8e431c8471886eb0cd53476322845d029e140413d8eb3202a19c2681c1f91895216e10c802887071b643048714851307341a687f307060ab4144885a993b1904850466d87b611547d3400585d20012152c21b0549170623c8e2283e3110c807415f82be340c68e8c9c83d707ac7b8875b0b8e19b20f5c66f0ce2171c2e091a6800b07c400281ea9e070d348c681cd1e06411a779c6431f5915562aa88549d6b1b34363850c9d4700bc8ba46678c8207343338ef304b93a5620991a4996b022465a4e75806e44f2733c6b91ccd168e01381d90d9a1b1c2d1914097171b3435d84a0971318045c54b87970e39d45c485f7171939d63088605184531366268714970f185c2fe8609170d399e36385d49cc718947424e578cee23fa706c8ff1b3b19d46fd40e5a27603946ce4e018cfa23fe3bb86ad11aa23fa6d3c67b0d5a234c45e88e50bba1acc38a4da59c660ea48d745a1844616840ec46138c2607946ab4d819c660d5c04d850b1f2535b618983050491033e22a80ce9acf474c4168e0c9acb12bc4514ce58ea22c0a642c14900d5320e14d8e00890b1214241812c90c319044304c7f88ae45c263bc6f909521b3472b4c73917a234a626d06f0d59312e19b90d88ce718243394c4787623d12621c1f921751b162a28eb50d8908de11782371aad207e22d881e803f064c00f452588aa14925d5c45523592ea60d8909c82eb00b40ba451fa25a147a53fc58b14fd2e8e13190b09743026c7d941d19c9607423bac6e90ee92e7e00a8fc4972f0cc47f24ae388aa3a8a075c0eb1f2d2b7e2388ba891bb050c46e47f1805a1fc256ec44f1f6d1cf639e8450958f103c8d44a858afa124422a84f31e4e4134849889a94ff13ec81b4a6982b64012533c3dd233905862e0816094bf05447944a4d91ea013414b820322f1240e0a88f10919f23d40288e66916723d414c900c911309f433742318462115489448818d1222545b0487f882a3eea431c31505391a863508da11b4e1a946b446a18d42359c34f8d6c8d431a8c3508da490bb16dc14f45cd87be1732420cd651b02125c672483985920cf4792483788aa44fa40fc75f1ee5206e31f84590d322172405c58d1cc51ffe2818505089e11d43bf90210cde1a243ad8fd68fe70d34863885907051fbe11185a10bdd1f7623584b110fe2e7a3dcc3410dda1f343924775864e02ac177437d958e0df43ba8add06be2b7a3bac37106ca2b8a362cdc50ae236ea34ac3192095198627d8f211d2a218a2dbc083075e02022d9c45b0ebe408228fc473225d122624480eb014901c601d807089ef1bbc39244af903621043dc4499889e056c457448f888a020a208c41110d910ce24b8ba2884f02540e687df102a427a208ce0b2382431a1f4c4751e0d0e7e1189128863b117c72843018c8a116c80e40598012)) (q (ReplayFast.packedGroup 6 0x1c4c1cbc8eb115a161a1b6c74904220ce449b8b1f163a2adc55082bf11c223a445c883506da3e8c7e7805f03b62c6457d90ad16262c6c31985df07e6108a179cb35157e08a615f8d748447013c2ff833900a601f418983cd037206d40df83cf11f2031c1118b370f7e2c2c59a8aef154a2c7459c86db0a96182a111c04f0bfe0ce4029807d06260f340dc81b5037e0f3c18d88f9018e088c11490d91d061efc0e980c5017a3b042a683971e5602945678acd15a22b5c1798ada872f24b44998943126e0bcc49f42298422031c4a08ad9161e2cec5608b21044a088414f8f2b09ba0afc85681db2101088e19c8313079a06e40da81bf079e031c140807f0452088c5548b0f16762b04590807509ba0ab46554223844606e40da81bf06260c6c74187bf16262c5c4968933128624dc49f854d05e71b6c305422986720c4c1e68281079e1e3c0dc821104521efc34582f3056a35f2179c67d0cf62cca114cb3b15822cc419882ad1b4d013e2ff833900a601f418983cf0f1e0f340dc81b5037e084418d88f9018e1bc485d90b70f920be40ed81d30a7a0314393822903aa029402787f505e61aec3988af3167e2b0459b8733072e0ab470047318d161cc45858aa5163a23ec55e4731856a1cc45958b2d0cfa32ba35dca99159a0e6435d47318cae1b7c15a8f3f15da2ccc39883971c011fd631a8fcf00d108a60e9831b045207522ffc5f30e4e2a8c19c805300fa0c4c1e681b9036a06fc063888717f601fc3fa85ff1d051fd63fa853d15362a745578ac1152a2ad428c84dd00ea3322551c33900a601f418983cd03721bec17c85ff8be61c9c2ff8b2f22ee2c4a49cc93900512a763088b2915a62a8c58488fb8a3201d447d4a9b961a2cec56b8b75157e146447dc2ad1959221e4438f67164d221e4438ab90bee2aea443c6050c222c92419c67d056a23fa3a9c67d207d15362a284c50a991aee5678a99159a2b6c56c8ad315a21b94398854b0f2a146486788fb110e1d4c32b8ad48c1713743cd8aca85e718a4393429f8db61b8459d407d8d7601f422e8e4516910436198902880fb0bcc14f83a5071a01f460288f9018e0ce408686f7204e43640ed8f7b0ed21dac3c787cb0f921cac5538aab1536182c54e8acf16222c345858ab52182084c19882af0c2e20cc47e4aab96462b445838b1f163a2adc36d867d05e22a82553c33921b200ec8138d0300d12a8630b90e48c170434813833921b23dec3b487c90f960b6c14f83171d763a0c30582f3074a0e3403e8c0511f22a8254dca9b15ea2b9c5788aef0a961de447e88e50ce6438c57581fd15612a8619c90d90dee409c7bd876b0e561b243b4878f0076393c034843d077e3f3c681808515422a9c0af8a9915562a945a08aa30c123802553caf1154e2dd40ce8c98954313742648df316290436179829f074a01f46028053018e04341e981bf03722a847b08b85167a2cec26e8b20967b3d8460384dd0a322a9c59e8b750f2a152c667911d1bd52a861e981b9037e031c5508b85960e2b3c5878b110f2a35fc15a8b0a95430f4c0dc81bf15423d845ff8b3b167e2b645908b850f3601d46f3911d19992ffe7b08bff180f2c8c5688b1f0f2235fc15a8b1c97ff14646f287a70f2a2cf2550caab15522a843ca85191bc92e165908aa90a962cfa086c33905b60a7c18b8ebb02192dd6553807515ad2d268568891807601aa305c29f074a23e419c860b088222440954b439af233040468d328c170ce4448860a96832d245a182b516812d2615682bf16912b2e38988f721851fd658f8b190c222ada305c8f9053e0e9482c81268a87150c305448b88be19aa179c339170a1fd20eac2f3017a031416d8f2b03aa112c22690b909151fd614f83a511f22b2c09887f5215a00ec035844102562be65748cf302723442574c145027a3352565c29f02620e9403e805311f20ce48428e450bca394c21e8085119b35d4303c08b19791796729843d010a04f42b2cd090843022c64d43fd89ba1e9c6f243bf887a11042b3429f8672014c1e682e70d6e0be447c81b5037242140df8c05018e0a7c35b82f9187a04f4722842118ae022c617429f8aca1c1c38685e480fb301402988f9018e0ce41d18bfb079a0b9c0df81b503721c3435b87070aca0be484283bf053a0a7c03e83fd084217962a68c8f1b0230fa210d0490046319409e8c3887fb07c434443bf8672014c1d183cd036a07de14e8f87053d07ce2028c2481ab0e940c540a587460894173405397fe014c16585e480a7181c5ff8b75180e07cc19c810d07963d841df8e4d0c1e031457c80a5088210fc21e80d507fa23e4063805303ee3f3c16788cd18521c343848ec715ce15341a68c3e83ef39346138c0505ce159c386854d1929014e16d911505ee1adc1738053045230920f9c60f0c0e2be40528b75087e10f419c81f71e562b2c17b81f303ea0b3c5fd8d9f0e1a3fe420284209597183c37886b716ea10fc795833915f202940fb8607021a0efc79882e7044618cc21240a5867202f4052436d95d22c841b68aca9b3f02f406282c7074623326c0c34d15cf2b9c57884dd15d132567fc8c94985302f40628225119a301438685650a9a323a0f9c24303e645dc7954c27817a03147608c2696eb2ffc5ba4c27962630963198420984722f42ee4bff95f206e40608159215a) (ReplayFast.packedGroup 6 0x5a41548073053904161c882ab077a065c0918b4c81c3439c476886911d61fa447488350c220cbc0708bb907220aac2ef83bd03b6065c17b8b4d0d720d62070c32f07fa0ea45a6835701b2065c35c82f8818328040dd8339018217a40ff81f501c20412063cc0d17ce0cbc0cf8bc5018e23a441a81a906720ddc5d98fcf18061204607837b06c62c145e780c11d4e06342f486b916fa076c30885df1f3e2ee2240c3391f9e300c19790271a0643645828b7d03b60d843088a6086ef06a40cf8bc517ce0de41bb8c0f204e2c120d4c1a916fa016c53c43fd9eae048c607837b160906a65fc8be714f206a4606819f178a031c47587e9066e0ff40fc8bb3065e0de41bb8aa3181e2c145a686f701b20be607f82f887fb067c5e2833717f22f9c53c81a9181a13a43da82f505ee436437e8c0f0fa62fbc28c83fd093634f2063cbe717f21ed419780c714f213a438b86d70db2303c601848116fa0cdc0fe90d88903438c60540c797ce0cbc5fc87b52052031c5f7419f981a2f9c5fc87b5065e0dcc1ba835d160a303c5e78f5720c22ee45a6819f090223b44348a9c8baf14dc2eb4481a1a640a47c18a7917de134c06185370dea1202551c3791546303a07fc0a7019203fc2718bee95470d7c1bb8bcf20c22c1254ec2b107220ef254dc1b91e01129619e82cb07991206252848117e92a6619a83cc81e703f407b80f30e312a5e1d182c707992a560fc82f694fb0cbc1de8e7f070529862ef8bcf1eae2ee2527c67b21d231cc3564a4d89f614fa496cf85010d1fbe81a8e7b01fd1d5619a83ce8d671a24113868e893f1fbc2f783e50051127632286888387127424f81c28b7f1d5433545bd8b7a1acc2df48fb881608c247cc1610b810a7e10d829e9197207c0498ff4912f30dc28f488d8d921ae43a28f1482c313f42238160910f0cd419e820a8cc71904135866290170dd44df47f58dea12823a3c7550eb63bc2398c3a11c510d4e278874b06a51c9e04a84f3092e3d1c43688731c16200c71390528da3117c7e846bb8e6e3b4a307ca9706aa2b12305c55d211517fe10b867f112d17a606090ac8bcb0e940c745df84260aac11c458789e211a47fe455b812a3c822a6c751182514f6243855b0a19148619e821b0491062e2db818a8a3b0a0c7e4440380aa17a420144c588ae1d448cd849120bd0e660fd8630872f11e45264007892a03ec0178f4f02ba21cc43b81df10061ad4058800700c50db6212907c86d7020c02682cf040608ea176c4cf01b6165c2c881930a1e0bb2179c3410e450b661d38b60853f0ebc8b642878dde43fa112c6f12179048e09183548447005c094421d822e317210cc3cb1015075629884a0822f045c63784151902314c35f83030da20c4416d845f04f6394c7258fb1189200e461884a701f646dc24a842514b229840f381df14fa18b452741d38c86119444641d18c7e11b4446411798a6045c0e88c4902d709b40894117882a31ba089c1cd0b6a190422b8e25050e39d2085c05108e6461a062c117208d02f63468788814b1d1c778407f887e19c42ea407da0ca0392029c31b2265013e19c805300fa0c4c1e681b9009e042c10c821d018a02f40898028809f0ce4029807d06260f340dc81b5063623e402780a51d06031405e807f1d9639440b5843f119501fe18983cd036a06e48428313063601fc1128e1b022710fc727407f80fe17947228606814b013c19c805300fa0c4c1e681b9036a06fc47c80c70a7a044c37890bb216e0be484280a503a601fc2f2860683a7074c18d822503a9029619c805300fa0c4c1e681d3037206fc063853d036a0c6c47c81d5014a05ae84285e51ae9044e19c805300fa0c4c1e681b9037e031c29e804f079e1e3c0c988f90446044c0b58bd917ba2dc428d82f282d7013c02988f90a4205ac5b78d75057e2f6a0b5c6e1009e148419c805300fa0c4c1e7878f079a06fc0c988f902d62da426e8d7516da0ad415c858716ba2d5c4568bfb1f9e23ac5c3871282d7148419c805300fa0c4c1e681bf11f205ac6ba82bf17ad05ae029833900fa0c4c1e783cd032614843c782f28227013c1b782d90446013c19c805300fa0c4c1e7878f079a06d40df819304220a7c6108b83144a2d4437f86db06620e64089860f018a02f45898c1f0c0a439447088e911722074428883501ba306c1b582f703b63b047d184c5011615140b5436b8d7a1bec79b8c1d07e6177a14fc04f0446146c19c805300fa0c4c1e7878f079a06d40c9829f16a62d14179c4dd072e043214fc04f0446044c47c8053067201f418983cd036a06e40df80c70a7a146c14f90851a210a7e47c8053067201f418983cd036a06e40df80c70a7a2be4093812b002e08a6220806a8447013c19c805300fa0c4c1e7878f079a06e40da821111f2031c1118c1717aa2d3c5bf811306620dac5da8fcf1826184487388e9106a305415f823903b642b48428d0884470ce4029807d06260f340dc81bf018e14f402788f904460dbc5e84223809e014c47c80c7044614741b7822917a5088e1b78b66809f0ce4029807d06260f3c3c783cd037223e406385ff009e088c3a4829f161a2ad436b90e511d2235458582bf0d5e2b2432b8fcf16110a7e19c805300fa0c4c1e681b9037e031c11187490a7a013c2ff83cf0f1e064c47c829f06da1464179851909ba))) (q (q (ReplayFast.packedGroup 6 0x1ac72881b315f63382599c9e9136226644e38a61056a35041a682e91a0e05346704b31868a3852597c9990582269a596c021088a021c012844b025e113459783b9165a341c312834d0d1a274c4cb89d50cf61202597c021088a021c4f48999129a0ad403a8ca6965b0ee4683834d13ae1ecc4ea4b2b887e006c13e806c96530ee41dd8d209113113421f84450d1a1884335430b86160cf458f8af911120f3a593c44d087e18ac337488991122be419e831304912bee17489b886170c2c4be8b27022625dc3cc90d712f10c2e1858af91d010c2e5938b1f02260f841858303068225e44bb879912fa2bec20e863a964f044c4bd844d087e25dc33587a50f5625e43dc897096272c8c589897a964725dc19e89e8963f134c6ca448f8042123a589c7a512f12b061838e4690730f941f089e71d0a25a2391d17713f91c861f283e114523a144b947118aa612fa2e2ca350c1228a2269caf9022620e426943d5889a0f9422283e107a9134e2f985c515f20f941f08a331d0a17bc18383130e46216c26983cf13d117163908b1f0b8a044c57c871110731a946b1424b83f6092a388c1130be62b043908b1f0c0a176457c8a2b147627a4388833d1626318c41c4b138226113421f84450ce228f40fd87911e7a092c51f8313043602f2560c44d088a41a458948398cd226343798ef110721cec4d3825513a91816560860514752c7e2f98723163e0d044f4860112d11c862f9844d087e1c845914b258bea17ec4bb4b2389a617162fb85f51475134e1da8af9022617142694b1f868a1c8a269c5f307c628ec5648a2d0d4a2b343348c4f18a2134a2e2c3b50be6044c1f1870f0f661c443ce8ac9145628fc33487090e6a472463185c4963b1c2458dc7351de12c660558cd883eb07d44cc4b178dda174a58ac41b12d52c4e1f083e50bd631646338c690bb61a6c5194b1191b60812587ca350f3228e2586c43f1617006c0364abf957e28ec51986058c0a25da584cda3051632ca391c44d087e39b439186ed0cd52c1e18186bf0e452c1620d89fa95f7113421f83e5088a2fa439a8e7c95f3006c7d84af5947a26fc1b4837513aa27a41d089f295932b2451e8a3b0f5227a2578c021088a0b1c0414aeb95d6288c51287a514412bbe4a0893d0f4a24fa576c3e118312bae5758a3d0f622902575c7ab0f4e28ea573c9f513fe1eac4fd4adb869a342a56ccacd147e1e7451d4ad793721e8c4e24ad5932626343cc898e959b2b343d087b314852b4e3cc89ac959f2b3c3d087ad14892b3e51f879714792b364f7879913d52b2e030892095932b244f687a513d52b263d987ad14812b163d98a2293e70d041e844d3a3921cd42e2419f867a067a268c4d309ca134450c44d393fa134c4f941998a4a3e040cc8f1c957f17cc1f28ac512ea183430b8a29157e28d2562c3e50bfa18042fa8979157e25ca560c5fd0c0225e255fc6ed04f12af610f85f086ef1bdc1054113957a37841f08d9b087e006c036826106ee094c6ae8db702250dde55e83771a72366c6bf8023011a331a55ec3771a72006c7d8808f1afd2aee00d8fb107a529864e3892f14c20d9c68189b095731bf417d4ab793620da44e34ab58a66030c2514aaf9296273c0cc890e9113113421f85c911112aae00681e886ef064c21f801b07c2366c6da8ecb1ca201ac6e78cfd06ee346c555872685130d340e6828905760ac40f490c710492aae2048dc495530d744ec4aa79ec20342552c6db0e251c9e09c8726954728142748a0c8e4f115401a872689d30f8c1f084e909a6245483c8a0294f31334271891694c324bc4e3836f13d920ce1359154903b115484747d388aa464a30dc70b0e0e186a2a4c5490a962fd2308c45500f22b8a2efc7c905e514be2498ce68a4337a46dd91b719e5136e24a8cf2893710646c744819ad60a0c65b43fd802e0fee29a852f20290f5618985ef11290dee85d80d084f3174c13c85ce81cf039c1fd4187830e42fa1bbc1491a710a7e1a1829e860b1cd437587bb0ec90be61ce883285ef14dc79642ab86520e0a0ffc73b0ed507d64d587a9135106a61d283a30109068636d8fe6833f0e8c16483d4832f0b24290416986821c92082c19d01c301d464f40db899e036c81140c78bea293a060c0c717ce30340608c0f01c22c14082853117de1b6c6058361179e3d5c5dc8373178a340c5be82ab07220cbc3d98aa111d223b441a886909020ef40d08a78820b03046078361179e3d5c5dc8373178a340c5be82ab07221cec197810501fe302c601838314fa23a40d08835090229e2070cc0d17ce031c0608c0f0a6a04140709027178a0d745e78f570e7641845dc8b4d072203fc6018c0b0566066c53e40ff8cd2321a070cc0d17ce031c0608c0f14f203845e7835d178a340c02d8b7c81c303046078535020a3d5c8308bb9169a03fc5e28d0301c22df2082c7b3181503fe0608c0f01fe2e747c18bef09b61bd48958bf481ff065c1c8832f11da21a41de82b31815030619787a906f60dd41b18b05178a2f3c0608a7901c22df419b818d03f2032417b8bef0d722e741ac88eb169a1fa407f40e1865e038460186fb04020bec0648bef173a23ac47687e910d204145dc83fd169a03fe06c819701fd038619790e711c223b440e886901c20c1c182810517720ff45a68e33072603640cb8111077a) (ReplayFast.packedGroup 6 0xf8439490791c7a189450d89ff146e132c1fa8d888dcf270c0b487ef145e1b9c08983e307c225ec0f28d4d1a9624d41a38287141e1ca483c8d491436132c24989ff05de188c4248a3d146e24de45c86970e0524d61f18887116f1bbc25048879242006c0128a0f06f62c623f7c3e50fdd1a4e08983e507c61a4c10086ed13862b3c442ce6915511a4e013801b004a3d844e1820b068a221451284f71c7a283c4ff86931242034405584e119d11a4e08981bb0d26090c594488582261edc51e47ef8dda17523d4c1690ed1197e3d4865e8fd705a430c811281c3066c07047a982a624bc08987a9127e1ecc49e47a982a624bc3d4816902261fac49b87a3060a250a3f5c153125e1ea474789050a6224cc012801b019a112c21f83e307c245cc7b0830912563cdc0558935099e33a23d4c113089610fc00d83e3004a25042a087a9127e0a1c7b086ef0eab032c253465f82d2044c3b486191281061e487805b12cd054e0c381530c2706f426942b3947628fc3c88a3c82a70acc0a9861302d2044c3b48619147a28943cf8a448567061c0aa84d282a7061c26981b90362064c15985f302d2044c575876902a614dc74187a70cbe288c4dc891912a6281419480d909c61d5232fc7b11382247c32f8a0c8f4f28844ac891d1476282c4df80d9065213743aac0ab0fdd184e0c38169060a0d0421f84d30372044c225801b004a184c85d84f70a72034430c89c31242283c32fc0ab19cd184e85b82b30486184a190c05b12ed061e21f801b00da0c841e9843f030e094c32f90bb15e9197e21f801b00d60c840c38a3d02262bac51d8791147e0e9c3a090310b91184e013801b0682463a0c3c1690ed20f4c57882cb087e006c0358e451f8a43446d2818720d6197a1bbc02700361bcc1bb432182d2044c309879b13e6044c0b486130f361114226906918ba0c841e982b307c20f441848b0d058e1a3c39a87650de610745bb465f9a4e2b6c557432182d2044c19083350c261e6c1e8432182260c840b486130f36197c1e982b3076a0f4483d82470e9a2c4c350c05b12410c860b483d31a520c845788cb48643044c0b4865f07a60acc19087550d411e6e2268445085f0e8c2174755804e006c123820504d23532350c16907a6044c3098d29088a1134350868f074e0f42350c2971969197e1e9816902260d043098b0d089a11141e882c7085d184e6cb86971b3116f632b898889a710fc00d806a864326444c787a513190bce2ac8e6e83670f4c089843f003601ac7658e990ed206ca159c16902260acc1908b0d058e0b2c0b481131b2a0bcc51e874d1b2d0bce22683e5088a0f841798a330bd61a3c39a83050eca1bcc7b1432182d21a841e981690226006c76587690c3228f2179cb250c0a28ac37682f28567365c34f8d94855f25ec4ff8a2f0c26270a0faca2b0cbe28f20b4c169163d06ce0d981f5144e1e4451241f58f361e9c52241b39482290c3ca8a2282d30acc226843f036619ac2e3816903660acc57c811315d610fc00d8e9900d506ce21f801b00da0acc86b8af905662b040d9822b0cd23fe426986510226113421f83e5004e006c22283e10c6607d42f88fe907463c943aa830306420cfc4438be90e320abc5188a2b0aa71e6451642af87c6079437385bd1a9622dc44287eb11c60bbc05382af0aa61bd42544719937e27043cc89c48aa72834505879914210abe05584930e32247a0fac1b3045619a47fc82b30aa62be4226843f07ca006c222802507c20e9c39a8dfd0eaa0f3c0fa8303067e2fa479680d1133a0abc51589bf123a2b2c505499d8036009406889a3132a242c4ce8acb83ca2c62447c48f0f2f018448842b38aa60acc8bd81b283c347740ef81e1137518764f6811307c60f8456489e90c3a1eac3c989e713c627bc1fa871113c117264ea8369137d154e57c8d62891f27743148ac885672be41598d6285fb044c3d48363091e1d044eb42e5959627fa159c2bb03650a8e2668a1283eb009c00d85c9041506ce15981b303ea38547b08303068a2594172835d12cd06ce0fa82b303662c7c2698113089a10fc1f283e307c20a8c17e8dfd076219bc319901f1eae340c2a285b9065e1ed43d98a21017e154c4ac8a1701ba213c2eec1d5141516e64eb835d13810c2e0dd810685fb044c0fa830b15b10a8e0fa830b02262b641598b1f07c61c2439a8c5d1d1507d6159830b163e2be4089844d087e0f8c4b482a3164e26140fa87090e6a19bc2e48e8b188a098c62742a3861625a4159811313d20a8c5988acc85470c2c15989691a0626c433489e50dce27a40d984d30ca2044c1f283e11bfa0ec44f382a3203e166c33a85b9116222e42ee82fd05fe1e5c59889ea8f2f15141f187b113c6154c4f0884f13be075637a81d485670c2c58f811305661204564448f94861e5c52042b38616044c247896883670c2c08981b312d20acc247c97b0f5a25da159c11315f20c2c0d98969091e1c1c4b186eb12ee1e84159897d189e2c6a247c96912f21ecc4bb42e58e0e113421f83e5088a1cec5f491b483eb2b344f441b386162c7c57c81130366222424081f5091e0b92240c44d087e18ac33542e589020a2c1428ca683672be459581b31ada223a0d9cb2b02262be458f830b087e006c596806d18962be40898b3316520ee46a081b30f6e0b920d9c43f0036)) (q (ReplayFast.packedGroup 6 0x100a116c3a722dd01863a4806080b309ac11640018002016204bc269012d0d3e099834e8f57115477f41c188e24402081c10303811ea670590ae8f2f11043ff415d806a05723cac455209912ce22c84b28f2711648d9477388862b723aad1811db1198609b8a848b131624330411988b20462381c415236d1b0638386c08de300bc78546ef806a4662372c3dd10a51b861378bf28d270f941f08e6280c301841bdc3e108390bb60f28a3085670084222833f21650186349837b00c20bb421f801b056625e4311c2cb00d90ace030837b00be27f2030c2ed0566044c07a837b0c460e9c15e87a513f60f4419f8b2300c22472349c2ed05660f4a311ca430f4a28fa2acc05b00be244a1bdc2ed06820acc07a83d1074e0e847b089c506d2276a0f3c1e112e625940f3896085db0af408982ed06f60af42ac89b10dc6044c4f4869313ba45dc71e86290be6188c4b489e513ce0c940f282150cae166c418869d1eb51a4e15e828713be054c1f389e511b61bb44b490ff0f2d18760b38d008ab33d841bd453387c60324299869285e70f9c4ef42b3857a044c17982b305db278c3d589e8856703d415e82f313de0acc143871113be278437084d3037624442ac858b1ec226c419380ab05d915660dd828700360094553828713be06ec48884cf02263d844d880ab0e9e33fa179c613056603d4179830d074e0e8405289db0de20da44e242f385e60acc1a083ce85e7054c089801b07c2134c0aa8fb105e6107457342f38e9e1d342068db8856715641bd81130f4a2bac15981bd05e62f94577836f13a916ee0fc82488ab30af44f581130ab203d45218113127e2bac1798be506de275a2acc1bd15d513de02d891e81eb044c3b780f505de0aca052c44d08960c5c1d080a486770f8c44c42fd87c244ea177c7990f26290207ac1530226009c00d82fd06760a1c1778f6109ee270c3748e410f7217cc51783e701ea27fa27bc11306760a1c17786e10f260bf40a98027003639043dc85f30d9627ec07ace3d0c46082c07a42ef941e1e4c50540f58ede1114226868902a6044c07a8a2f147a270c4bd8a37064a079433b87031ac222ec24a884b05dd03d63b78445089a1a2438087930e5a26fc515897714660b5c0f2859b042a03d485c8a1708f61fb4458874d0b7503d64df832505ae1234380801b004a034448e80ab0eea337c66e88490ee603d4428433b86761e4c3ca8a20867728f43cf8a2485fb0af430e8112857b0ed40898ac905fa0af446d86ed12f643fc172862922ed0af617e8153022628bc2ac8a3d050e283c37283e713fe45dc71e85f30c4625ec7b08a3706560af410a89c30b36079411c8831126e20ba143c01b07c6009414386ef09ee1ea419d87548f5b280451883e714210bf617e81130f5a3d8440547a987c614cc45b46cb94560f9c50546938dfa12a232fca0b015a26fa30ec9ed0f2627a230cc2af0c3915662ac8a3d0f6e28922acc7ad0f5e2882247c48f17310bce2258025025a0bcc09444cb8dea0f8c25043f5899a244485c89e082a7054c0b4c13109a5054e0b483f50996197c0a981130ab22b243d987b50a6a28822acc16907ea132c32f81130ab214d43658a228ab305a42ac437b9592044a106c3e5220d05a61fa84cb0cbe05a4089820d0a6a0c14157c37b0f6e1e84513420d855e0fd432f81131ec2083430c8692841b009c00d8b1104190abe15790bb055e0fd4265865f02d2044c2ac85350dee39e424742af82a6044c1578ac9055e0fd4265865f022614d4394c6cb0e4b2b1451046cb8f6e1ed451d448f891e289c3ce8a22891f1ed43d18a4286f728fc3d18a20855f0abc375865f099614d41fa816902260dec365876486f71bac3838ef1060a1cec56b835d139e1e8c4ed42af891e169c1fa815302261c944e1872906f60abc1f0897b03ca169c1f28acf147a18d415e8dfd05a635021bdc3f502260f941f18acf06f62212394c7291c7a25ea394c3f5064605a408981e51a9a1ca46ab8623147a28dc15e869711cd1ca6089869f14791c961fa81130c331eb4405448f87ea132c32f815302d2044c30c8ac90fde123a30cc3e50a6a18641a88a1f0f6a28b230cc7ef143e1e8c1828a30891f28bc3d68a2a87eb054c0b4811307ca123c1fa85d50fde1bcc56443f582a6279424784cb0cbe054c0b4811307c227a430c89ed1592195c6c68d4d07ea25a40f290bb13610fd60a9811307ea38fa30cc5350e4a278a247c72902a618644f289ed02d2044c1f089e915921eac3c9865713c627bc6c6871113c21ea47b0848e8f53009c00d90ca8e53132c32f815302d2044c29a89e313d21c963cf87b113de0c144f546198996197c0a981690226186429a86f30eca278c39a861d93de1e7c4f4461982a605a408983e51592236c37690ff12d2223c2e744cb82a605a426587eb0ed227b21fac6250c5e27a44f389dd0f561e4c1fa89e313de1c444f0448f8226009c00d8619091e2774317820a8c33009c00d861d07ea082c31289e6899705a4089861909951c461f183e10e21132e0b4876909961562373c6fb0ba9156608981531591063e0718559031d1386350897a8997197c3d48b0d0d2642ec34989c306461b9c1a2872506f705a43f78a2f003600943778a0f09962484443837b015633b42d78ceb0c5e33a427089fe89971bbc507834507c6) (ReplayFast.packedGroup 6 0x32a403a895d031e13a43ec418f87c235bc2c68d730aaa1e246bb40e193da28f415a80bd01c225740c78d228f1312c450d418f834a06ac490818f14491c8e4d58a3d056a11140108083017a0cf4654807512ba0f3421f801b0e3b06c403544e98d261a3451b84df8cf635f226acaa309aa138c26f8a2289ab2464274891e899f135448b84cf1229135638e84cf09aa281238eca1309be280a371c44b07c611141f084bf1e6e03bc2b346d784364232354c32920aa3e0a32cc3e307c203bc26346398dc61b5c4e044cf899e132448c45f9887e006c54d806a8bcb19fc81f45198a3206940d389e28a3324440d5891886ff217415042bd9ac616d46bd41f58a32181a0afc2bd00c227b207ac06101ea291205ec15f07ca0f8405e85f31d0a07d41bf85e50bf118361ba89ea8bf317cc17e85bd0bfa1c8a2f2c37f03ea0f841f2815f017a17cc742820d227617cc2de85f522ee27da2ded17713f1152651789e506ea26ea1bfc3e107ca057c05e85f31d0a28cc2a48a3b041a28ac2fc837e841b113421f83e50c1a1bb40fd820c8a930f841f2815f017a17cc7428a330c060dfe8bb89fa847f26fc1ba89e883eb0f841f2815f017a17cc742844d087e45dc03e89fb13f217f42fa89fd13ee07d437682c5041b19c42e741f593f227ec222844d0d1a266c33d8d98817b057c05e820d01ca0b1416581f5047e0aa41bf80bd041a03940fa815f059601842a4865713d20dd41b182b3105e27522a4c3e1083a30644fb420d82be07d411f844d087e02f433582a9003601b416582c506fe08346cb437f947a28bc4f689ab057a1e3c1bf8a4f146d0dfe15e878f07ca0f8434985f1148219d436c832f18990836226843f017a19ac00d806d02be0b14165806b03ea1114030820d0d1a1a3c34986270e821f641bf837506c626bc4e489d10a660f9c4e5437f87c245444ee420d82be006c21f806d05960b1405e820d00c21e3c0fa823f05520f941f085f106fe27a44f38a4f13c90dfe1f083e502be07d411f85f1003610fc03682cb058a02f410680610f1e0aa41ba836305661f443a089d513a2293c4e942b38c5e310c13ccaed13650836030899906ea0d8c4ca8997188620ba0fac44d087e02f43358dd902be07d405e820d147a28ac16289a707c20f947428445089a1a34010808316120b2c4f483df03f2202a106c445089a0f841f2815f1d0a07d4162868d0042020c16580bd041a28bc51489e5134619ec668807512aa10fc00d806b02460d8c4e8420d87c20f940af8e85087e195c51b89ab0cf6368c12983de83eb02f4226843f0cd63764072c0e5132216f44c640e583ea197432c8a2e817b057c226843f07ca11141f080e50f1e0af403080f513da291416582c9074e19c405e8e850b9e1a3435c8788817b113422282430c42399c05e40e582be0f84072820d0c5a30644fd420d947a0f9410682cb04f227a437d880a841b28f4226843f0ce22634106837f137d0396159815f07ca0f8472d86390bca09e436a841b07c20f9474280e513fa15244fc45e5889a10fc1f08671041a368489d917713fe17944c3463982be396c159844d07ca090c310862d15da27fc4fe89f90dae15244c3807f0df617961bf89b28a930aa416582c513ba266c197867b0e2a41bc35442b382be0f9432882b3048618b42ea86fb15da27fc4d9865d130e0b2c268c37513b90ace32883e1021e07ec8bb80e513fe19744c3415f9062057c113c3e1083a15620afc7ed00c218e41e58831044e17cc3c782a908960f941f1844507c242e40af87070f9a1f0c38e8561043a0acc369872b0bca134402f841d13e9134626885488bcb038c2f24549887e006c4ac895f05f2251c163806c89a306741f0805f083a1524698415fa1721fb40308639079620c4154844b088a0f8442487cf043a1c24159805f1c9a041c20e8563200a27d4268815f129d212631c87ed00c21f1485c83cb089610fc00d84451c9a041c2b58e430b251f0633d8a388e3f0dd41b189ae8c731c7c11387ed00c20f841f282d30fa237f41bd86388e3f0aa410e87ed00c2089c16988310be61e3c1f283e30e0e1c74369872b0e3e1f04424837b00be2774500839507ca0f8472b88ff1b3a27e2424c3e1083a1f5602f89fa8e3f0f943f68061044e1c741f187d51cd20f841698dfd05aa214c1f287ed00c2089c38e83e31cd2271c1f082d31bfa1c7c16a8369109226c2429c0610e3e0f841b18375135e21267e78ed490630f8420e8c1912d520be3a087d08fff195c6ef47ef92ca0dd44b44227844e17ee1f0807d1629089e3f680610f1e0aa4226843f07ca0f842fd81db0fde1944113866b0ba6183436a807d083e27ec4fe90e511d2235435747ef8bf6076c3f6822703b6043c1f0807d083e27dc4fd86571bb117ee2fd843f04a517ee6ab82278fda01842fd844d087e089c3f7810f0c1a2afc33847ef94561804514460d87ca2c5a113c7ed00c211341f2801b088a0f842f785eb044e1a3c16987c31ec63ec408745fb889a0f9422283e10bf6183442d8a330bde17ac113868f0f860b4a3f6c97b0fd70f8402f841d13fd12ce0a284b2814b0e9c05246198ada1862274c4dd09d116fe32485be8f7309948de435388b20d4a0e9c3dd03a51bbe07c86ee8667115c79141a1866606823d7c7cb21a1177e37585de8c17121c305440388e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c340fd8021032e195c4df838106d224f417789d4832f00844dd838106d2065c4e882ef824607da0fcce850319067e03f80e1018e067c0fc865d06f227a211fc5f30c062c120cfc12f01c2031c0fd819e836f0084222837e825f038432881b680ff0384097807e832f009c00d8021004a24e432b893c831f0f94373407f889a0f9407281fd0df601fa097c337014a086c05e85ba81c3113421f80e10cd619c409783371f9d04be21f844d01c2031c030818f0cd604bc3e88741032d07e64c283751301038607081b7817a09fc58641978e3e2ada0c7c0e1032e0292070c43f01c207ec58540e1818e0e64177844d087e19ac0ed80a5043602f42228409161a07e40708693112a063c14e40e180c20f941f087d11bfa08fc07081b68813063c1504399889a10fc33580a5017a063c74442ef814a02f417782f1874617e2177c343089a10fc3358c81014a086c05e8021088a0bbc383829f0102218c72942ef889a10fc3358c81018e0184052821b017a00843e8870907620a7c0fb41b78a921b7c030878f036e279c4f589b11bea41d415541b794c606dc1ba89c0836f1b7c030878f0e2a0dd447489bd111637d20cfc0e503f208fc32b8548831b038451985f7145503862e285f50bfa28b2063c37b07c20f9405280c71bfa28f407082c113da0ae44c880bd13fe42dc1f0807d0732065a063c0a5088a1134063821b0d12063457689fe81e3023c69340e1818e029410d80bd089a11141f080e10d12063407840e1817a0f8407080f193fe10246b740e1814a02f46298445089a031c8348675147a10fc8bb85f30c5a18bc3358a2f14821b64078878f1af60af462680e51a860ca407040f18762044c575871101e106361f283e1096103c610d8021004a057c0cf833d037e06dc07840c7947a029405e844d087e0f941f08dfb146e031c33b8a4507620a940c6866b05de008c7a28d6885df28f405e8699031f008c6cb418d814a28f40c68445004202f405283e507c237ec51b8a3d018e19dc52283b1054a02043848c53053e248402e89ff0c5a106a063c0bd1afa031c51e80a5031b0ae4160899113da07ec0cb40c7947a029410d80bd018e0b0484689ec81c307e44e140c7814a0f941f08dfb146e28f451785f5089a10fc335821b017a35c46b58d851b0603942da915b1a8a27640fc89c3081a27fc3178a41018e3bd452240c785de0e6c39982f11f790296226844501c21a3c28a80f50f1e029409780c7089a10fc052812f0cd61114070868f0a2a02f40c682b1031e28fc51c89ad09be28c20c7c0e1088a11343478515014a04bc0c682b1087e19ac07a878f017a1cb40c78555146628ac10b867f0bca166c6b58d8511fa16b46114555817a111422680e10d1e1454052812f087e19ac0c682b1031e083633e8d7c831f269c4d289a30cee08320c6c44d087e19ac222868f0042020c05e818d031e269c4d289a30cee1ffa0c7c4450042020c05e85db146619fc38e418d888a11343478a3f0aaa26b2052c0e101ea1114226868f0a2a02f421f87d10f9e0294335818d031e28fc51c89ad14620ad426fc67b0419063e3c784450042020c0c789a7134a268c30986770cae334c6c2808d1a7d063e396818f146628a415a867d041b195c6c2418f842e19fc2f288fd117a063c51d903d1455063e2f288fd117a43a451685fd05f1063607a878f018f28f44d58a37145e0ad406340a5888a1134070868f0a2a02f40528a3d1356063451b40a581c21f3c3c78445089a1a3c28a8021010602f40c7830d071a02941d083a50df6083426f8a3f031a28e226fc51509be28cc4ab82b50cfa139603a8cae89bf06342e4420d934e26b44d489a5132a19dc81785fd11ee3ef20c7c33d0c260f320c6c2b509bd04be315820c81c303841d3815f0f061e041d6802508960ecc09780bd0562111401080831a1235f46548d7702ce1c8c4a340e18e1202f422683e5088a0f8407080610f1e063c3e287c3031a19d4346877b043e17bc2f986270c4222243be8713056a26844d4899b1346139432b867320de1a9a389c0610f1e0f941f18c530d5a35ec36988d30cae1b5447289f7143e28b427287128efb087c1f283e10bde189c22280210106269c4fd877d1476288410f83e507c217bc31389fb09ca0a0c6b9477d87c232e42068cb0831b03840c7818d0f1a3d0c35c84450042020c05e8789134e265c3f6833d057225fc1b48a95132906360708061031e1df43e689a7067a02f43f682b912fe0f3421f801b00d639440a4818d206626541b489968fdb0cf405e843f00360f846b78d63079a10340358ecb1ca205246ba8ce30fbb1c9c68447cd888a008404180bd0f13176c38e80bd088a0084041872385160a14654471d887e006c6be8cc5011a01d469b871d12b1176e2228021010602f42aac2b51afa0a2c654451587ca0f8455e418f8562063c05e85148813358c2048d728a2b348c2228021010613a60448ca889a3087c258c6270bdd0ac659782b1056a27a20c7c0e1088a008404180bd031d120626889b2831f0184226844507c235bc654818f0fb21a4c3468d7d0516269c4d285db1af218ac24089a30cae35ea0c7c3e11ade01246b1806107c615b42c6858f1ae612fc6bb8d75081212c47938515133e01d43ee40e1888a008404180bd13561c8c070815f135628f415a844d088a) (ReplayFast.packedGroup 6 0x15c11680e5032e1b5c0ca848d0f1e03940cb870f0a2a015c116833d089610fc00d806b00da06cc74c83d303722ea46818669206e064c72884d5031a1e9c15a8840832f1c3c02b822d05960b2456a9117032a09544ea879913b5065656989a681cb10fc00d862301c9063e0c787c1147d063e33e867f146505a686b805681cb145402b822d067a00842228f25079e020c1d290d7147628d452189a912b619dc15a84e4817b06fc83d40a580ae044c3df87cb0f9202942f980bd12fa25c44bc84dd154a23ac45680e50326161403fc07f0a962512072c05702261f2c05280bd12e21f244bc84dd0be625dc3df897d089a1114072868912ea19dc6e140e582261f2c4b887c912f2137455288e911aa25dc3df897d07ca0f8407282a90d5a19d433e8dfb12c5039608989770f7e25f41f283e101ca37ec4b184090419039608987cb12e21f244bc84dd154a23a446a89770f7e1234226801b088a009433a879b0d1e1ab415c8961152e2a6419f80e5121203440d380ab19ad02f602b81130f961efc2268445067a02f40b4870b043e14543cd868f079a0cf4246801b0042111414e80811c0606d40d882e118ba14ec61a4169822602f419e80570f9210fc00d806d02d2092413f831b061e1d1a0b4c3e102d1061e3a3827e82d307ec20e8630817b10fc00d8622814b015c08987c90f7e10fc00d80a507960f0405e84a500d902f61f083e501c217ac4bb897d06f225d433b8dda814b015c08987cb0f921efc05283c9078617ec1f083e501c217ac0898445017a3d940b48187031e28fc5108a3b146628ac26e8aa511c222e42ff89a7054a086c701802318cd063e6bc847f1bb1061e187825082d3015c63e8c7b0e8d02f605e8056814b0f841f280570f7e03842f587c9014a3d9405ec6f305dd02960108445168616dc1e6833d0bf501fe2a285470cb225ba030c023025d015e02b83e300c21bf42508e45094d018603f8061017a0f8420e8aed13e235ec02b844d087e19ac338820107c21074576801b030e01ac2f490bb1226138c4fe407f8ca2015c03f83e1083a029457689ff0cae19744fb8169130d061e05e80611ae505a6100818e822b277c0d1893281eb24540d289de81e7288c58089a080c3015c03f80bd089a10fc0108445018e106c19a80f312ee0ae4204896107463f3c54c866b12e601840cb896706de0e645d48081025d03ce20d805700fe031c19a80bd057e0ab44d383a3079a01844ea80f306de0e62079c41b00fe031c05e8057066a0f34225843f004211146658ba9037a282c040853903ea2882030c43f00363214719405780fe02f42268021088a015c063841b01ca0e041b4839901e60afc15689d500c2269a079c07f00ae106c072838107320da406380bd089a0084222897712ce1024030c3a100c103964b282bf137d01863a08123010207dc35982a080af03cc0ed80e503ce17cc0cf807f017a015c4bd897712ca25e431c87a506521c5447488eb11aa1fa4030838106d2249c4b383a11536242407a81950246251207ac3e50d5e19442ea8e670df20d644b688a71289018603f837f00af067c02b8a41138218340cf80571482018405e80f50f9e016c48f81bf20ee17e207ac19f00ae02f41d3805b0bf2247a02bc05b022a015c0f385f3017a067c02f80f50fd618e487288e11d3e044c1f081690f8a10744fd8a011d0e0bc44cd416986f6120208ac05703ce17cc05e819f01ca017c07a87eb0c72439447488d502262434489861f022a1f141ba8910822b246c48e89230cee1ab202bc1e70be602f40cf80e500be03d43f5863921ca23a446a88eb02260cc407981db07ca0f641f087d90f9e0e9c0b4890d123a244c0ee81e30c3e246c6b186af189a35bc02b86510ca6196c71286750cf219ec2ea8e67004621b437c878d19521fe443c87db0fc224542a29071224e11f408a872f0a2613e20b4c0bd0bf103d63c78ac915d6018407a83a70d42057e0df8e1081e7057c07281e7033e01fc21f801b07c20cdc079806b02d206f40dd87d106fe061c20e82e482d310fc00d806b00fe1f643e781b9096103ce03f819f03ce039419b815f02d21e3c05e80f2896313840c3c07f06d21d040c343378be625944df89c31382017c5cb89b311d2187c41a89bd042a3e8a079c5f301e625e4520805b00be0c9431c891f13fa187c51a8107042a029c42640f38be63ef436e832911d2238c41a884b2136029c19b837f124e204448480f301f6349219bc5f300b6017c7d18215020e244c30f891a82bf067c03f80bd022601840af80f515d625ec1d3805b124206fc78041e7817a067c03f83371ec6009c00d820b1aae113421f866b04fe079a20dc07f12f60afc51e4409857e0ad44b14399924e0afc49e437f8fde25ea1bcc60512ea28cc30b8a34866f0bbc35c83e122ee01f44ff89b306ea0da44ee8a9f13910bbe1f282ee833f0f9407286ed033e0bbe2e98e4b0b9d067e05e80e5087e006c035807f0c522bb44b589ff13660da41ba89c913ba0e8454d8558832f25ec32b897681cb01fc013801b0416113421f866b017a09fc072412f8116330a072c07f004e006c105844d087e19ac07281e71ab10386226801b0042111401283e10d66127c34440c7818e25dc15d89e8818f0afc1608968814b1f544bb407f817a029410d80c701c201fc097819f0746)) (q (ReplayFast.packedGroup 6 0x2a8c85c80e481cf1ec43da89e881cb137415140e1807a1c944f140d993d61ec44f440d78e0e1c2424740cd93c2151c4f7407f80fe25f2061c6eb1639029602b809987c6075201ec43f003600f4035405d87c6177201ec0990186029402e8057007a281429b8abb0ed1030e0528057007a0f8c3e580cd140902f606180bc814b015c1f180d91c8a1fd405240d3924602ae02d897c814b006c21f806d0ada017402b803d014a02ac3c787c914162a8c50680d7074a034c25288fd12da239487140d78ede15b4225844501ad03662b6805d007a015c22584451d0602f44da80a50ede02ac3c787c9154628347c188e11d3e034c06bc9510ace06742a58d3081a741844e590c30a8a151c32c8a02815700f406940a580ba015c01e8a110f7e044c55d80ab0f620c14506405d80ae00f421f801b037a06e40d88e511d96052405e8a05122a02944a88a05089611143b785670a9601746c98dc71a261c9c67a40d382261e7c50540bd8dea013a052c03d00ae029416d8ccb0dee2c7450840a580ae034c0d881b9032600f405e878f0f7e1f2449189c5014a290c40788ed21a502f602b80bd01a706e40de83e321ae1354066c6f50a6e128205ec11300ae00f405587b121ae31bc5068a430dea2c72055ca0b147e1cd417b40a59422257c49186f5009e03641938e728107016c4b6404f87c614dc254403d814a00f402b84d3204e089a01ec01b091a009401e80d3009e14ec041893d0cbe288428d8cf2807b013c04180a500ae10fc00d803d019a1e3c3df87c9017a26fc5108a3f14760b5c19280ab0e02043448e88ed067e06e40368a97134e084c1ce885701ae0422066c083014a040419f81b90d2203341e8403d80ae013c04180a5014e00f405ec3e50f1e1f244df8a2114761ba426e86a903b602f40f280e7145500f600d8025091a03440dc833f07a20c5401e40cd874611140108081009e020c4d38959020a288201ec01b004a123401e80d0809f02642468057003600940708e8301ca033418a804e81c3006c04180a5091a009406980e10203016c48e40e180ae1f2c19f81bf1d1902f64df81df1319020e02b90d70105026602b87cb037a2aec3d7408381c217cc05282bf00ae020c3e58153022e040404c815f13820c940b4805b017a247a0b4c3e507c20c4c1c683a30f360e941d389a90be2256c109818f00ea0a3411c415f8132029402b8083091a039418a804f09ed039674187cb003600948188e29037e033204cc057014a020c15f87cb02a6045c07085f30202044c24683310db61e640af81690dee3a0c86d8335163a039457f9081032a084410a83a3161e40c4714870b013105a63e589c5074e407c05f8e550a8a05a20afc05701061f2c0898799014a0afc0a9811701c217cc08081970de6057c00d843f04c201b20afc5f30f9608ac0af83a7045a407c72a91b10a8a069c05e8a78834f1b6c81a8aff210223844cf82ff1cca12da0afc11301ca264c81a8aff11c6057c0ca41978f96044c3cc86db02a6045c0808b1d01ca40d457f819711c606544c9815f90960e8c163877502be248a072c4e301c9065e58e879907ca0f8c840821506ca2c3c4ed870b0e761b4a080c7cb02260f940ed90db032e040437985d5163a19a438c81df15a9065e0ed83e5138207940ef8a2d131e039e379828e81c3029415f805701061f2c0a98117022608ac2ef80f301c2076c86d80e70de604044e081e5145904060ed90db0f96044c198879902020e9c80f80bf1caa15140b481e512aa2fdc50a416992922fdc4db410185da1c62073c1db07ca2c742e9871903ca154c51840e180ae029411582bf01061f2c0a981170bbe03cc08980e701c103ce1f283e306f23d8c385819f0de639aa070c0570f96054c2ef8117022610fc6ab8377163a290c070819f161e19dc1298d8281cf0afc11586170db61e646ab8377163a067c587821500b64204072c923099a42e450e4083814a0afc02b821d02d2039430b86db01ce03cc55088e9106a020c0cf81011f46017c10a85bc8203015c052808307ca076c86d910500be45dc4fb81e51365020e05280e50db6015c15f821d02d2039c0798aa111d2235430b83e50d5e19440cb81db06a205a402b80a501ca185c15f821d01ce03cc36d8aa111d2235435786510456065c0ed8101080e436c1988c4d0c7e19d4089874907ca008422283e10c6607846fd8261010639d47a28cb1079602246934197857e185c36d8331189a19d455088e9106a08ac1f08fa3042210743aa40f38f321ec451340e78db6185c115848d07c61efc1168b1d0226054c37986f706ee1ec450f89b907ce07944fa8d570c6646c407984d5099a039c50940e582d2029415f821d0456015c01080e50f7e08b458e86f30dee0ddc7b18a2d138207946ab8d43236223d44d48ca500ea256c348822681cb05a451180a5057e0874115805707ca0f8c521879f02260394385819f0be6065c0c6883f0c75067e1f283e101c217aa0cbc0a5057e08740b48a2314861e7c08980570456039438583e507c617cc30f8a2d031a1b4c3ae86f706ee27040f28d531a8e12446a8418d87ca0f84395873b05f2275c4d4839b1c190396521821d00ae113421f83e5088a1a241bc8a350cee35f46448ddb0e8e18cc37982530ba9029621f801b014a1e3c41880e50c461e6c77b40e58f1e) (ReplayFast.packedGroup 6 0x27bc3e389eb13d21e3c37986f713ca26c415588e111723a7c04689c7014e279c8748f571331029e3c7803d0096015c3e389eb13d21bdc4d886f313ca0aac471884b0dea277c061896903ca1dd484d8911014e02b4185892e8187015c02587bd007a1e3c4f489ef0f8e27ac37b89b10de6279415588e11d3e02344e3844d088a14547ab868e817b0b6c16e89b1138e0ca436e808d11fa239455087150be617f441c408d8e660e6c1f283e10ea61ddc084899880ff00f402580570f7a27bc4f4844d088a1c2c83489e70cee31a403f8c93192200f402b84910107132c4ef407f807a012c02b87bd13de27a438589e70cee1c344f08445089a41a43e389eb0a62277c2668c908097015c025807f02261d5c3ae8083007a0f9400d83e31d721b4c62e81170552008c7658c2b011a310203fc78f02a6020c03f803d13d2030c64086a3022d020e03f804b007a015c226843f07ca11143af87590226054c07080d713d62fa458382dd022e031c46d862f164e27944ee8a6105ee0bca03fc07f07720874061407f8096015c1f283e302261d743ab808300fe1b4a041c2eb043901fe01e8eb90225012e02b843f003601ac036804b05b61bdc8138d03163a034c0258057003610fc036806b204e340c0df8057003610fc036806b00961bdc0c78113017a06cc16d8b1d03fe0654813803d0a32340c06480cd00fe020a066c90f12120aec19583bd10ca3a7c86090c3120e15142a38659122d01fe02b801b087e01b4035804b0dee063c08980bd03661dac39582db163a409c01e85191a060cb403f902900b6015c02582db0dee2c7421f801b00d6409c108803d0a3201b46818979044a394469640bd80ae012c21f801b00d6409c01e806d1a0605a2027c05b12d1012e02b801b007a040402789ef0e1202f4066804b1f62036408987470efe0c3c62981b70561012e0668545007a040402b801b087e01b4035804f13de02f44f5873501fe279438489b113c61da42eb876b0f1e1dfc4ef80e50d7e3e0c47088e911d622e473288d5115a16142c18519033a145c288894d0abe278423d902d096a012c06d80e713ba0f9c6c740e793d227944f586090d5e25340108445080e370c23286e510f60fe42ec90e913320a7c0f940db807a031c14f82b0819b0f8c1f084bf007a040400d843f00da015c035804f13de1cd407f89e5017a27ac066876913d218244f1876b0d7e175c4ef878f0e1226c44f081a711c223a44758e6511aa1fa40dd8fa50cea253435680c705620a7c28c80db1221033601e81011362015c00d843f00da013c4f780bd13d60ca439a80ff13ca19444f480d9022618241c181b911d20c3446a878d0cea1a9a05ec7350dd63d02027c03d0202278c02b844b088a1dbc05e815f02261d6c3718561019a013a05ec76f007a040408289c71362278c02b801b087e01ac22584450ed21e3c07388fd11ca1b8c2b080cd034e1ae4027c03d00ae006c21f806b03be013c05e8e510a3234c20efc03d13c6077c6de41a780ae1da43c7803d0bae1dac0ef86eb1f0627aa073c73307361dbc860877901ce2532082c03d13c6015c00d843f00d60084222873b20c23d5c040894d1332067403a8c9f02920d6a080c105137204040d381130366015c01e873b03c23ba20d3c05700361e3c3b480c314423ec41608c52820b015c082878f0f461ed43db8a3f219228ea082c1ab00ae006c21f806b022606cc08287350ed6069c19181e106ba015c00d843f00da01ac08981b30e6a1dac36a80ff0bae1eec0d581b513ae27544e589d101ca40a43048a7d11d631341c888ad0cea265c2c28545188d078601e83ad1c91069e02b81a707260e3c4a49061135d041602b81e303c21ae4395873b032a08440fa8a630b7208344708e9f020a0d744e28779218215142a389490cb226da082c9db0ef215142a58547020a252a0fac20100ae078c0f0873b032a1cac0d5803d089a111410a81f50552031c349821b0d1206da0fac323032a06ac1f283e1077a0d7443289d513b63a7c0fa8776842b26fc48681dd05824312100c05703c6078439d81950e5606ac100890d132a07741968ea115390806191835d04023a844ea89db0ea6265a0eec1dd137d084637184cb099d083638b8f830e361b642f982ef1375080654e899506ba265a0f0c113036607820fbc21b036d079e1ae89d683c7044c0d981e703c506ce00d8fb1036606e20f3c057087e006c08981ab00da00f41f283e10d721cac39d81950fae079c191835d036a27544ed83bd10ca3a7c3a98777132e07d633a86771bf6274a0f3c1ab137e271416081d5120221a41de832b12ca0acc2e841e38226078601e8ee883bf278426489de83bb27140eac3e507c21d4c3bb89950cea19dc6fd89bc837f246402d897083770f8c1f0878d20360c544a684c71f4a2782061c03d00ae057c06180d8837300f402b8eb90e8d06d601e805705620b047ab89d483670bac62941a780ae1bcc37586f7137627044df82c114f9065e36d89b4832b0e541c789da81930324027407f872a23844768e9f10d21de41de82bb00fd063e01e818f01b31ca406c89e2831f1e3c01e80570dd620340af416992d2016c488415f8c320abc4f1410d856e0b044c641098cea19dc6fd89e6820b19644e640e78a8a196406640e18e1e00f407380e082030d744e740e589aa))) (q (q (ReplayFast.packedGroup 6 0x1ecc1608117013202fc58e80830dd628344e08a2d12b60f9c16b8323072627f43888a190e0a037403a80a5146a029c4d48f5703cd029e10b867b108902961f283e109a101d603f802702261ecc02b804b00ba023404c80bf02a60b0408b8b1d0dd6256c51689c1088a0084040803d07ca0f841bb897903ca355c3198dfd13520b4c03a8ca28133009c08987a102a6012c01e8057159a0a1c74787ad124638f4055408d80fe017401381530226012c01e805707ca0f8c379808d022e2c7456687071d1e236c369873b02d21e844e2835d13b5023602b86f3007a0f9406382c1057226140fd828e80ff00f44f480570096009c089807f14761e7451f80bf12b201744df83230106282c3888a1701ba213c2a28e6f05bd020e052804a80ff009c0a9804b00ae0a1c747891d00fe1b2c4fd8e3d064101fe02b804b1d1e247401388db064101760138113009600f402b82db0dee2c7402e89e9147e1e748b28a3a80bb015c37b82db163a009c089804b007a4594566402780ae012c3e38027014e1bdc06480ad00fe020c197878f01320e5402e83bd0346069406180bd0db6023433b8c4c811b0ef404680d2819317641f285f30c0a3d940fe85d280bb219474f886711ca01fc1ca8083065e009c02b804b0f1e1c5435886db0eee19dc02e40ad814e01fc02b803d01910266053807f01060cbc02580570f7a1e3c51f82c1015a02644768869077a068c0d28943204e248a04cc083004e012c02b87bd147e17f403f832f0f1e1c5436d8099142102b602b807f00961ef41c881951eae26b2053c083004e01fc02580570f7a1e3c0538a3f138a17f4160835d13b602b41c9895f20c20dcc4a140ad9f7a23b4434835d13b60cbc1de83730336250c830895e814f015c02580a7007a031c1548445089a1ef401385d90d1207dc15840a780fe0e5405380cd0159034e06989d4819b01fc1ca8083065e009c02b878f07c203344ea80d3077a219c472823f1f79034e0d1819b127a41844ac40cd81061b7403f832f004e1e3c33b85fd189902b603f8083065e009c02580570f7a1e3c4df89af0bfa02b40ee86b10e2a23b443483bd0346066c4959061129102b619788fd120223944348715077a1b6c0d181a5136a24ac55a890c814f01fc1ca8083004e012c3c7873306ba26fc0ea832f11fa2404472886906ba0ef44df8361034a17f4495890d0e2a2ad40cb408380fe012c02b87c7010627040f3807f0096015c3e3802714760b042ec878f07ca0f8c16e873b1eae26a405386d30de63d945278a2c8107012c02b87bd0f8e290c0138a3b0cee01fc160878f07ca0f8c16d86f70106275c39d86d3014f0c5c1ab4083872a1ccc3bb890110d2029c19589791a060d7c4c7402780fe012c02b87bd0f8e1e3c0138a3b148628d4160819f0be6063404140a7877a0d840d2893f204e247a041c04b00ae1f1c0138a350e160f941f1808313820b6c37b86d28107012c02b87c7004e28d4385807f07ca0f8c1ae89d705ba1b4c7ab80270096015c3e386f3145a01fc51d82c1146a1ef4521803d089a111434789a90a2a19f41bb82d312f207946a2402780fe012c02b87bd0f1e0f941f08083146628fc0cf83950be6029c4df8fbd11c23a7c056802705ba0c3c4ea85f10e664382013c057009626fc3de870b00fe11341f283e3088a1b4c3798371131a0d744ea81b51eae1a3c28a8026815b01fc02b873b05bd029e02b804b0f7a067c2f9807f147e0e54385832f0f1e00f41f283e307c20b6c37b86d30e561cec3ab89d5014e23844768e9f10d21ddc04686751bf60ac2053c7150db638ec505408d877a0d840d2893d204e2472041c07f0096015c3de878f0106029c04680ad019a034c06b89c512ca0e5406c89bb21ce29f447081a303363a7c495894903ba418439989ae81b3187c13c40d78e16034c066807f00ae0f941f1835d01ae1bcc30f821d0da61cec4e4805f12cd035e06980ad087e006c03680cd00fe1e3c36e832f07ca0f840138dfb0cea3132013c0270036082c3858057007a0b4c629818681a702b406685150c4219d403f832f0f1e034c4dd86d91899034e19786dd18990336160807e815b01fc02b803d015a03260638d03021902b602580570f7a01fc38586f707ca0f8c16d86d30e760654197878f015a23844768e9f10d20ef438586f707ca0f8c16d86d30e76065439583e1034606940cd80c9204e248c3a987771b3a242a064c72b1286241449287530672038c39c8928818714cc19d8904817b00f402b8115204e03d2056c0570e161bdc1f283e305b61b4c3ab807f065e1e3c1c187150db638ec503861f0c4227c402f896c811b020c03f832f0096015c3de878f14720b041ca808d137a02b41de886711ca1c5436d80991411029e041807f065e012c02b87bd0f1e067c51c82c1072a02344de86f7014e23b443483bd015b068c0d2893b204e246a053c78f07ca0e0c38a8a290db6173c504875f099502361978fbd11da0dcc1ae88691276274c1de90610336255a041c07f0096015c3de83e50be6182430b819f0e4225d437985cf0ba619a40fe898b06e226f203fc04b00ae1f1c01e89e913d601fc2f985fd0c2e20e203fc03d0f1e015c02589e90f7a27bc03f87c713d602f41f283e3014e1b4c39d89c7011a23f4472875701062a940d083f4814f00f402580570f7a) (ReplayFast.packedGroup 6 0x327c6528cb1192e011c20680e1033e32f468e8c9a822700f4154821d033619140fb845f1eee3944800814901e70f746588c971936011c206821e813b00bc1748112807b00f422f819b07e602747e880f318a632a46a18d2318aa338c027813f05d235d40e68269041e358a079c03d08be02747e8819b043611e42d48265011e347c66b8d2f1a4e08bc01781e4813b00f422f819b013a314c6548d091a46315402780e3026a35d427791031ac5027601e845f03360f743228265043611e414c80e320d213bc023808f1882347c680804f045e00bc0e6834d033e3b7469782891fe6335c171882510b200e40f690a50b4e34e424585bf0e9239743ad838701e60b04286809d16da120c124834301a1086e0478c9e807b0c740cd803d08be010c0a4806b00de005c015826102de08366528ca9192e32f4658822f03cb0734174840d03ca3d1a089c145092e0832055c26f05d200cc055403d833602b41ee83f30226086c6b18d0919c600f4023821e8437066c056811307ba099410d8047005a07ec206821f1a0a3444174822f1e8e07340f2421f8e4e067c6a9421b84ca11e46798cd519ce1ea4436919b19e1044e1ee8113189230ec6188047033d02ce13180b2815b329464b81b9006632946548c9b015a325a10bc45b0a02038a05bc49705d22aac05b41e597e221d20cdce4b0335067e01981cd069a09a40ca8095033d070e0448d2e8337012423386510cea117c0e181e504f63ec40378f39204200e409885c70e920bec0ef819b03f3022468f419b8b4e0aa42f982e904d208cc5d2882510521aac3fc8edf11b20e241c5886906960ed416882d5050218ac03d8ba703361ecc19783bc83cb070c0f1c08b0112348a0e1c45f00920f743228e5103c60aa413d8fb11eee400410e8f39204200ac09881490b4e1bcc0fd80f303ca336c0e18d5283cb01241ee821503f2448c0f241f99a2207e46e3421599e6335422a840d069a09a420883ee83c7078c109c08b1ac508466738d47006607ea0f1c07304022334105845f1ca207f40a283f305d2078c0a4806f04c20734045820f892e115401a803d041b3d1c0ae887500b62fc20f1c08b03c5080622f8e5100920f7432280d702aa3b2c00b802b03fa05bc100820b8116350a100c08b1aee07e468441fd8116338a0fdcd911a8e339c2138d0a83f313d40ca41f788f241a47ae41f588b60bec37e87610a8107ce1a6824d00fa107c5b240a38d9212140518bba83e3387c370416582ca18720f3c44705b21a3a0f2c49720423ce43a485a70c21078e20687dc8387070c68241e19eea427a0efc08919ad077679e81d59d6a143435e85d2813b027404d850c83a7026c01441998d1a225414e40e19e8e21cc713880310da382c24b80351f86066465f80e11935070e2068726837f1154107410d821a468c691412781c21e2c0bf8c83003a049a0ddc2371af208d46a141b984ca32a2072c0e5125906de24885ad07d506d63c284c282a7116c0a941878c92061a0d9ce391191069e04a8139016d069614b80831eb9068e765801708ba05be280816e83430524794419f8fc610e4850419788be094a0cac139012a07341a687df102a37da0afc58b02bd063e3af8931119506360a48f6c81e711d40b080f30ece17847e5416188ea05820c3c5050199023609e808c82d337b428381810fcd0586282864d0199057e23a84fb1d8a117406b864d02ae070c0f841538c8a3d2a08acb9f11e9044e322804f08f241a2086c3b7077635fa04bc033012d042614b8082820b1d4476840d39742034a079c47501b203ca080c45f04f601fc46740f585d2124c07c800281e711d48348e1d019903a609c8d008037006c35d40e7803603a2072c01b2371038e00d85c081c3006c70c40dd80360c0206dc01b212d036600d873681af006c80e40d380363e4a066c01b08a102ee00d80ba8053006c01440c984d23b5a063d0f9208d012e01b804a814f190413480a6818b01e41f540bf869a02fa061cbf1114102fe04a8f16817b1d141ad40b9886e457a059c03305d20a22056c2e9015704e414440a7a2a608ca052c89d1002000a027c01b0c8a117c2e084790602013c0b085e109163d34711849c813322341ab408d8c8613cc1a684af03a5020e3858fa880ff23d400a8479072e01b4221906880eb09a4119405d84ee0a5c23c836a80af13ec805404f8036191423c845b11f23d62025c4570c820734712887510da1f943f080c50fb500f62068d6e800702e400180b2804f006c5b0873d0f1500966a98cdb17563412010c40d1b59006e01e805d13d2015c025804f00ba28ec03a85f3004e054c089803d0036008401283e10f3a28fc58e8303061e045c24f82a9018e04341258f6480eb17cc1f283e10d7e1bcc0fc80f280bb013c02585f3004e054c089803d00ae0f941f086a5159a045c58e80f30de63a147b2404f809617cc013815300ae1bac8bb8b071d3a2c7417e85fb033e27ec30089f88097009c0a9804b007a015c046807513ca01741438e8f13be24441f389dd1c7a013a02ec03d00ba01d44d882d7011a279403f802702a6044c0258057089a111456689eb0e6a02fc37f8329010625344ef83e713ba1c444f080dd109e13342a290350f0e1e2c470838d07620f5444a88511332189c109896880eb023403f805d004e054c089804b00ae)) (q (ReplayFast.packedGroup 6 0x400413d90211a3a059472e8d0d0312081a02ac0250032353c6d78235005231ac22f821701c6040468680bd03e500a601280191b5600a465c805509d600640128d0d197201046a78dab04d210dc0cf8cef069a31ac22f827b2042066418e8e5d1b5a06240b28b4680ab009400c84eb004a006422f8d4f04d209ec79c902103ae1bcc67782fb028a0ba45618149011234aa014c0250032353c63581011ade00a4686808f015634ac18e8cee8053009400c8c6b020235bc0218ef88033117c32284711ef2006406e84fd00aa00a42f1849d112a03640494029803201543228e3508be3de401480bd00ca391407085650272022c64b406583760934079815515620d342b24029803201540dd824d0c8a38d406e845f1ef202f40148d431a0a09941a68b5700ca2ac409a81391a3e0c7466d406582aa0192014c45f1ef2191400c8e35017a01540dd824d005216cc1348b5701660d841b3836f16b22d5486d8b5a81672ab40aa810d07a62d62014c02f08be3de432280191c6a02f402a81bb049a13bc13080b300521afc3678c7b1876174c2d8834d16d502ce6858adb039a02cc67382e9012a04e40f48a89023d02ce18e81570412349a014c645003238d402a80c30052105c68a8d79015633da014c45f1ef2191400c8e35017a01540dd824d0052109405940e199c604e468440298032191471a805503760934212802880cb01442388065053202040c580e701de37bc0ec402980a2100c84c907d1566076424480650051030e7228018816744b4238845f0c8a42645b28be906de2dea02ac2a9043a080200cc0b30186117c7bc801903ee014402a401988e219142f1889508be3de4283850900320366188830f15bd030e22f8f7908e202cc2f1849d0e7e191483482a904f63ce4810821d024e07c2059c1c308e202cc6a98d571a86082c0478ca51a3e0c74021826519b634143d48d4710da105c7a340b38166070c53a8269024902ce02880c3038606ec22f8f7908e2191404080e102262ba4059840720fa157424381dd0a1a036424540b38226073413481bf016608c468580ab19cd044e6888cf30272044a070c47100a2020422f8f7902a607e2061c0c30386117c070814900de098453a8125824a105c26c8d78824b23340928455011607347838d78824b330465482311979038636881e301c1030e22f8f790386010c0288507037611c47e881d501020494037826103be030c0788d6283bf07340df808f1a4e34cc1188d2e818700bc20b8dc91a6633dc41b81cd04d20ba406141d59b26371c0f68dd083870aa410e81c31aae354c22f847104f6408406c8f391ef206647bb8d5503aa05240eb8d471a3e336c20b8fc283870aa410e845f08e209ec81080d91e723de40cc81d5055208747bb810108be09ec79c90210de63de4284814903ae3c3417d80e103be070c044826905d210cc69340e188be33046588cbd192e327c20b80e0841304d4558420188be3de423880dd0c8a09ec81090690b662fa42f3888083fb1d141ab41278b3a1efc88940198032049c02a401988be3de4028801903ed066622f864508ea03340b0827b20d207f20a9c55d06d9015622f8f7908e2191447885e303ee225402a829c824f117c7bc85090a1611c432285e320d22204745848b0eb606647af401988be3de4284850b225a11c432288f10bc63a2c14d9013091612741ab8153024e117c7bc81530c8a19a43ad801883fb08440f841fb9056200400041f988be0c7401c805108e20a6445a818b0b46039a0fbc4710bc61274202873f0a7907c63378e7d2269075e01c814d1d6101260a28048833311c42f385a503ae066200cc47120d23d7c2f380190b49054e09288b481b73cbc43a882b0b623a8a049c64520d2116c06680db0126054a0c5c18b010107b62d88cf51aee07c4571419b8b421012076c4970c2100f60a28efc804b392c0768025007a0f741f9819b049a06ec22f80e300fa107c0fb82171c8a13fc1ad804716ca07b40478efa83ef07dc04783f300fa06ec6a18d791aea358c01781cd08aa011c0df8f4904c221dc03686b50072018c07b8ce2837f350c6bc8d75037e358a0fbcd1f1a6634bc69188fb1a4d066e07682a9043a0402076ce4b004a03b4079c1e3043632a2076c03d004a117c1f986451f6209ec01c866f204201f420f86f305f603b46528209192d03b60ef820903f100967258024815b15c42788049892e00d43ca40258092009481d803d07e6093403e841f00860c7471981bb16ca2b6c1a68d051a2a33542d882e916e63dbc5b14049804a09ec0764025807a0f74012845f1ca206ec0248cb11982329405681b9008e00bc2d8820d041e3c62024c025007a117c72883f300fa06ec20f824d040207f44668145156605240cd4025863a00f41f9841f00fa0aa410e83dd08be09ec7d88f7720023ce4810802b026205242d38f3d03ee1bcc3b382fb0ba60f2c46486cd05a23c34148824f20ae08440c884ab0ada03cc02481fb004a148410a82e9177d084632284750f2e0332107c09102dd07de35b86c282df052c0b741ed9a86338c0f2c19f1a11066e02483dd022608440cd8d7919c63424205821e83370f7410884550166102c1cf8d05043e336a059cd5719ee02cc68a41139aa635d467980b31a2100f6725803d1f6200e422f82a9043a0404089819b07ba) (ReplayFast.packedGroup 6 0x7240e28eaf0322394a0bdcf1304c211740aa88910cea29fc752902b0e921bd414784a70d921b340bd428f9af6350c6b1863f1ce905ee22e8155112229fc75286f50baa162c327876504520f2c0e4841d038a3abc729817b068e2dda144c0fb092a025409c91a11eea3a6a143c5b504ea3b0a07cc8731006468203ac0751c8a181c6dd8dc91a5e35d418e8a5f120636446e58d5304c2104c07c422988de13ec066407580ea0aa430380f3055219d47658425007609340dd8a6f224a0a843918b5e80eb01d46dd8d751b9232f46978cf31b22104c1438e4b1eee354c0a48d1101f60104114428799e6364401a8dbb1b92104c0f98dcb0b5a3ee44398803046603ec08781a12342344203ac45d051e348c66b8c9f1a66094c68f80751a6a0a1c144407588ba094c68f85af00e90a3e765803b051e40041468ce3195235e41438d42851f3c4c130828f198633044098cb0851f3c4c1308ecb007600ac0938263052233c4673828f19f1098e6ca8dd91712098a148cf1304c23b2c01582911b1e370489287f68523106478982611d9600ec015804101f60a443fb82871ab10a466a382291a150a3e20987f68463055422e8a7f1d4a1bd4118428d9ac60a268008d26844b03ec11240af805a02ba143c5b100e90a0e73081a684cb1174280826484ff21845714279880e05aa139c275092e05141034271892629da137c26d176d09960a7853e84c705ac6ab40f9806e1fda052c49305d203e405241b3905a198a064c3cb0efe16340d94075819243e403a41ff8dee07fa128c34d095d093e2f1847107fe419c2604223829e14041118fc483db007473888ef03da1092124d0f9049105a622e814f0a0209ec7598129202a3ffc1d5910d02d1092e23985a8849316d403a423f8a0e11dc0c081cb1fb21d0404288b50ad60a4c7708356846311bc118423988ba39147e2801702dd061e22f8477030e06040e58f9f010908de22e905c80af13d47e9401b88ba05547528a7f0b1613ec23a8ec50036015c2c4415d892a03ec0ae4209869a2f220ecc6410411066e5c581d881cf014423988b5031603bc0cd80e6846710942518bea83df0e040f7405788ba035c325847102aa29fc2c58ea50ee6006c25c80568463397c20041eb9eaa191a057c2e9039a02541a690471076200441385ab015d047e08f81ea845b00bc0168cd8845308d411242278d2a415a112c09502720ba43f84209826e13cc1368208843f0064004400b8c7e0a2c13581cd1dd6002c704416986ae1d0c0b440d38a0e034a06cc1791faa00747ec84770a0e072c80187410d92036210bc437032908261048104842b09b425740a58282029408c421189e6190c32382690fca10dc404420f84f6117c7d8806f00720562106c4411f29082e3a0868881d7052423a81710a0e3b3475b80170e8201ac2b584430d12178c0754209869a359205cc26d0171081e3a8807988aa16d41f8807910ea10e48a3407988aa01e41f8420187420e9488c41fd8272059c04a855111563e2a0fdc4071919068e3b881a283ef07dc29241f383e6136c6dd41f98b6a359a076c5ad01d907de27380b083e707cc24984971b1d07ce678849119cd07c61ed8491202d06de04a9024836b11540464157836e21d2004c0091af600240ab8009025613a469141578046358a095c1b50012358c6b984150062115c0958d7508ba05547228f131122338c1308d432082125417480fb057a02d64398e211006003405a412b89e204aa089c41302ad002608980f11dca0022089c023025e008c079800900463c4c130815508ba224472284570116325c6528cbb05d216d4117841502250186231887d158d00260048d97001201820f6c471230906fe03e841f17f900260048d91037e03c40218d0b04e604f405c809f1ea622d4140815b086106fe53a80098046233401180f3036a13c40118009006232ec20a812b892215bc3a8881c801306fc01d81b508ae008c1ed846b09e219041338fcd050620243fd8eeb0fca002446b807b0692056c0b38421029208a409541e78966227c7a341bf804606fc652822f04e207346c58c7e837f06d4278846b041616d401b845707b606fa0efc431017107766a982e919e5075627884590ade148a0e1c13f149106fe3209157101106d66bb8d93004606d20cac02f032906de3f287b883470a140d1419585d209a427a8195069a04e46fb881903f620520dac08b197d068e3218ba311a21a0a0ccc4f108da0734321828b04d23baa0c4cbe118121e74605416983fa0332055d1910155059622781e682af11640db415388ea06d2093c1490345041622c81048173116405c412588ee05a2029c30f00a5047e2818f9080ab193402a40a18a060282089c037150d001e20a8006821b09a41a7410187b61eaa071c26b0ccd014e18c805281c311b477940df84d63c0a050c0a10975031622a80c481b305e488d404f885e013a061c0d90186471469840d981be34e2061c5790ae234ba059d12509362e2200cce4b0031024e0498bcd177a0dbc5e140ab8e824334719409396062b941b48ae080cb211c30a8b8080ab14148c1404f8d660a74347402987660ebc347402583620b5200cc025003231b4635802900aa013c65c806509d5015601280190052015465c80891a5640042754065804a00646a78269197200a406e8dad08be)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc74842a588261472145c5770afa371a144cddf1baa356c06f8d18847b09b4776422b99f2336c66a80df19e908862d7826b1d45084e0b58d52840b3af478841f18e9e37820e8c1d91a15073e0ec8d188333073466d41718afa0462031c57d029a391422f814315a2164c803855700c5034e3b48a8280c7053404d80d28017022c04480630016348a094c5810afa373a031c08900c5001e07d800714b101ee174815c80c7018c22f800b00f6094c68f407b80e6012c0058d2708aa1244031845f04f6143c0e78d27020e128c66b80fb14b238c400340638016018c044863f0082002c23680730096349c22c83db233621b43fc87e109de13cc6808129200a056c145807a8253349c248850f020e128c66b80fb04e6347c13b826d14b1018e0448d3480b336c40ec8d0c809333d42ad8d12801705c4031800b00b2084c20a8129011613c42b7831d0092338a0b8c00b1c96018c005805908da3ddc18e8149012211548cd91d10319024667382911b25018e0c98073009500b6087850f00c5002e005802d012202c60458d7a812301cc0c9804b00b204a42b7845509220f6c048402d805a01cc0c9804b0016124402c81a11e52448c09880b11ba641fc2b780310f2904ae0978d7a8253022c6bb40b188aa11b431f875103e100b603981930096002c22a83db00b200b46e981991ab100b622a849107b618fc3a8800f1aaa15bc2c3400f8b6a0fc413a914e8017084c6cb800b005a351a005c0730326012c22c80591b2613c4236800f1ca2110405c800b14d2342a048c63f0ea2161a02cc08b00e6064c025812b08aa124402c846d23360c74436887310063a4c0c681710a0e05240948f77012202c4671418da33621cc401845519aa2ba40ae8e4b05d20ab2095c08b00b20c7402c80730326012c6738493031a342c0b88507029204a47bb8f7b01223acc0588261100a1f94095418d8222156c3fe8e0b15b638da031c76905490166045805900e6064c025846d00c635ec83f8455031a33e47fd8a5f051106368cd88731006124439380b11a2e02440c6406380e6064c025805908aa11b41ed863f233621b43f084f3082a1d440318ffb02a23424794890303a23412031c0730326012c3a8805908aa11b41ed863f233621b43f084ef10e6200c20a849100c605c40a48129002e02440588ce3034201a466d81d184c239d2058c1450479018e03981930096016422a846d07b618fc8cd886d0fc213cc27788770d6a00c402084150cea34245748cd502ba131405880fb05c615ec01d825304ee018c68d843d045641cc10282cf04420a9a02cc08b1ac601cc0c9804b08da00b46cb8d47001e3fec05c8d0a801f00bc31f8c5b18be01040398193009611b46738493028a03ec174800f000610d402c402d80e6064c025846d0342297c6858d9719ce13cc31f8493005a0742157c5af005e08d441942ad99b6156c68242ab8ab6339a152c3df0a9902c6248820719b6341401a80b0854733dc6ab82731bb10a7e68b872719f10a266ac82111a2d02de0a280b684e300c4144400b88da002a06cc8a501b101861ee8060847b00b47f840f5828a03d2116c45904e1057620a815c840f09d4103418f8b1e063a0fbc0310459014e1838052813b115404e40b7806a02da080c459047902c631f849108aa0f6c23684f3020204ec04a80b10fc2201c44d81f6853b124c0e8c0fb001d02c622c81d0801f11643a881450a56226c44e87e11002003c058429b882a39d2143c52d0856149a0e1c14f050e070a146c08900950a1e22e82fb0dee1bf48a5425f94b629541b18a5284b32e340794231832603ca03ac13f092a21d443987e510063dfc001800d04b20d9412f404b809632f469788cd1b7601d418e8a5f1b9607966a98d91012f10540b54075808236ec67980f91aa601d46e58d911eee0f6c0a4809681f336ec67980fb005a094c0d084531b22344482081f301f101d607d802d008219d46a98d9108ae105414785b510ea21dc46387e50d6a018c11581e500ea373a0f2c3cb11920b4c1308281226d025e04b8d108097012c0798d2d016a105469340b59a4e00c4696845d1c8a094c66b81071a3e03ec24a82e903ca34d4147845704ea16d405a41e59c8a335c22e82531a3e0ba413d81e514a207f655c8a5883cb09a468f41c982d6347a070c19f19ad012e070804a832335cc20a8d6281c330640708cbb082a32c2070c407008203841ed841502de05ee0458d7282df11741298e51024e3544678819f1a1d03860208a7508ba3b2c78982531ca2049c00a82611a8e342c0e6823120c6038203ac6970cc5012e03a8e45009504ae76b8d428097012c6168c2b192e055422e8ecb1e26224400b8261194a04ac80088cb1952331c391816f07720ba464d81390fe504ae22e81551122329478982611962325c0168cc30c7e39d42da87491d863a9466380090b1e049c0c8404b8082012c045900119c605547bd8d4308ba3b2c146801707b605bc0f2404b811608740bd804b025635ea025cf1304c23b2c015845d02aa2244093804b0b1e0642025c04b1b8a363c6a882871b81012e0258de119f2374c68b857503f9012e020846d0392339c66a8cdb07b6012a0e4c04103920a441448d05050e346a148cd4723ae342a0e4cd9307b60722147c457208107266aa80971a2506460aa845d0796) (ReplayFast.packedGroup 6 0x3412012c019014e028401280c08083115c03483ec804b01dc01283db0082002c6df80b3011616b46b980891a5a05bc6dd81f30466043c13b8751019101de03b80c5801605ea03bc0c5004a002c05e80eb1a1e04ec03b40c5801636ec1548117004a006c05e4025804a03060058cf0804b00940058dbc80e309cc6aa4025811602f4038800b01820094062841703ce36ea012cd75004a35e2062c46b08ae0f6c6e484f1018a345404a813b02ce3cd432a811a818b115c1ed81a107be09fa060c11708d602f4038800b1b7635cc07480c1018a343a074cdbb18e2101c60c824f0b3a09442c886c51b8a1d2c0f640c582ce3232060c45707b6030427888611e8d03060d08212817b002c0448d2c80e3022c0058cf1022e002c6b983db008201c405e8239171a344c0cf8d54817b0224698407187b60104005816f017a022403840bd88d6115c1ed800b080e02f46388c191a5a167444183ff1b8a165c0e084ad0af22de431e854f1a1d02f620b80891a6501c622e845700e2053c0898d0080e301c40e440b58afe1f4a058cdcf0157190411e40a78016363a050c00b1b8101ee09f80e880d3227c78840258c8211541ed85ad15c621d443688c71d2e38ac6bb400b8016009403d8cfb00d20c7405a407b801600946cc800b004a01a40538dcd08aa02847bb8e4b026201ec6ad40a780d202d480080a080d300940058d99014200940058ddf016a0094005914500d2297c0b58d5a80d301a405a80250016373467d919b10e6200c2ad8d190342373467d82731ab501a603480a1804a002c0458d7c80d300940058ddf016a055422e80711ca2009400580690b16293453f86f5094e1b24366864f0452356c60c816a80d302d411c81ba804b0064012403d818206243d0879917c500960128d97014e372c05a807320fe00f40348dd301623fec68b80550e9207c2034c0b502a200940538dcb233621cc71388750fca20ac018849109e215bc77e881d014235640588151007201a4130838106de1d3c0e681e904ae3aac6f040a19e5202c201ecd97233621cc713880319f203ec2ad812f1a2e35ec0d080a101d600f46e940a7816a009464080a70036374a053c0b508ba394467c8d9704e2049c68b40a19ab2365c83f810f1bb2109411a85b114e6089c5b94061a32202f40664037818a3412016c21914be35d2012c0b500c20094016803702a23fec23a81e508b21d440508d471a16394409e8adb055e02e46ca84671b0e02ac75f81fe81431d4420a8055055900de0a8845d1d4a035c804815f0e9218f41308c5d05363122016c02500c202d4045821d003600dc3a8802d08b2351c67380fb028a0ba424980a7000603ac4008d0b113a46ea016c0370ea201540168d0504e63352016c21d00363aa4075802c806f087400d803701d6029a012c08b00490156279813d019d009603080b5043a006c0128ffb14be34246b18d7509e6115c0bb4025843a006c25182190ea200946b1819119c61c9c1058d08804b006c251847504ee068479482530882110c06485c3048641a40558c37004a0b5416788c9037a0a543b483bf0ac6028402a8687097a1b4c20e85cb0c69032621280b301921da41368bb0843303e46ba40d788ba035a105c1491d521da479d420788ea1dfc45782a707d107fe3b48af2801f1d442488641001d07760f98206806f364467981dd1aa634440f98037050642d2053c0a7043100b625181f30059029e3a8845903fe190405381f3001d029e6738d950566029a0ffcd4719b6355c1ef80350c8209b474a407784da01dc05c40c59a2234543a882ae80c30314030821e83db128c0f98c1080c301840dd82b701a60a946c841bb816a05547228f290376364c6a38d0b19ce044c214819483771054158841508ae09340b5811319b5018605a8149047206840698d931a8e364423584f10c8200bc22c8061053a361c673847103da178c72884410886082c09640d3882a084c248919b10e6389c0ea82b0818b02cc0dd80d303fe06ec05982b704260a9489180c4856f02d452f80f915d20a943a89123019d07fe0dd80b3016a07fc06942639c5a466c6e440d384da19040458d63006235e40698d7483ff052405984250342043c131821305661d4457e8c010ed20f2c5ef836106e62f2c0ff8bc0837702cc21280b502aa117411c82b7112206ea15bc45d016a05540598071021e098c15982b70562364a15bc0b3084a09340b3834d16960d545e542b387be0aca126c2ad1a1506ee087824d03762dcc15ac3df1b2a0ace2d78d46856305ac6aa40c58ea2031409e82ad82d63412152cd931a1611ac05c40c587be031210ccdc91b22104c109c2131b2107c610c81f084a31af43b14113869a13d4136846b012a04e474d90951032004464e40d38ea216b48d240b58112002c05a8d36818b124406240b58112006469a8d27082a072403980f3011202d4089824304ee349c697919b10da006469a82531e520b3c098828101a60534680826d0d01034e6938d2f233621cc71381311dfa34c424880191a6a128c66b810703c603ec20e8a8114b23afc32e80d28227022400c8d351a66044c69182a51a4d044e04480b51a66006469a8d2f1a4e044c43b84130c8205ac68f8f29026210940f1814d1a0209b4279825083c7349c2518cd7020e1c0a05ac0891a4e105405a81e2854f)) (q (ReplayFast.packedGroup 6 0x11e8cd802d9cc2156a007c0a9000e32f46588491195233140078c9f0afa00b464d80470093330c08c8ebd1035011e39182a100c500b60038cb1015233140078cbd193e11542be849121de22843f28ca90f723312007ccb1195232f48cd886d005a003c64d402d9ff619b465f400f996232f40ab919a800f02a402482a9000e37340078dab07ba004c2078047008600b46888d5300b2067c6794059863a372c0b58d90801f003c84488a51a5e36442c9828b01fa016408384a303e629ea02ccd91007205347d88f2901a6372a007c8b502b634440078cf300b234bc43f8d9080b3003c6798d111b9a421c07c8dc723ae354a007cd111ea60a042398053116a37343218c750552087401c8fb1069a372c136825b107620f443888171dbe003c6978edd10862e3c6e38dcf03060f1c6c8841504c63b8c109400f80723ec46e5908714be034c6c84007809202a4048800f000e010c02c812e811b377c0098db080b3467c08384a30226107460c8a6c800f02a4024800f0122001c02c408199f6023467740598946044c20e8c1900b21d441368bed175e397413b8bc9069a093202cc29f1b2d003e0488007001e010c767814d025e107460c85930afa4652007c00f025e15f402c8013022d003e01c8e5114be0544481843d08a6107413080b30102056c0bc9123038e04a4034856f001e0fdc6c34081855208740408085020600740268293058a039431b861b18f902ce6ef8d17011a36c2048c091032615f407a919f020e02cc4528593027503d62398053116a44b402882a9043a00e4059809b178e05340e981631e52066a059c091116a056c00380b281d3377c68b8d5909e60d3478786468167050c2be80b3098a0742059cd971a2e41fc3304091916a056c04880b3020e335c24980fb01d2229425185931a6215bc53d40e999ae34040f181fb1a4d02ce45a815b00a2001c0218ff7022602cc074804315d103a689184590ea2033c2958d9915b6342c451863f042902ce6cb8d1720fe323467c40919ea60a0445a815b000e024469a80b3114a05346938f2901a502ce1368d011dba077a048cf53050222d40ad8051000e0aa410e80431fee147c52f81511206413c130856d012204f468b80d31a1502468918091098a077c68540919b2e41fc07440079f6200e42518113000e107460c8091020e078c8cf8a6c812309ec5d78fb1002a392c0218f1f1c662f24134834d1a09001e7d880390226128c00b827b08be0aa410e912d000e064c2be919f020e04ec07a8125023e164a003c45f04f601bc0988fb10072392c0489089000d02467d8801508e616dc45a912d08be09ec03781310072392c154821d000e06c40d78173012243d467d80fb01e9001e0838cd71a3e349c22a800681233ec400a84730b6e22d4896845f04f601bc01c8e4b055208740598ff7036205cc719809121ea063421282088277128c0898a7a825f34dc0098d2a803f34c46ea801f1b5904a66e980b91a2502ce154821d0166225c60c40e9892200c43ca80cf0ade224a024c04901d234bc0478d74824b04a42cc8a7a81d302a402480e881170504045411b82821bbc7d090fc81eb02cc2128a6c81d303a401180f51ac5045e0e78dde81eb03a404780231a4d03a60748d23022e392c6718d4301ea200c439919b1ac5045e0748d23028603f42be8d630322115424880311fbe13b47e084f3095a35dc0928d08822707cc297409d813a03d2074c08f1a6e03a47258cd71a3e0ba40a2849301f6000c04ec09d100903a622f8d3700723f440368edd1a020984142834d218e21b48cd8d26813b1f945d14049815201240118d911b32358c6cb8043103611643a88d0b117e2314279813d1c4e299c2948d870ade421c6c940499c9602a40248dcd00860c7468c8cfb012a07842ad4049815203a4024809d1aea36ac021831d045e103c0238d11044a33ca04ec049063a30640218ae904d207340898cd5013a342a089c2690c860d3432384f3095e20ec43b880123360aaa024c04901d3354c6a18043063a34140db8cda809301240219087063a34446e391d719e5012613486430086421c18e8f5305023c1441d880110e201248cd829119cd02a665d8dc3022602a408d8d2d171a39146a880e9022d046e08d8b8d1aa1046e08d8da907ba011c0b7411ba10e42246de8d0f23ae391467841179a1e043467840a98226370c08d8d51022e004c6d4812f1b823ca412982771ea622d4220828102b6363c0988d2d1b76048c13680a91f2a077c687412f823635440cb8112822f046c6a88dc31c96370413681168237044c6e1811b1b8209ac08b80131b523d4c1409167107621c46c78e2500be452208bcdbb0086343c22c80b9011a11a408b411b9f6209ec00a80391b1e33c408d8d2d04d202a208dc0431fee046a08bcda9210e36f2089c1130046363a089ce4b022635cc6e18d51022e023c696411b9b7a475c68741178586010c18e8dbd1a1e475c67840a9820e467c0f980a88227370c0898d2d011e35ca089cdbb1ae6010c18e8d0f036e33c2074cd511a5a39146788107233e070a064ccdb055e33da045c13719a900960058d8f0016009400c8dc0804b022c012800b017a115c6b9803914be39447658d51088236ec3a885b500ee038c6878349028d030600c8d96811334446a985b500ef0d3407140698172) (ReplayFast.packedGroup 6 0x45c0fb809d02760ba40f581a6814b025c07c827b08be3f8c04b80f908be0292025c103012e03e422f800f0326012a007c1251c8a003a04bc6750166025c08b803b80763b2c12c40a5801e049204bc1450cea025604b800a8123143c059402d805a0a3a044cdcb08ae1a1404440719a0a335468b80711a19022e1348d3a810b341466a80f705d2023c1348a5104f6342202fc2050cc901668968c6c801f04ac09f800f020601640ed812b01ee0294001800f02060164095813b00be205440086f080bf04ac02c86f1100621cc1a68df708564104089405984b2045a01ac8a51ea6374c6aa82812292017c8b5400f801e000c01a8059025501b6206816a806b00d4001808b0122006403680f901f61034079825302d6045a036c01900460a5c23c88f5010a00540c08023092e050422a825300da09840318f331f86228444e840d00be20ac40080b71a9d018e0318dd2812304a46d9840d1f8602446ea801510d60334036408b8a1e022c059409182523f0c8908dd48117000c00c80910032000c0a080f9022601062be84c4806b000c0078035008204ac08d81128083010402cccfb003233e401182a9012a33bc206816b00b1010601a80411ea2465c23980510ffa382c78e815b010e451400c82970045010660c9196806b143c045813b19aa346461d8c3d006a125c00c8d17004602bc686840d1f86010468980a11a3502be09d80958032024685480228007024405980031a8e349c22e8253021502460018d471a4e318462e814500ba042a001c091091a349c0788d63012a36440a180af05d203dc00188050ffa20043f28e0b104222740af8269039a056c78e8d0b02ce364c2b98f33035a0a1c216836304b902be69380951b22050c0788d6319ce00e47d8815f1b2e09a40e6815b015e411c41e88171c4e3ab41228d0b02ce364a057c34901a62b6a04ac0f11ac6076c048848d1a4e39140af8ce702b604fc17480f7000620143fe87e51c1602546cb91691a16029608381c2812b3914673801902d236640868d0a8123349c08580911a4e02bc67380951b2602ec13d82771b2e351c06f8d0b014a3644808914d07fa3f12052c573014a363a05dcd2702be056c0a280af19ce04fc07b80951b26318462e80bb1a1605fc0be81111b2215cc0998123026e351c725823b1b2e091445188231f5e0b5209bc1db05d204dc5288a6b05ea0cd412f4137a0860d0c19f82d48267339c7948a471a8e42b4828411188ba406205dcd2702be056c0578ce7027e02546c98111069a0d54307898302b206545c68d46815f349c0858d27007202546c98c6118ba05140af8fb11c8a365c6c88641020215cc6c381d108e601440a6809b02fa058c70740959a4e0514057809500723b3c8048d0b1b2204dc27980f11ac6057c036815b1f622b6c2298ead1b2e09b43a888dc812b339c69380f7028a023c6b181671a1604cc04a815f02b602ec8548f531b320a04321809115b63c5a048c26d04d2024205dc1451a4e023c6b1815f030a059c23b8053015e318462e8d870026366414b839702a602ec03e841f070a295c52e825514c9057e0a288df116a057a0b3c1450302229446f815f9b0e004c6cc40af9a4e0514130815f015e339a0afc1451d9e342c1308d27011e39146b18d91041e04dc6cb8adb0ea2074405c819d03563c6a057c08f1ac609ec13b8d971a8e04fc0578d0b10d60336283818108ee019c06681cb1f6a021205dc1071a4e02ec085c08f1ac502ee0a2847718c2317402980bb1b0e004c6cc8297010a3e641a1833f059902ee0a2847700a6318462e8051021642a4452876d0b6e17b41eb8339067e1b1c05d838506f90576351869d01823662054c6510011002e00580a8800f002c00341578016086a0a3c00b185905160058cb08277002c64d412b8016325a094c00b198904960058c9e823f002c65f41198016330208bc00b1949044e0058cba8207002c65e40fd801630aa07dc00b197103e60058cc281eb002c66340e5801632a2071c4690d3a068a007c00b0a1e19d400740778016391465e875108b201dc0718c9b0692034e1068fd0818b34640098d0c817b33e46778019002633ea059c00b001d029e0058019001d028614c8477052e381c85488b3010a0fa42cf82d31f32091c2f7409d80162302045c08b1a2204cc679407395221e445474071881a429a012c4570b6a453c1f8400584ea0012005c00b00e60a34012405999c6094c66d400b804a11b400580c5017a01c4053845500b23ddc0a482111a1d016602c80a08123351c7258d9680e3016400580711c963702038c00b1aa101663a880a700b200940058ca11aa10166012846d017202f406281a100b1018e6c9807119e90126278845507b618fc02440598016343a02ac151209204aa024cfab0965011e13a8d5e804b002c0128dc2801f003c00380a9197a32c40248c97028a011c66181dd194a1d4426280550afa326c0d08c9e808f051422a815d05d2011a024ccb10922466c4398e270092330c3a881d500aa32fc64d8ffb02e2327a024c49108aa09ec18e81d7193e326c2be90ee808f392c652400f800e32a465e8cc5015232c4248800f192e128c0238c9f0afa012464b8ca9198a0274652827d0e460a840dc8b9a808f011c64d8ca9198a05248cd841510ea1f9402c8793198501667bd8ba31949))) (q (q (ReplayFast.packedGroup 6 0x1a14087806f001203240208417214e107c01a81e71aa500ee00280430006021c00b81110ed20064794886b021e01842ca80c30d0a0ad460e40099a7234cc34f8008805f43cc6ef869b1bb1006600280430031009e002801700ee378a00cc019002e00bc2cb8236803300bc0028019002e0aa410e8087016611e414b808311ea42a446f807f053206a40b2801d178e12943b4833f068200ec737802700ce04b201dc00508f2030c2ca868f0c7a00ec6e78d391bae36d40808de08077019402d8a8b00762a3203bc0131b6900660028055055208740598479052e01e446f817f11e5005e00282a9043a005c0598297010611e403c8019010200bc2c988f52152237c14c88b305a201ec42a817f00ee37c471c8569068a108c3bd87d909ae03fc7848dbf0bde150a00bc0050a0208dc722845d029e3f14111801702fe04b41fd8098810300140b683cb11be001c0a5858f038901ee525800480f30014184831502fa24b203bc005178e24b2039c0051b9a004c6d540099a66002468f406f85463722030cdcb1ab23764134845501b5012e002825304ee10f4101804a80ab001402c801302123222027c08d0009010620b85ad180100ee3d28072805f08fc002400f8036340400280dd00360f6c0118b8d11ea391468f803f01c10016002801b001d0016002805502510016007800501ea006407c803b01ca1a8c01d80e50082040c0aa845d005e08bc4488116805f0104081815508ba224408b802f0076039400c80f9028a115c0fc403b8082040c22e811f009e39440938117025604ec0458144801316bc0d98220800b002408c803b0009003e020810308ba003a002c01901f2045c2d782350082040c030882b000a39140954061803203e443a8e2d028900ee020803b0205013e0208b8d0205002600c811f0082040c004804f171a045a027c01901f203f40a3804f01f6167413c8144809f044c563840f10f621bc71281448083051404880190082049400d80090082049400d811f09e201840988091003203e43a8804f01ea0f2c0378151025601e407681171dc60462020c0910032010407c4061828a024400c80f900c20494020c11302860102030c0910032006c03081170012024400c80f9028a01dc139812a80c3006c0308f2901c90186048801901f20aa4054404f828a0184092801b023e024400c80f9009e21cc71383530922044a03cc091003203e40a2809d00f1018611883bb0286024400c878f0a1e1da40c980f90e96018409580f700de01ec8b082e9022e09dc52d906b175901ee095857f0122006407c885f114208b4089406f803209b407c40618776050c2bf81930122006407c874b0f1e143c01c80610276026c0a68b2115ee165428382011f2a41ec39880ca80c3024400c81d901f1012e11d82d4805b226c143401b80c2006c037805501f204a422c804b028a01dc016813b1d5203ac0d080f50232045c3a582ae80ef01bc07c8a5f022e16d403b402d803601840a2806f01f204ac016811280970184072804b0b1a01ea025c06101ca012c03dc0f500c201bc07c86410036099c77788c310e20514027d19b0225012e03080550252012c2208443040d012e030805502520584030805502523aa409d877f00de03e4072826708ea006c287813d01721d441a68ee9076a013c24c8f1a80370184081806100de03f4025801b025101860bc847700c23b6c059406180323fb401180c1058636446b180610a0e342c7fb8051013e02e2030c8a900320b0c7f684770046366c0608d631b22057422c874b207603641338ec91a161ea445f4049830a44c2022c479087a118472880430172335468c80491a1500ce00f8573025d000600080191c8a02ca000ce4b010e006403080450066000c69b8d011a3e01ec1ed864705d209a40cf883b1002209c0004033808a006401980b3010e34141a681390032356c03782c31e2640046aa82611a8613d48f090388067011401982e9010e006403780a70586400404080851b3234646ea808b87b60652042c1cd04d2385c41d8827045e07a2040cd771afa475c684404580c2021c00c8cd719ce33ec0cc8cd519b6191c134883b107a209c40b808119c6384c67b804519de02140da8cf2810b09a400c8cfb010e3354323883d102e02046718c3100de0554161818f19ea038c67e404584d2006467d808719aa191c41e88170102338c0378473210e011445a8cf50c16038c0598cfd02aa207a040c08719aa0d340378ce700323ddc800813119e6115404091ab1d590186043801900de117c3288193233e023c045827b012601840c980030032002c20a806f010e023c0458fb1002a12540428fbb02ea056c45a8fd5003d02160498019010e023c045827b233e3414042826903f9024e0c9810680c302f466a8cdb08e60d34134806114a5022e6be8d431a1204346714087814e053c2808087202a005c7e24087811639140a7914d0146447c043408b830e01ba043ce4500de010c132814f1ef614040fa8b9f08be165c125841d1832024c446835707520eac04384491e9901ce045805b00e62a4a045cb9517221e445c9404580a20114202406f80aa0064094405580de03940ab809701f20154725811680ab01bc0728097005e08bc5d1883b104e022c1748055025501be025809701f2117c13d80a51ca201bc725812b0292) (ReplayFast.packedGroup 5 0x3c00c81c70006004c0138009005e21b4712840d004900be22b83db00ad004e0028d5b0026353a00cc005003e003c02a82a9043a002423c829711be23d414c815b002e005401f804d063e0354101802907660b4c13084430d163964312806b0bb2189c001802508c61034848803d10f6006443787d10fae389429a80691aa500966958d0d01be353a00fc005001e0154154821d1ba6009400f805d1aaa000c010c02102d500960028009215200b400288b508e601440c580ef20fa101c7a982811aaa45ac001400f800a003c012802d971a001a012c005001e002400e80251a3e356c682864104da004c09a8d4f116a3d4c0ad8281017e10c466d80b91c8a354a013c00500120312012c095000500760028009009e377c68b8d351ab222d409a810d02b633e40748e451b95003e002847700a60154154821d00923f64004829711be23d4854805d0142056c00e8015007e003c03f88f304c241ec1738019004e009468b8d351b6235641ee819f017a39140688dcb091a1d3c2bf87a900590096002847700a60154154821d00923f6414b805d001242a405088df02b623d401f800f00fe098400c874d002a009c47982e720f60ed400e8641005e0d3468280311a2200d41c582e919aa03442468025000500d622c86410e9a3b7c4628047000500c600280091a0242a47228071000500be1c388591c1638bc8239169039a3412013c1311fd63b7200ccd391bc23b9c6da8d5d1a3604d41ee81cd033e411c67e883d1c8a205c7568dce801f001423b805300aa0aa410e829700ba0284004910f04c2003c6f08ee71aba37740e680c70441003e00280550552087402e80a121520024001810f083e01f40078e4501121da40308751056a3002007c005215201f420f800300aa0aa410e805d0142002400780891dba05643b48ce500c1003e00290a900fa107c02a82a9043a01740878003052e11dc02980a111be002406b800f0c9617bc8768107233e29c453985810b99005e1848f8e8013001401882770086021c00c80170006043c01a82b5004e1da434280091d9e16540618c1c804f001401882770032010c0018035056a021c08785a9022a11cc013802f037d00d6002803104ee010c043801900c216a408a8473009d00c60028043010e006400b8111000600ec0a680311a6a37646f08dcb19f2105c3a780b48063001401d814d0086000c0188087002e04443b480190d0a010420b85ad006a31dc058805b015633f202dc49723a9010600280170032021c02181110ed200ec0a680090262000c154821d18fa37746e48d3319ee125c136805f00ba376a01ac68504dd0026002800308ae)) (q (ReplayFast.packedGroup 4 0x2c0068ecb001e006c154821d1ca2114c0088d911b26351c3a882af0172365423481a51b310046005800d1d96003c0088d5302d610546dd40118016240c130800d1d96003c00d8009224604f43a880cf000a1d447288453087a19043d488bf008e3542007c00500360aa410e80091a2e374c6ac8dcb04d210dc0ca8cf91ca2365c2298061034a377c2348210801b002c00d8005002a23d401c8009001e001400a88f5001a071c01c826d0026005c0088d550042364a00bc0091a0a34340368d0a80230d3427a80112311004e66d8ce700da33ba008c6411032205c3f290470022073421d84571a8d003e6ef8d171ba635648eb8cf8801b00147a98281116a056c01c802b00121904136800f001a341466a8d0b0492459a006c641069a13d412d883b107a209c40b811d024204e40068cdb19ce0ccc2da81ee801f344c67a8139017d002e0028009001e007c00990a91ea60a0400b80e70072000c1ed801d0016340468f819519ad002e0058009051208ac8cf863f00ea0a3a00bc005215200b2009c005003e003c02a82a9043a004c5c6805d00e6000c0e3804f025e009c2788033005e226c0824013800a007c0078055055208740048013009e345c69a8d5908f2237c47a8299039a005c026831f040600a4130863d069a428c8c64013803e) (ReplayFast.packedGroup 3 0x400280090006006c0034009800a365a003c007015100160028023000f001400082a9043a002c00d8007171a094c794827714be10f40988009001a01646458c3318f2318420680ad18e900360028253087a014c13b82031c060c241e2804a80130014029820307961b0446482411c05001e002800100160aa410e8009001a3b2c00780111a22116401b81a5000d0046000800b001a3b2c007801b0022004c1ed80151b8e354c0ca8cf2802b00143a8801b00c6115c320826d008a1ea445f889b008e12cc66d40139b22364c6a38ce704ea085a008c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29201 : (runProg 6 (evenMask 217) (s29201,get4 s29201 0) p29201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h40 h68 h70 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s29201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z4588,Z927,Z927⟩,⟨Z1813,Z5777,Z1813,Z1813⟩,Z2654⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3649,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1148,(R Z5025 u120 120),Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R (R Z6618 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2829⟩,⟨⟨Z592,Z3886,Z592,Z592⟩,⟨(R u27 Z1377 27),(R Z5153 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R (R Z7299 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z765,Z4320,Z765,Z765⟩,⟨(R u30 Z1519 30),Z5400,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2454,(R Z7667 u108 108),Z2454,Z2454⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),(R Z4660 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5850,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,Z2677⟩,⟨⟨(R u65 Z447 65),Z3747,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1197 u85 85),Z5066,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7075 u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2872⟩,⟨⟨(R Z644 u5 5),Z4116,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨Z2348,(R Z7424 u98 98),Z2348,Z2348⟩,(R Z3099 u108 108)⟩,⟨⟨Z789,Z4396,Z789,Z789⟩,⟨(R u91 Z1580 91),Z5433,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R Z7763 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3273⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3525,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1026,Z4724,Z1026,Z1026⟩,⟨(R u101 Z1891 101),(R (R Z6318 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z497,Z3811,Z497,Z497⟩,⟨(R u8 Z1221 8),Z5086,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2219 u108 108),(R (R Z7148 u40 40) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z684,Z4184,Z684,Z684⟩,⟨(R u91 Z1427 91),Z5194,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,(R Z7502 u98 98),Z2380,Z2380⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z824 u72 72),Z4460,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1641,Z5611,Z1641,Z1641⟩,⟨Z2568,(R (R (R Z7800 u40 40) u104 104) u108 108),Z2568,Z2568⟩,Z3296⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3611,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1095,Z4982,Z1095,Z1095⟩,⟨Z1958,(R (R (R Z6540 u40 40) u98 98) u104 104),Z1958,Z1958⟩,Z2774⟩,⟨⟨(R u91 Z541 91),Z3858,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5117,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2238,(R Z7228 u98 98),Z2238,Z2238⟩,(R u57 Z2952 57)⟩,⟨⟨Z727,Z4256,Z727,Z727⟩,⟨(R u30 Z1503 30),Z5340,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2429,(R Z7550 u108 108),Z2429,Z2429⟩,Z3201⟩,⟨⟨Z896,Z4524,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5713 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2621,(R (R Z7816 u40 40) u104 104),Z2621,Z2621⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3425,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨Z1820,(R Z5783 u120 120),Z1820,Z1820⟩,Z2658⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3666,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u21 Z1163 21),Z5033,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u121 Z2106 121),(R (R Z6624 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2853 u120 120)⟩,⟨⟨(R Z614 u108 108),Z4060,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),Z5159,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R (R Z7335 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z772,Z4348,Z772,Z772⟩,⟨(R u30 Z1525 30),(R Z5404 u120 120),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2464,(R (R Z7734 u98 98) u108 108),Z2464,Z2464⟩,Z3259⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3493,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z982 91),Z4676,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1874 37),(R Z5863 u120 120),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2687⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,⟨Z1201,Z5071,Z1201,Z1201⟩,⟨(R Z2168 u98 98),(R (R Z7110 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z2881⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),Z5181,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2353,(R Z7450 u98 98),Z2353,Z2353⟩,(R Z3103 u108 108)⟩,⟨⟨Z796,Z4412,Z796,Z796⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,(R (R (R Z7769 u40 40) u104 104) u108 108),Z2548,Z2548⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u68 68),Z4908,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1896 101),(R (R Z6370 u40 40) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2734 101)⟩,⟨⟨Z504,Z3817,Z504,Z504⟩,⟨Z1232,Z5093,Z1232,Z1232⟩,⟨Z2224,(R Z7152 u108 108),Z2224,Z2224⟩,(R u121 Z2940 121)⟩,⟨⟨(R u70 Z699 70),Z4204,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1447,(R Z5231 u120 120),Z1447,Z1447⟩,⟨Z2389,(R (R Z7524 u98 98) u108 108),Z2389,Z2389⟩,Z3158⟩,⟨⟨(R Z829 u72 72),Z4476,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1651,Z5663,Z1651,Z1651⟩,⟨Z2580,(R (R Z7804 u40 40) u104 104),Z2580,Z2580⟩,Z3303⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3619,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5001,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u37 Z1972 37),(R Z6564 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2797⟩,⟨⟨(R u91 Z550 91),Z3862,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1324 30),Z5131,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2242,(R (R Z7250 u98 98) u108 108),Z2242,Z2242⟩,(R u57 Z2956 57)⟩,⟨⟨Z745,Z4272,Z745,Z745⟩,⟨(R u30 Z1507 30),Z5356,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2433,(R Z7649 u98 98),Z2433,Z2433⟩,(R Z3208 u94 94)⟩,⟨⟨Z904,(R Z4540 u120 120),Z904,Z904⟩,⟨Z1729,(R Z5748 u120 120),Z1729,Z1729⟩,⟨Z2639,(R Z7827 u108 108),Z2639,Z2639⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,Z4620,Z936,Z936⟩,⟨(R u4 Z1828 4),Z5800,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2662⟩,⟨⟨Z406,Z3704,Z406,Z406⟩,⟨Z1181,(R Z5052 u120 120),Z1181,Z1181⟩,⟨Z2128,(R Z6648 u108 108),Z2128,Z2128⟩,(R Z2857 u120 120)⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨(R u91 Z1385 91),Z5164,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2330,(R (R Z7371 u40 40) u104 104),Z2330,Z2330⟩,Z3069⟩,⟨⟨Z776,Z4364,Z776,Z776⟩,⟨(R u27 Z1558 27),(R Z5412 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z7742 u40 40) u98 98) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3265⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3509,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1002,Z4692,Z1002,Z1002⟩,⟨(R u37 Z1879 37),(R (R Z6202 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2694 u120 120)⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨(R u8 Z1209 8),Z5076,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2175,(R (R (R Z7129 u40 40) u98 98) u104 104),Z2175,Z2175⟩,(R u57 Z2915 57)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u27 Z1403 27),Z5185,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,(R (R Z7463 u40 40) u104 104),Z2367,Z2367⟩,(R u57 Z3112 57)⟩,⟨⟨Z806,Z4428,Z806,Z806⟩,⟨(R u91 Z1597 91),Z5471,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2557,(R (R Z7773 u40 40) u104 104),Z2557,Z2557⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u68 68),Z4953,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6456 u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2753⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨(R (R Z1251 u72 72) u120 120),Z5108,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2228,Z7168,Z2228,Z2228⟩,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z708 70),Z4220,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u21 Z1461 21),Z5296,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2406,(R (R (R Z7539 u40 40) u104 104) u108 108),Z2406,Z2406⟩,(R u30 Z3178 30)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4492,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1655 u94 94),Z5673,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2590 u98 98),(R (R Z7808 u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3635,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R u101 Z1996 101),(R (R (R Z6604 u40 40) u104 104) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2803 u120 120)⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1347,Z5135,Z1347,Z1347⟩,⟨(R u37 Z2278 37),(R (R (R Z7265 u40 40) u104 104) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z754,Z4288,Z754,Z754⟩,⟨(R u30 Z1511 30),Z5361,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2438,Z7658,Z2438,Z2438⟩,Z3219⟩,⟨⟨Z909,Z4556,Z909,Z909⟩,⟨Z1737,Z5761,Z1737,Z1737⟩,Z2646,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u4 Z1838 4),Z5820,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2666⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1193,Z5059,Z1193,Z1193⟩,⟨Z2137,Z7053,Z2137,Z2137⟩,Z2863⟩,⟨⟨(R Z639 u5 5),Z4096,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),Z5172,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R (R Z7375 u40 40) u104 104),Z2341,Z2341⟩,Z3076⟩,⟨⟨Z784,Z4380,Z784,Z784⟩,⟨(R u27 Z1565 27),Z5417,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z7746 u40 40) u98 98) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3269⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3519,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1011,Z4708,Z1011,Z1011⟩,⟨(R u37 Z1885 37),(R Z6256 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2698 u120 120)⟩,⟨⟨Z485,Z3784,Z485,Z485⟩,⟨(R u8 Z1217 8),Z5082,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2207,(R (R Z7137 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2931 121)⟩,⟨⟨(R u30 Z677 30),Z4168,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1423 91),(R Z5189 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,(R (R Z7467 u40 40) u104 104),Z2376,Z2376⟩,(R u121 Z3137 121)⟩,⟨⟨Z815,Z4444,Z815,Z815⟩,⟨(R u30 Z1621 30),Z5550,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2562,Z7784,Z2562,Z2562⟩,Z3288⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3598,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4957,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1913 37),(R Z6536 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2766⟩,⟨⟨(R u27 Z518 27),Z3832,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5113,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2232,(R Z7205 u98 98),Z2232,Z2232⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z720 u94 94),(R Z4240 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1496 u94 94),Z5316,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,(R (R Z7543 u40 40) u104 104),Z2418,Z2418⟩,Z3192⟩,⟨⟨(R Z878 u85 85),Z4508,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨Z2594,(R (R Z7812 u40 40) u104 104),Z2594,Z2594⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3642,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1134,Z5020,Z1134,Z1134⟩,⟨(R u101 Z2000 101),(R (R Z6612 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2812⟩,⟨⟨Z578,Z3881,Z578,Z578⟩,⟨(R Z1356 u94 94),Z5148,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2299,(R (R Z7269 u40 40) u104 104),Z2299,Z2299⟩,(R u121 Z2980 121)⟩,⟨⟨Z759,Z4304,Z759,Z759⟩,⟨(R u30 Z1515 30),Z5379,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2445,(R (R Z7663 u40 40) u104 104),Z2445,Z2445⟩,Z3234⟩,⟨⟨Z920,Z4572,Z920,Z920⟩,⟨Z1788,Z5773,Z1788,Z1788⟩,Z2650,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z4592,Z929,Z929⟩,⟨Z1814,Z5778,Z1814,Z1814⟩,Z2655⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3661,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u21 Z1151 21),Z5027,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2096 121),(R (R Z6619 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2830⟩,⟨⟨Z603,Z3888,Z603,Z603⟩,⟨(R u91 Z1378 91),Z5155,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z7300 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z768,Z4323,Z768,Z768⟩,⟨(R u30 Z1521 30),Z5401,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2456 u40 40),Z7683,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5853 u120 120),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2681⟩,⟨⟨(R u65 Z450 65),Z3749,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5067,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7083,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2874⟩,⟨⟨Z647,Z4120,Z647,Z647⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2350,(R (R Z7426 u40 40) u104 104),Z2350,Z2350⟩,Z3100⟩,⟨⟨(R u8 Z791 8),Z4400,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),Z5434,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),(R Z7764 u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3274⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3536,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1028,Z4728,Z1028,Z1028⟩,⟨(R u101 Z1892 101),(R (R Z6320 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z498,Z3813,Z498,Z498⟩,⟨Z1223,Z5089,Z1223,Z1223⟩,⟨(R Z2220 u108 108),(R (R Z7149 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u30 Z687 30),Z4188,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1428 91),(R Z5204 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,(R (R Z7504 u40 40) u104 104),Z2381,Z2381⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z825 u72 72),Z4464,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z5615,Z1642,Z1642⟩,⟨Z2571,(R (R (R Z7801 u40 40) u104 104) u108 108),Z2571,Z2571⟩,Z3297⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3613,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u21 Z1096 21),Z4988,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1969 37),(R (R Z6542 u98 98) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2776⟩,⟨⟨(R u91 Z544 91),Z3859,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5127,Z1307,Z1307⟩,⟨Z2239,(R (R Z7230 u40 40) u104 104),Z2239,Z2239⟩,(R u57 Z2953 57)⟩,⟨⟨Z728,Z4260,Z728,Z728⟩,⟨(R u30 Z1504 30),Z5342,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2430,(R (R (R Z7644 u40 40) u98 98) u104 104),Z2430,Z2430⟩,Z3205⟩,⟨⟨Z897,Z4528,Z897,Z897⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5714,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,(R (R Z7817 u40 40) u104 104),Z2626,Z2626⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,(R Z4608 u120 120),Z933,Z933⟩,⟨Z1821,(R Z5785 u120 120),Z1821,Z1821⟩,Z2659⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3668,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u21 Z1164 21),Z5039,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2112,(R (R Z6628 u40 40) u104 104),Z2112,Z2112⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4068,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1382 91),(R Z5161 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z7354 u40 40) u98 98) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z773,Z4352,Z773,Z773⟩,⟨(R u30 Z1526 30),Z5405,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2465,(R Z7737 u98 98),Z2465,Z2465⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z989,(R Z4680 u120 120),Z989,Z989⟩,⟨(R u37 Z1875 37),(R (R Z6138 u40 40) u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2688⟩,⟨⟨Z475,Z3757,Z475,Z475⟩,⟨Z1206,Z5072,Z1206,Z1206⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7111 u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R Z2882 u40 40)⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),Z5182,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2354,(R (R Z7453 u40 40) u104 104),Z2354,Z2354⟩,Z3105⟩,⟨⟨(R u8 Z797 8),Z4416,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1591 91),Z5447,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,(R (R Z7770 u40 40) u104 104),Z2551,Z2551⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,Z4911,Z1037,Z1037⟩,⟨(R u101 Z1898 101),(R (R Z6371 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2738 101)⟩,⟨⟨Z506,Z3820,Z506,Z506⟩,⟨Z1238,Z5095,Z1238,Z1238⟩,⟨Z2225,(R Z7153 u108 108),Z2225,Z2225⟩,(R u121 Z2941 121)⟩,⟨⟨Z701,Z4208,Z701,Z701⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5271,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2392,(R Z7525 u98 98),Z2392,Z2392⟩,Z3172⟩,⟨⟨Z830,Z4480,Z830,Z830⟩,⟨Z1652,Z5666,Z1652,Z1652⟩,⟨Z2582,(R (R Z7805 u40 40) u104 104),Z2582,Z2582⟩,Z3306⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),Z3620,(R (R u70 (R Z295 u69 69) 70) u72 72),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨(R u21 Z1102 21),Z5002,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1973 37),(R (R Z6570 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u91 Z554 91),Z3863,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1326 30),Z5132,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2243,(R Z7253 u98 98),Z2243,Z2243⟩,(R u121 Z2973 121)⟩,⟨⟨Z748,Z4276,Z748,Z748⟩,⟨(R u30 Z1508 30),Z5357,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2434,(R Z7650 u98 98),Z2434,Z2434⟩,(R Z3209 u94 94)⟩,⟨⟨Z905,Z4544,Z905,Z905⟩,⟨Z1733,Z5755,Z1733,Z1733⟩,⟨Z2641,Z7836,Z2641,Z2641⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),Z4624,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1832,Z5805,Z1832,Z1832⟩,Z2663⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1182,(R Z5053 u120 120),Z1182,Z1182⟩,⟨Z2130,Z6668,Z2130,Z2130⟩,Z2858⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5165,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,(R (R Z7372 u40 40) u104 104),Z2335,Z2335⟩,Z3073⟩,⟨⟨Z777,Z4368,Z777,Z777⟩,⟨(R u27 Z1559 27),(R Z5413 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7743 u40 40) u98 98) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z1003 4),(R Z4696 u120 120),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1880 37),(R (R Z6204 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2695 u120 120)⟩,⟨⟨Z482,Z3776,Z482,Z482⟩,⟨Z1210,Z5078,Z1210,Z1210⟩,⟨Z2188,(R Z7133 u98 98),Z2188,Z2188⟩,(R u57 Z2916 57)⟩,⟨⟨Z672,Z4156,Z672,Z672⟩,⟨(R u27 Z1404 27),Z5186,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,(R (R Z7464 u40 40) u104 104),Z2368,Z2368⟩,(R u57 Z3118 57)⟩,⟨⟨Z807,Z4432,Z807,Z807⟩,⟨(R u91 Z1598 91),Z5472,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,(R (R Z7774 u40 40) u104 104),Z2559,Z2559⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1041 u68 68),Z4954,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1905,(R (R Z6462 u40 40) u104 104),Z1905,Z1905⟩,Z2755⟩,⟨⟨Z510,Z3828,Z510,Z510⟩,⟨(R (R Z1252 u72 72) u120 120),Z5109,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2229,Z7170,Z2229,Z2229⟩,(R u121 Z2945 121)⟩,⟨⟨Z710,Z4228,Z710,Z710⟩,⟨(R u21 Z1467 21),Z5310,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2414,(R (R Z7540 u40 40) u104 104),Z2414,Z2414⟩,Z3179⟩,⟨⟨(R u65 Z859 65),Z4496,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u94 94),(R Z5676 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2591 u98 98),(R (R Z7809 u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3313⟩⟩,⟨⟨⟨Z300,Z3637,Z300,Z300⟩,⟨(R u30 Z1110 30),Z5015,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u101 Z1997 101),(R (R Z6606 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2805 u120 120)⟩,⟨⟨Z566,Z3874,Z566,Z566⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨(R u37 Z2285 37),(R (R Z7266 u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z755,Z4292,Z755,Z755⟩,⟨(R u30 Z1512 30),Z5376,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2439,(R (R (R Z7660 u40 40) u104 104) u108 108),Z2439,Z2439⟩,Z3220⟩,⟨⟨Z911,Z4560,Z911,Z911⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,Z2647,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5821,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2667⟩,⟨⟨(R u65 Z437 65),Z3742,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1194,Z5061,Z1194,Z1194⟩,⟨Z2140,(R (R Z7060 u40 40) u104 104),Z2140,Z2140⟩,Z2864⟩,⟨⟨(R Z640 u5 5),Z4104,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),Z5173,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R (R Z7376 u40 40) u104 104),Z2342,Z2342⟩,Z3077⟩,⟨⟨(R u8 Z785 8),Z4384,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1566 27),Z5422,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7747 u40 40) u98 98) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3521,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1016,(R Z4712 u120 120),Z1016,Z1016⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6262 u40 40) u104 104),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R Z2699 u120 120)⟩,⟨⟨Z486,Z3786,Z486,Z486⟩,⟨(R u8 Z1218 8),Z5083,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2209,(R (R (R Z7145 u40 40) u104 104) u108 108),Z2209,Z2209⟩,(R u121 Z2932 121)⟩,⟨⟨Z678,Z4172,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5190,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,(R Z7469 u108 108),Z2377,Z2377⟩,(R u121 Z3138 121)⟩,⟨⟨Z816,Z4448,Z816,Z816⟩,⟨(R u30 Z1622 30),Z5587,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2563,(R (R (R Z7797 u40 40) u104 104) u108 108),Z2563,Z2563⟩,Z3291⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3601,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4964,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1939 101),(R (R (R Z6537 u40 40) u98 98) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2767⟩,⟨⟨(R u27 Z522 27),Z3833,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5114,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2233,(R (R Z7207 u40 40) u104 104),Z2233,Z2233⟩,(R u57 Z2949 57)⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨(R (R Z1498 u85 85) u94 94),Z5325,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2420,(R (R Z7544 u40 40) u104 104),Z2420,Z2420⟩,Z3195⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5702 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R (R Z7813 u40 40) u104 104),Z2600,Z2600⟩,Z3317⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3644,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u70 Z1137 70),Z5022,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u57 Z2067 57),(R (R Z6614 u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2813⟩,⟨⟨(R u4 Z580 4),Z3882,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R Z1358 u94 94),Z5150,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2304 101),(R (R Z7270 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z760,Z4308,Z760,Z760⟩,⟨(R u30 Z1516 30),Z5380,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2447,(R (R Z7664 u40 40) u104 104),Z2447,Z2447⟩,Z3239⟩,⟨⟨Z922,(R Z4576 u120 120),Z922,Z922⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,Z2651,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨Z1817,(R Z5779 u120 120),Z1817,Z1817⟩,Z2656⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3663,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u21 Z1152 21),Z5028,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2100 121),(R (R Z6620 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2847⟩,⟨⟨(R Z612 u68 68),Z4052,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1379 91),Z5156,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R (R Z7312 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z770,Z4328,Z770,Z770⟩,⟨(R u30 Z1522 30),Z5402,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R Z2460 u40 40),Z7685,(R Z2460 u40 40),(R Z2460 u40 40)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4668,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5854,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,Z2682⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,⟨Z1199,(R Z5069 u120 120),Z1199,Z1199⟩,⟨(R Z2166 u108 108),(R (R Z7087 u40 40) u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2877⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,⟨(R u27 Z1396 27),Z5178,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2351,(R Z7427 u108 108),Z2351,Z2351⟩,(R Z3101 u108 108)⟩,⟨⟨(R u8 Z794 8),Z4404,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1585 91),(R Z5439 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R Z7765 u98 98),Z2537,Z2537⟩,Z3275⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3539,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1030,Z4732,Z1030,Z1030⟩,⟨(R u101 Z1894 101),(R Z6362 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2729 101)⟩,⟨⟨Z499,Z3814,Z499,Z499⟩,⟨Z1228,Z5090,Z1228,Z1228⟩,⟨(R Z2221 u108 108),(R (R Z7150 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u30 Z690 30),Z4192,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1429 91),Z5206,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z7510,Z2382,Z2382⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z827 u72 72),Z4468,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1649,Z5616,Z1649,Z1649⟩,⟨Z2574,(R (R (R Z7802 u40 40) u104 104) u108 108),Z2574,Z2574⟩,Z3300⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3614,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4992,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u37 Z1970 37),(R Z6548 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2777⟩,⟨⟨(R u91 Z546 91),Z3860,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1319 30),Z5128,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2240,(R Z7231 u108 108),Z2240,Z2240⟩,(R u57 Z2954 57)⟩,⟨⟨Z733,Z4264,Z733,Z733⟩,⟨(R u30 Z1505 30),Z5353,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2431,(R (R Z7645 u98 98) u108 108),Z2431,Z2431⟩,(R Z3206 u94 94)⟩,⟨⟨Z898,Z4532,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5715,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2630,(R Z7822 u108 108),Z2630,Z2630⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z4612,Z934,Z934⟩,⟨(R u4 Z1822 4),Z5787,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2660⟩,⟨⟨(R u8 Z361 8),Z3670,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1173,Z5040,Z1173,Z1173⟩,⟨Z2117,(R Z6630 u108 108),Z2117,Z2117⟩,(R Z2855 u120 120)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4072,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1383 91),Z5162,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R Z7362 u40 40) u104 104),Z2325,Z2325⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z774,(R Z4356 u120 120),Z774,Z774⟩,⟨Z1553,(R Z5408 u120 120),Z1553,Z1553⟩,⟨Z2471,(R Z7738 u98 98),Z2471,Z2471⟩,Z3263⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3496,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z992 4),Z4684,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1876 37),(R (R Z6140 u40 40) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2689⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨(R u8 Z1207 8),Z5073,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2170,Z7112,Z2170,Z2170⟩,(R Z2884 u40 40)⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),(R Z5183 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2355,(R (R (R Z7461 u40 40) u104 104) u108 108),Z2355,Z2355⟩,(R u57 Z3106 57)⟩,⟨⟨Z800,Z4420,Z800,Z800⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2553,(R (R Z7771 u40 40) u104 104),Z2553,Z2553⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u68 68),Z4939,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1899 101),(R (R Z6372 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨(R Z1248 u72 72),Z5103,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2226,(R Z7157 u108 108),Z2226,Z2226⟩,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z702 70),Z4212,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5276,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2401,(R Z7528 u98 98),Z2401,Z2401⟩,(R u30 Z3173 30)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4484,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1653 u94 94),Z5670,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2585,(R (R Z7806 u40 40) u104 104),Z2585,Z2585⟩,Z3309⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),Z3632,(R (R u70 (R Z296 u69 69) 70) u72 72),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5012,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1974 37),(R (R Z6572 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2801 u120 120)⟩,⟨⟨(R u91 Z555 91),Z3864,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨Z2245,(R Z7254 u98 98),Z2245,Z2245⟩,(R u121 Z2974 121)⟩,⟨⟨Z752,Z4280,Z752,Z752⟩,⟨(R u30 Z1509 30),(R Z5359 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2435,(R Z7651 u98 98),Z2435,Z2435⟩,(R Z3210 u94 94)⟩,⟨⟨Z906,Z4548,Z906,Z906⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,Z2642,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u4 Z1833 4),(R Z5812 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2664⟩,⟨⟨(R u1 Z411 1),Z3716,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1183,Z5057,Z1183,Z1183⟩,⟨Z2132,Z6676,Z2132,Z2132⟩,Z2860⟩,⟨⟨Z631,Z4088,Z631,Z631⟩,⟨(R u91 Z1388 91),Z5169,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z7373 u40 40) u104 104),Z2339,Z2339⟩,Z3074⟩,⟨⟨(R u8 Z782 8),Z4372,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1560 27),(R Z5414 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2485 u104 104),(R (R (R Z7744 u40 40) u98 98) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z1005 4),Z4700,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1882 37),(R Z6206 u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2696 u120 120)⟩,⟨⟨Z483,Z3780,Z483,Z483⟩,⟨(R u8 Z1211 8),Z5079,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2191,(R Z7134 u98 98),Z2191,Z2191⟩,(R u57 Z2929 57)⟩,⟨⟨(R u30 Z674 30),Z4160,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1421 91),(R Z5187 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,(R (R Z7465 u40 40) u104 104),Z2371,Z2371⟩,(R u121 Z3132 121)⟩,⟨⟨Z809,Z4436,Z809,Z809⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨Z2560,(R (R Z7775 u40 40) u104 104),Z2560,Z2560⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1044 21),Z4955,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1910 37),(R (R Z6464 u40 40) u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2758⟩,⟨⟨Z511,Z3829,Z511,Z511⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5111 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2230,(R (R Z7180 u40 40) u104 104),Z2230,Z2230⟩,Z2946⟩,⟨⟨(R u70 Z712 70),Z4232,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5314,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2415,(R (R Z7541 u40 40) u104 104),Z2415,Z2415⟩,Z3186⟩,⟨⟨(R u65 Z866 65),(R Z4500 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,Z5678,Z1657,Z1657⟩,⟨(R Z2592 u98 98),(R (R Z7810 u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3639,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 Z1113 30),Z5018,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1998 101),(R (R Z6608 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2806⟩,⟨⟨(R u4 Z574 4),Z3875,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R Z1354 u94 94),Z5137,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2291 37),(R (R Z7267 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z757,Z4296,Z757,Z757⟩,⟨(R u30 Z1513 30),Z5377,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2441,(R (R Z7661 u40 40) u104 104),Z2441,Z2441⟩,Z3225⟩,⟨⟨Z914,Z4564,Z914,Z914⟩,⟨Z1773,Z5767,Z1773,Z1773⟩,Z2648,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z4648,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5841,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,Z2675⟩,⟨⟨(R u65 Z441 65),Z3745,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1195 u85 85),Z5064,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2150,(R Z7061 u108 108),Z2150,Z2150⟩,Z2868⟩,⟨⟨(R Z642 u5 5),(R Z4108 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1392 91),(R Z5174 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,(R Z7378 u108 108),Z2345,Z2345⟩,Z3089⟩,⟨⟨(R u8 Z786 8),Z4388,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R (R Z7750 u98 98) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R Z4716 u120 120),Z1019,Z1019⟩,⟨(R u101 Z1889 101),(R (R Z6264 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2700⟩,⟨⟨Z488,Z3787,Z488,Z488⟩,⟨Z1219,(R Z5084 u120 120),Z1219,Z1219⟩,⟨Z2214,(R (R Z7146 u40 40) u104 104),Z2214,Z2214⟩,(R u121 Z2933 121)⟩,⟨⟨(R u30 Z681 30),(R Z4176 u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1425 91),Z5191,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,(R Z7473 u108 108),Z2378,Z2378⟩,(R u121 Z3142 121)⟩,⟨⟨Z819,Z4452,Z819,Z819⟩,⟨Z1631,Z5588,Z1631,Z1631⟩,⟨Z2564,(R (R (R Z7798 u40 40) u104 104) u108 108),Z2564,Z2564⟩,Z3293⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3602,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4969,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2768⟩,⟨⟨(R u27 Z531 27),Z3835,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5115,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2235,(R Z7208 u108 108),Z2235,Z2235⟩,(R u57 Z2950 57)⟩,⟨⟨Z725,Z4248,Z725,Z725⟩,⟨(R u30 Z1501 30),Z5328,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2421,(R (R Z7545 u40 40) u104 104),Z2421,Z2421⟩,Z3196⟩,⟨⟨Z885,Z4516,Z885,Z885⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5705,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2616,(R (R Z7814 u40 40) u104 104),Z2616,Z2616⟩,Z3319⟩⟩,⟨⟨⟨Z345,Z3645,Z345,Z345⟩,⟨(R u70 Z1140 70),Z5023,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u57 Z2080 57),(R (R Z6616 u40 40) u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z2815⟩,⟨⟨(R u4 Z583 4),Z3883,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R u27 Z1364 27),Z5151,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2307 101),(R (R Z7271 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z761,Z4312,Z761,Z761⟩,⟨(R u30 Z1517 30),Z5381,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2448,(R (R Z7665 u40 40) u104 104),Z2448,Z2448⟩,Z3240⟩,⟨⟨Z924,Z4580,Z924,Z924⟩,⟨Z1801,(R Z5775 u120 120),Z1801,Z1801⟩,Z2652,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z4600,Z931,Z931⟩,⟨Z1818,Z5780,Z1818,Z1818⟩,Z2657⟩,⟨⟨(R Z352 u69 69),Z3665,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1161 21),Z5029,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2102 121),(R (R Z6622 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2850⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4056,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1380 91),Z5158,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z7333 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z771,Z4332,Z771,Z771⟩,⟨(R u30 Z1524 30),Z5403,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2461 u40 40),(R (R (R Z7733 u40 40) u98 98) u104 104),(R Z2461 u40 40),(R Z2461 u40 40)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4672,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1873 37),(R Z5857 u120 120),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2683⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R Z1200 u85 85),Z5070,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7108 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R Z2880 u40 40)⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z5180,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2352,(R (R (R Z7445 u40 40) u98 98) u104 104),Z2352,Z2352⟩,(R Z3102 u108 108)⟩,⟨⟨(R u8 Z795 8),(R Z4408 u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1586 91),Z5440,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,(R Z7767 u98 98),Z2541,Z2541⟩,Z3276⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3546,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1033,Z4906,Z1033,Z1033⟩,⟨(R u101 Z1895 101),(R (R Z6369 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2732 101)⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨Z1229,Z5091,Z1229,Z1229⟩,⟨Z2222,(R (R Z7151 u40 40) u104 104),Z2222,Z2222⟩,(R u121 Z2939 121)⟩,⟨⟨Z698,Z4200,Z698,Z698⟩,⟨(R u91 Z1430 91),Z5210,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,(R (R (R Z7523 u40 40) u98 98) u104 104),Z2388,Z2388⟩,Z3155⟩,⟨⟨(R Z828 u72 72),Z4472,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1650,Z5661,Z1650,Z1650⟩,⟨Z2578,(R (R Z7803 u40 40) u104 104),Z2578,Z2578⟩,Z3302⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3616,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u21 Z1099 21),(R Z4998 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R Z6556 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2778⟩,⟨⟨(R u91 Z548 91),Z3861,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨Z2241,(R (R (R Z7249 u40 40) u98 98) u104 104),Z2241,Z2241⟩,(R u57 Z2955 57)⟩,⟨⟨Z739,Z4268,Z739,Z739⟩,⟨(R u30 Z1506 30),Z5354,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2432,(R Z7648 u98 98),Z2432,Z2432⟩,(R Z3207 u94 94)⟩,⟨⟨Z901,Z4536,Z901,Z901⟩,⟨Z1726,Z5716,Z1726,Z1726⟩,⟨Z2632,(R Z7826 u108 108),Z2632,Z2632⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4616,Z935,Z935⟩,⟨(R u4 Z1827 4),Z5788,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2661⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3703,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1180,(R Z5051 u120 120),Z1180,Z1180⟩,⟨Z2126,(R Z6636 u108 108),Z2126,Z2126⟩,(R Z2856 u120 120)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4076,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1384 91),Z5163,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R (R (R Z7370 u40 40) u104 104) u108 108),Z2329,Z2329⟩,Z3052⟩,⟨⟨Z775,Z4360,Z775,Z775⟩,⟨(R u27 Z1554 27),Z5409,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,(R (R (R (R Z7741 u40 40) u98 98) u104 104) u108 108),Z2477,Z2477⟩,Z3264⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3508,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1001 4),Z4688,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1878 37),Z6148,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2693⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨Z1208,Z5074,Z1208,Z1208⟩,⟨Z2171,Z7116,Z2171,Z2171⟩,(R Z2885 u40 40)⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),Z5184,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R (R Z7462 u40 40) u104 104),Z2358,Z2358⟩,(R u57 Z3111 57)⟩,⟨⟨Z804,Z4424,Z804,Z804⟩,⟨(R u91 Z1596 91),Z5464,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2554,(R (R Z7772 u40 40) u104 104),Z2554,Z2554⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u68 68),Z4943,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1901 101),(R Z6454 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2748 u85 85)⟩,⟨⟨Z508,Z3824,Z508,Z508⟩,⟨(R (R Z1250 u72 72) u120 120),Z5106,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2227,Z7162,Z2227,Z2227⟩,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z706 70),Z4216,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5283,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2404,(R (R Z7531 u40 40) u104 104),Z2404,Z2404⟩,(R u30 Z3174 30)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4488,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1654 u94 94),Z5671,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2588 u98 98),(R (R Z7807 u40 40) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),Z3633,(R (R u70 (R Z297 u69 69) 70) u72 72),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u30 Z1106 30),Z5013,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1995 101),(R (R (R Z6602 u40 40) u104 104) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2802 u120 120)⟩,⟨⟨(R u91 Z557 91),Z3866,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1331,(R Z5134 u120 120),Z1331,Z1331⟩,⟨Z2276,(R (R Z7257 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2975 121)⟩,⟨⟨Z753,Z4284,Z753,Z753⟩,⟨(R u30 Z1510 30),Z5360,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2436,(R (R Z7652 u40 40) u104 104),Z2436,Z2436⟩,Z3211⟩,⟨⟨Z908,Z4552,Z908,Z908⟩,⟨Z1735,Z5760,Z1735,Z1735⟩,Z2644,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R Z4636 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u4 Z1834 4),Z5814,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2665⟩,⟨⟨(R u1 Z415 1),Z3726,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨Z2135,(R (R Z7045 u40 40) u104 104),Z2135,Z2135⟩,Z2861⟩,⟨⟨Z637,Z4092,Z637,Z637⟩,⟨(R u91 Z1389 91),Z5171,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2340,(R (R Z7374 u40 40) u104 104),Z2340,Z2340⟩,Z3075⟩,⟨⟨Z783,Z4376,Z783,Z783⟩,⟨(R u27 Z1564 27),Z5415,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7745 u40 40) u98 98) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u4 Z1008 4),Z4704,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1883 37),Z6210,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2697⟩,⟨⟨Z484,Z3783,Z484,Z484⟩,⟨(R u8 Z1215 8),Z5081,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2193,(R Z7135 u98 98),Z2193,Z2193⟩,(R u121 Z2930 121)⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨(R u91 Z1422 91),(R Z5188 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,(R (R Z7466 u40 40) u104 104),Z2374,Z2374⟩,(R u121 Z3136 121)⟩,⟨⟨Z813,Z4440,Z813,Z813⟩,⟨(R u30 Z1620 30),Z5497,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2561,(R Z7781 u108 108),Z2561,Z2561⟩,Z3284⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3579,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4956,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1911 37),Z6472,(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2764⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5112,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2231,(R (R Z7194 u40 40) u104 104),Z2231,Z2231⟩,(R u57 Z2947 57)⟩,⟨⟨(R u70 Z715 70),Z4236,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5315,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2417,(R (R Z7542 u40 40) u104 104),Z2417,Z2417⟩,Z3187⟩,⟨⟨(R u65 Z872 65),Z4504,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1658 u94 94),(R Z5689 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2593 u98 98),(R (R Z7811 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3641,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u70 Z1133 70),Z5019,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u101 Z1999 101),(R (R Z6610 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2811⟩,⟨⟨(R u4 Z576 4),Z3880,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R Z1355 u94 94),Z5146,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2296 37),(R (R Z7268 u40 40) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z758,(R Z4300 u120 120),Z758,Z758⟩,⟨(R u30 Z1514 30),(R Z5378 u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2442,(R (R Z7662 u40 40) u104 104),Z2442,Z2442⟩,Z3233⟩,⟨⟨Z918,Z4568,Z918,Z918⟩,⟨Z1787,Z5771,Z1787,Z1787⟩,Z2649,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5845,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,Z2676⟩,⟨⟨(R u65 Z443 65),Z3746,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),Z5065,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2162,(R (R Z7074 u40 40) u104 104),Z2162,Z2162⟩,Z2870⟩,⟨⟨(R Z643 u5 5),Z4112,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),Z5175,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2346,(R (R Z7403 u40 40) u104 104),Z2346,Z2346⟩,Z3096⟩,⟨⟨Z787,Z4392,Z787,Z787⟩,⟨Z1577,Z5432,Z1577,Z1577⟩,⟨(R u121 Z2525 121),(R Z7756 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3272⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨Z1022,(R Z4720 u120 120),Z1022,Z1022⟩,⟨(R u101 Z1890 101),Z6276,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u37 Z2703 37)⟩,⟨⟨Z496,Z3810,Z496,Z496⟩,⟨(R u8 Z1220 8),Z5085,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2217 u108 108),(R (R Z7147 u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u30 Z683 30),Z4180,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1426 91),Z5192,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z7486,Z2379,Z2379⟩,(R u121 Z3143 121)⟩,⟨⟨Z822,(R Z4456 u120 120),Z822,Z822⟩,⟨Z1640,Z5608,Z1640,Z1640⟩,⟨Z2567,(R (R (R Z7799 u40 40) u104 104) u108 108),Z2567,Z2567⟩,Z3294⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3603,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4981,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R (R Z6539 u40 40) u98 98) u104 104),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2771⟩,⟨⟨Z534,Z3854,Z534,Z534⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5116,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2236,Z7213,Z2236,Z2236⟩,(R u57 Z2951 57)⟩,⟨⟨Z726,Z4252,Z726,Z726⟩,⟨(R u30 Z1502 30),Z5330,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2427,(R Z7549 u108 108),Z2427,Z2427⟩,Z3198⟩,⟨⟨Z894,Z4520,Z894,Z894⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5711,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2618,(R (R Z7815 u40 40) u104 104),Z2618,Z2618⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3647,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5024,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2086,(R (R Z6617 u40 40) u104 104),Z2086,Z2086⟩,Z2824⟩,⟨⟨Z588,Z3884,Z588,Z588⟩,⟨(R u27 Z1374 27),Z5152,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2310 101),(R Z7272 u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z764,Z4316,Z764,Z764⟩,⟨(R u30 Z1518 30),Z5388,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2451,(R (R Z7666 u40 40) u104 104),Z2451,Z2451⟩,Z3245⟩,⟨⟨Z926,Z4584,Z926,Z926⟩,⟨Z1812,Z5776,Z1812,Z1812⟩,Z2653,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29201 ok29201)
