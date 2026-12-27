import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s28463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 9371783753541599313964) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595480224) (lf 12617932860) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16443547861) (lf 90167201792036) (lf 16443547861) (lf 16443547861))) (node (node (lf 1215997190170861574) (lf 138552693194836) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449468943) (lf 963880283903017018) (lf 7449468943) (lf 7449468943)) (node (lf 8120967253) (lf 999873890375270408) (lf 8120967253) (lf 8120967253)) (node (lf 70927023841345) (lf 140746079174724) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10404369013426501156891) (lf 6346436651858344083484) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 9298240000213807661152) (lf 1564857) (lf 1564857)) (node (lf 131407277777123) (lf 103358656905228) (lf 131407277777123) (lf 131407277777123)) (lf 3375401)) (node (node (lf 123708011454623) (lf 9297942726354516951070) (lf 123708011454623) (lf 123708011454623)) (node (lf 95509714830349899919622172) (lf 9529876494) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69826438291503) (lf 10335322138) (lf 69826438291503) (lf 69826438291503)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 9298113870836938735660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 126458200129735) (lf 16576774212) (lf 126458200129735) (lf 126458200129735)) (node (lf 1153058410315284712) (lf 846773494217146416) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147957907) (lf 136354877866086) (lf 12147957907) (lf 12147957907)) (node (lf 26941189365801) (lf 8855446067257749012544) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364418591) (lf 792708308456046600) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926084087873) (lf 15570141288) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12684861595) (lf 8264916049926136627228) (lf 12684861595) (lf 12684861595)) (node (lf 4362543145) (lf 98415417589768) (lf 4362543145) (lf 4362543145)) (node (lf 62129454243881) (lf 1153030364848504844) (lf 62129454243881) (lf 62129454243881)) (lf 3522871)) (node (node (lf 15235080355) (lf 9371720700947792756776) (lf 15235080355) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 1071955127940530202) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129856946225) (lf 6493992592248802672672) (lf 62129856946225) (lf 62129856946225)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 9371972904725949218860) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 15570108467) (lf 7449862223) (lf 7449862223)) (node (lf 68727732019261) (lf 999895881548021808) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677910035) (lf 9150359763266782461976) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783081) (lf 1144031966519083094) (lf 106114751783081) (lf 106114751783081)) (node (lf 8657838113) (lf 9445804897225986129928) (lf 8657838113) (lf 8657838113)) (lf 3162371)) (node (node (lf 88521357582479) (lf 9371783744745506291740) (lf 88521357582479) (lf 88521357582479)) (node (lf 8254890043) (lf 98416625664012) (lf 8254890043) (lf 8254890043)) (node (lf 132506789388457) (lf 6051252710184853962766) (lf 132506789388457) (lf 132506789388457)) (lf 3227975)) (node (node (lf 125906229436549) (lf 1144024267790204968) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 1044923082466983968) (lf 12953575583) (lf 12953575583)) (node (lf 17248952497) (lf 846764698124124192) (lf 17248952497) (lf 17248952497)) (lf 131951596797976))) (node (node (node (lf 110511187370119) (lf 138551351017536) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915728511141) (lf 9371981913024715604014) (lf 103915728511141) (lf 103915728511141)) (node (lf 16376307922) (lf 127550597431347) (lf 16376307922) (lf 16376307922)) (node (lf 141304358985967) (lf 1044943972181000260) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2214797321) (lf 8486511163792654336024) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 9150548947436481200212) (lf 1482931) (lf 1482931)) (node (lf 57731139018789) (lf 792723697592205324) (lf 57731139018789) (lf 57731139018789)) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 9150620974244193681436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064504349) (lf 122057803939852) (lf 33539064504349) (lf 33539064504349)) (node (lf 893035) (lf 1044913186124136462) (lf 893035) (lf 893035)) (lf 3514795)) (node (node (lf 15503515811) (lf 9150666016837537234984) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 1044933530847346724) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859763) (lf 999887085454999584) (lf 1859763) (lf 1859763)) (lf 136349911810076)))) (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (node (lf 128104447402121) (lf 9371810775139363586092) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 135802303381564) (lf 581699) (lf 581699)) (node (lf 991351) (lf 122056797306916) (lf 991351) (lf 991351))) (node (node (lf 9961593105864873598982) (lf 136353804124246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105015240155279) (lf 8486457139288823463994) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549291054145634328) (lf 84671522357256) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70927023743073) (lf 130855172161606) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 86871888846994) (lf 7822176177757792567324) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564851) (lf 8855473108646722584676) (lf 1564851) (lf 1564851)) (node (lf 128108608413863) (lf 103361341259788) (lf 128108608413863) (lf 128108608413863)) (lf 3244331)) (node (node (lf 123708011454617) (lf 9298194927933650157598) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399599773) (lf 999897533097164814) (lf 103916399599773) (lf 103916399599773)) (node (lf 110621361578709332567638062) (lf 108861986488346) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 8855401020266358947884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638012103) (lf 140754065293380) (lf 15638012103) (lf 15638012103)) (node (lf 1153058410315186360) (lf 96764271558704) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147990681) (lf 138555109113976) (lf 12147990681) (lf 12147990681)) (node (lf 62126769446959) (lf 9298185939426093072448) (lf 62126769446959) (lf 62126769446959)) (node (lf 140202833862871) (lf 999873890375729160) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358904001) (lf 17180917868) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 18144022454287) (lf 9297933718055750565916) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 74771354509320) (lf 12416622761) (lf 12416622761)) (node (lf 66527500738601) (lf 15972810764) (lf 66527500738601) (lf 66527500738601)) (lf 3522875)) (node (node (lf 55528894308389) (lf 7822257249148155150376) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 98417028661280) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129722695729) (lf 90170691190816) (lf 62129722695729) (lf 62129722695729)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 13423296570) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 9372026947921477763116) (lf 7315365933) (lf 7315365933)) (node (lf 1974473) (lf 1466476) (lf 1974473) (lf 1974473)) (node (lf 141304224768189) (lf 12617023548) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671562903) (lf 1080973871933161496) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833321) (lf 1035953272043389028) (lf 132503030833321) (lf 132503030833321)) (node (lf 17248821409) (lf 10334978060) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 122608365609119) (lf 1135017067730141212) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001394393243) (lf 135800692178956) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803273) (lf 792711604306575374) (lf 136905372803273) (lf 136905372803273)) (lf 3162443)) (node (node (lf 8412526037914533249156) (lf 8265105207707556298792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 1071955128343183392) (lf 17114325179) (lf 17114325179)) (node (lf 2056437) (lf 1044923081460056096) (lf 2056437) (lf 2056437)) (lf 92369446043676))) (node (node (node (lf 110512261243017) (lf 15302459492) (lf 110512261243017) (lf 110512261243017)) (node (lf 103365905588388) (lf 8855274923874838855732) (lf 103365905588388) (lf 103365905588388)) (node (lf 118211661586583) (lf 1112519965414375528) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358756543) (lf 14898937924) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88520954929289) (lf 8486529178191163850776) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 8486511197877514797142) (lf 1482805) (lf 1482805)) (node (lf 128108474425509) (lf 11006148620) (lf 128108474425509) (lf 128108474425509)) (lf 3260687)) (node (node (lf 53330676293657) (lf 9298275991627431346204) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 12013371404) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007723) (lf 6936714446720102334490) (lf 1007723) (lf 1007723)) (lf 3408231)) (node (node (lf 8486285992611741450374) (lf 9150368781461153497132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 1071955128611618852) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121131093) (lf 1071944679627259936) (lf 8121131093) (lf 8121131093)) (lf 94568603549726)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 1035937877001551916) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 135802974158916) (lf 1630279) (lf 1630279)) (node (lf 2040055) (lf 140748495257636) (lf 2040055) (lf 2040055))) (node (node (lf 11678113926) (lf 136354475212896) (lf 11678113926) (lf 11678113926)) (node (lf 131404458745999) (lf 9298167921729048674362) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 6493992579054663139336) (lf 6376087579) (lf 6376087579)) (node (lf 70926889590881) (lf 9445777909713082318918) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1286173) (lf 9150341751067296202780) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 9372063007504822370404) (lf 1564823) (lf 1564823)) (node (lf 9076843046387410583718) (lf 122052099473420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569)) (node (node (lf 1008911880453079192) (lf 900814494748737576) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557138589) (lf 1071955127135223822) (lf 106115557138589) (lf 106115557138589)) (node (lf 139654084813030) (lf 130852219371546) (lf 139654084813030) (lf 139654084813030)) (lf 3506547))) (node (node (node (lf 1105927) (lf 139649520484396) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370924) (lf 8412724198492798189612) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 127556839325832) (lf 999907980940656710) (lf 127556839325832) (lf 127556839325832)) (node (lf 8523833403) (lf 8560181059691454447664) (lf 8523833403) (lf 8523833403))) (node (node (lf 12147990661) (lf 7895963151853741735960) (lf 12147990661) (lf 12147990661)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 139653010940118) (lf 108860778528776) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304224686273) (lf 9445777922907221852254) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 34636831121423) (lf 7084387479601361141788) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526425) (lf 12013600776) (lf 12953526425) (lf 12953526425)) (node (lf 13282196226605860044840) (lf 1153043558988234764) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3547567)) (node (node (lf 99517145063587) (lf 9150449844055423057960) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341807) (lf 1112497970349654048) (lf 4228341807) (lf 4228341807)) (node (lf 16175194345) (lf 9445471644047699640352) (lf 16175194345) (lf 16175194345)) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 131953878499386) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 8412580084404233699374) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 15972884590) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609606975676) (lf 8560181066288524214332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 7896161310237346398232) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328744) (lf 1117019164847833190) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6778806307) (lf 738678302235164684) (lf 6778806307) (lf 6778806307)) (lf 3260681)) (node (node (lf 122606218076303) (lf 8265105201110486532124) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126003273486450842) (lf 12013043724) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9150666052579048063176) (lf 1044913185855406094) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293515)) (node (node (lf 3154452519) (lf 9371954888128416448552) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 846766893926080548) (lf 1581121) (lf 1581121)) (node (lf 2056439) (lf 8560181050895361425440) (lf 2056439) (lf 2056439)) (lf 105563585773596))) (node (node (node (lf 7379454317793297612932) (lf 16913072252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 9298023803242437673012) (lf 3288719375) (lf 3288719375)) (node (lf 1108003719927611542) (lf 135805658841196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099734106302) (lf 17180917828) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101715631349897) (lf 9372026936926361485336) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685090997) (lf 8486529217773582450784) (lf 12685090997) (lf 12685090997)) (node (lf 127558718603428) (lf 846773490995822604) (lf 127558718603428) (lf 127558718603428)) (lf 3195163)) (node (node (lf 10625756967207516225564) (lf 7084324430306089467934) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 140749501890572) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429788193594314408036) (lf 738675008532152346) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178861)) (node (node (lf 57727649128485) (lf 9150395803058917769260) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197728417) (lf 98418102403120) (lf 141300197728417) (lf 141300197728417)) (node (lf 7852564565) (lf 846766894463025188) (lf 7852564565) (lf 7852564565)) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 7896161321232462676012) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504384708614) (lf 135804584968260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8658034793) (lf 9445777891021384646692) (lf 8658034793) (lf 8658034793))) (node (node (lf 1269907) (lf 131956697071716) (lf 1269907) (lf 1269907)) (node (lf 1071961176731410574) (lf 9298276008120105762874) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 69825498701911) (lf 90169080578056) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889394241) (lf 127558247841886) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 33537319477261) (lf 6862963500321660567580) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023575) (lf 9298276037806919712880) (lf 2023575) (lf 2023575)) (node (lf 62129454243941) (lf 140746078846988) (lf 62129454243941) (lf 62129454243941)) (lf 3359031)) (node (node (lf 319523) (lf 8486276985408123666472) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 16577151002) (lf 139101174472861) (lf 139101174472861)) (node (lf 139654017630382) (lf 1044919783193903130) (lf 139654017630382) (lf 139654017630382)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 123156980039726) (lf 4764803079) (lf 4764803079)) (node (lf 3288703013) (lf 9371954890327439704108) (lf 3288703013) (lf 3288703013)) (node (lf 1486246157188972610) (lf 1112519963132674118) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17114816699) (lf 11812044848) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087519273106) (lf 8855193843688383250456) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11216124835161333661736) (lf 1008923977697722454) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 139652943757470) (lf 130851011411976) (lf 139652943757470) (lf 139652943757470)) (node (lf 9482770506747171700928) (lf 1153049056546488424) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 88521357615255) (lf 8412553052910864777244) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622809) (lf 1112516660436992008) (lf 16711622809) (lf 16711622809)) (node (lf 132506789404841) (lf 130849266565132) (lf 132506789404841) (lf 132506789404841)) (lf 3293509)) (node (node (lf 125906229436579) (lf 1035937876733116456) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341871) (lf 16577200160) (lf 8523341871) (lf 8523341871)) (node (lf 16175194289) (lf 792721502595579936) (lf 16175194289) (lf 16175194289)) (lf 105563317338136))) (node (node (node (lf 9740061028098481635332) (lf 13423345728) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124849165) (lf 8486529190285791756334) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661972979858) (lf 1112516666208354398) (lf 117661972979858) (lf 117661972979858)) (node (lf 2089087) (lf 130854501072956) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 8265105198911463276568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 1135043458961997944) (lf 434227) (lf 434227)) (node (lf 1876069) (lf 1044923081459761164) (lf 1876069) (lf 1876069)) (lf 3195149)) (node (node (lf 7010483411371519295630) (lf 9298167905236374257692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026797) (lf 417804) (lf 35738222026797) (lf 35738222026797)) (node (lf 9150666052579047833768) (lf 127552879132686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211615)) (node (node (lf 11745435815) (lf 8855473075661373751336) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567457) (lf 90167939989540) (lf 70922862567457) (lf 70922862567457)) (node (lf 2056419) (lf 10738303008) (lf 2056419) (lf 2056419)) (lf 123155772080156))) (node (node (node (lf 147337511018500) (lf 125358553464916) (lf 147337511018500) (lf 147337511018500)) (node (lf 61027123601455) (lf 9298239976024551850036) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167513) (lf 1153057310265835630) (lf 5839167513) (lf 5839167513)) (node (lf 2105473) (lf 1153043558988234820) (lf 2105473) (lf 2105473))) (node (node (lf 50031738724379) (lf 6862900449926877265948) (lf 50031738724379) (lf 50031738724379)) (node (lf 16443154597) (lf 8855473106447699329120) (lf 16443154597) (lf 16443154597)) (node (lf 1892455) (lf 999895880608120844) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 106113677910173) (lf 8264916051025648255006) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 806241099852414990) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788193594314358828) (lf 8560136011600552755226) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342701)) (node (node (lf 89464347826477860678582308) (lf 7822257251347178405932) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197630113) (lf 1044933531652653104) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712114357) (lf 891802890871013412) (lf 16712114357) (lf 16712114357)) (lf 138549069316126))))) (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 8412580083304722071596) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933327044768) (lf 16577429564) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443547829) (lf 1153011673150816292) (lf 16443547829) (lf 16443547829))) (node (node (lf 1216014782356905990) (lf 139652204838996) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 61026049777679) (lf 1035937877941076026) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510256153) (lf 78074452492296) (lf 6510256153) (lf 6510256153)) (node (lf 70927023808625) (lf 122059079008326) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10404369013426366930962) (lf 6862945485923151052828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515687) (lf 9372026976508780085344) (lf 1515687) (lf 1515687)) (node (lf 128108608643271) (lf 891816085010481164) (lf 128108608643271) (lf 128108608643271)) (lf 3408169)) (node (node (lf 106113677893785) (lf 963880282023968798) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899516968988) (lf 12013649934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 110621361578709332567834702) (lf 999883785980379162) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 117659287601196) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 9371900847131911159852) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 117661167575174) (lf 130853897093188) (lf 117661167575174) (lf 117661167575174)) (node (lf 9445854497302812360888) (lf 891809487940780080) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295441555) (lf 136355548954736) (lf 14295441555) (lf 14295441555)) (node (lf 62125695688749) (lf 9150593972437638709312) (lf 62125695688749) (lf 62125695688749)) (node (lf 105784551419033653416149022) (lf 103363220307976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304359002361) (lf 130857453863016) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12684894365) (lf 8412490002516081475612) (lf 12684894365) (lf 12684894365)) (node (lf 3825541145) (lf 806222407751811080) (lf 3825541145) (lf 3825541145)) (node (lf 66527500754985) (lf 14898937868) (lf 66527500754985) (lf 66527500754985)) (lf 3359035)) (node (node (lf 1017911383462019235) (lf 900815594260381736) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697964) (lf 1112519960179884058) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70926084202601) (lf 6936714450018637217824) (lf 70926084202601) (lf 70926084202601)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 13423247412) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 9150620983040286703660) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 15570722920) (lf 6375989263) (lf 6375989263)) (node (lf 70926889492541) (lf 1044931877821808688) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080579607) (lf 8265006119719660945432) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 1080987069293920352) (lf 132503030849705) (lf 132503030849705)) (node (lf 17248821471) (lf 9529573388) (lf 17248821471) (lf 17248821471)) (lf 3227907)) (node (node (lf 122606352326807) (lf 963880281889751068) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341787) (lf 98417028366348) (lf 4228341787) (lf 4228341787)) (node (lf 136904835899593) (lf 87970459942926) (lf 136904835899593) (lf 136904835899593)) (lf 3260743)) (node (node (lf 6641602578041397330052) (lf 7896161319033439420456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 1112516662047604768) (lf 17114341567) (lf 17114341567)) (node (lf 1153054011731804336) (lf 891800691847757856) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 136349643374616))) (node (node (node (lf 110512261111943) (lf 139650862661696) (lf 110512261111943) (lf 110512261111943)) (node (lf 11812577444) (lf 7084387492795500675124) (lf 11812577444) (lf 11812577444)) (node (lf 1761367) (lf 127555362193512) (lf 1761367) (lf 1761367)) (node (lf 141304358985951) (lf 108858899480644) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3825410057) (lf 8855446045267516456984) (lf 3825410057) (lf 3825410057)) (node (lf 1532083) (lf 9150593983432754987092) (lf 1532083) (lf 1532083)) (node (lf 64328745918533) (lf 846766893925957644) (lf 64328745918533) (lf 64328745918533)) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 9150666010240467468316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570860085) (lf 135804584968204) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449960547) (lf 87971265249306) (lf 7449960547) (lf 7449960547)) (lf 3391845)) (node (node (lf 11745419399) (lf 9298275998224501112872) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 1112516662316040228) (lf 106115691323553) (lf 106115691323553)) (node (lf 1728691) (lf 1044923081728786464) (lf 1728691) (lf 1728691)) (lf 138548935098396)))) (node (node (node (node (lf 548899) (lf 123156577386536) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 954873083708735532) (lf 101716705222821) (lf 101716705222821)) (node (lf 1459221260487139394) (lf 1071960077420576828) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1040503) (lf 127554355527716) (lf 1040503) (lf 1040503))) (node (node (lf 96217938911367) (lf 139652339056726) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 9150539925943575281722) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956272664) (lf 6051252706886319079432) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 70927023743041) (lf 140750776959046) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 102265185861787) (lf 8264898035527627112476) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466535) (lf 9150621013826612281444) (lf 1466535) (lf 1466535)) (node (lf 131407143297191) (lf 1071960072789655564) (lf 131407143297191) (lf 131407143297191)) (lf 3309867)) (node (node (lf 864779649745649816) (lf 9298239963929923944478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021037) (lf 1044933529370951694) (lf 139100906021037) (lf 139100906021037)) (node (lf 132507192058031) (lf 122056126218266) (lf 132507192058031) (lf 132507192058031)) (lf 3391859))) (node (node (node (lf 1122437) (lf 131952938975276) (lf 1122437) (lf 1122437)) (node (lf 3959808045) (lf 9150548925446248644652) (lf 3959808045) (lf 3959808045)) (node (lf 13490512009) (lf 13288128563) (lf 13490512009) (lf 13490512009)) (node (lf 8523849851) (lf 1071953475719954480) (lf 8523849851) (lf 8523849851))) (node (node (lf 12147957893) (lf 139654620758136) (lf 12147957893) (lf 12147957893)) (node (lf 35737416605737) (lf 9150620994035402981440) (lf 35737416605737) (lf 35737416605737)) (node (lf 123710025162911) (lf 1044909887320522760) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358772929) (lf 140753461313646) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 52229017165851) (lf 9371720694350722990108) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 98415418048520) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642281) (lf 17180917772) (lf 66528037642281) (lf 66528037642281)) (lf 3277117)) (node (node (lf 88255274378863047984037892) (lf 9297996775047603634216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 87968916733984) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70926084186161) (lf 8560027928508030550048) (lf 70926084186161) (lf 70926084186161)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 116560715481146) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 9298276000423524368428) (lf 7315234829) (lf 7315234829)) (node (lf 1974497) (lf 2023532) (lf 1974497) (lf 1974497)) (node (lf 141304224719037) (lf 1044938474622844988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893319) (lf 1117002668952191000) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607917) (lf 1080989268317175908) (lf 132504104607917) (lf 132504104607917)) (node (lf 140752589668512) (lf 1044919782924828684) (lf 140752589668512) (lf 140752589668512)) (lf 3178761)) (node (node (lf 87421577519247) (lf 8412670146501176623132) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 98418102239244) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136905372803241) (lf 96766553096206) (lf 136905372803241) (lf 136905372803241)) (lf 3195211)) (node (node (lf 8412526040113556504708) (lf 9150548923247225389096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 1112519960582537248) (lf 12819226783) (lf 12819226783)) (node (lf 2007267) (lf 87968178536480) (lf 2007267) (lf 2007267)) (lf 94568469331996))) (node (node (node (lf 756688309476966532) (lf 15436677222) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 9297996781644673400884) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 1153049059969204328) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578824415) (lf 15570108484) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10805780617) (lf 8855464059666025971736) (lf 10805780617) (lf 10805780617)) (node (lf 93091568025198314593337380) (lf 9150593984532266614870) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705812644005) (lf 1044925280483049484) (lf 134705812644005) (lf 134705812644005)) (lf 3293455)) (node (node (lf 10625612834976808796184) (lf 6346436652957855711262) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 16576774156) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129722712165) (lf 738675005847797786) (lf 62129722712165) (lf 62129722712165)) (lf 3457383)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 1153011673150677028) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121131061) (lf 792723698934480932) (lf 8121131061) (lf 8121131061)) (lf 95668115193886)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 1080973873275338796) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504854511682) (lf 1466436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2089207) (lf 8560289139485441769508) (lf 2089207) (lf 2089207))) (node (node (lf 11678236815) (lf 138553498501216) (lf 11678236815) (lf 11678236815)) (node (lf 855780697969049742) (lf 9298185936127558189114) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107586587) (lf 6936714436824497684488) (lf 6107586587) (lf 6107586587)) (node (lf 70926889590849) (lf 1071965570348187718) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18143888236557) (lf 9297915703657241051164) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 9372081021903331885156) (lf 2023615) (lf 2023615)) (node (lf 9076870068535266164902) (lf 127550328700940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337)) (node (node (lf 1008911880453062808) (lf 7822194198753371848744) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472885) (lf 1153019920428040206) (lf 139101174472885) (lf 139101174472885)) (node (lf 131957436235950) (lf 140747824168986) (lf 131957436235950) (lf 131957436235950)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 102266258800686) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965354530) (lf 8486511174787770613804) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745551) (lf 1112516664597741638) (lf 745551) (lf 745551)) (node (lf 8255135803) (lf 891809490490933296) (lf 8255135803) (lf 8255135803))) (node (node (lf 14295670941) (lf 8264898033328603856920) (lf 14295670941) (lf 14295670941)) (node (lf 11215908654132681343016) (lf 9298276011418640646208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123160269340830) (lf 122054918258696) (lf 123160269340830) (lf 123160269340830)) (node (lf 141303956250817) (lf 1071978764487721054) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 52229017165839) (lf 900822190524940316) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711688377) (lf 9127780360) (lf 16711688377) (lf 16711688377)) (node (lf 13282196226605860028456) (lf 127550597431308) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178821)) (node (node (lf 125905424130211) (lf 9371810772940340330536) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 10737836064) (lf 4228341791) (lf 4228341791)) (node (lf 132507192074417) (lf 792721499911225376) (lf 132507192074417) (lf 132507192074417)) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 8486367060699206123566) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 16577839214) (lf 14430150867) (lf 14430150867)) (node (lf 140754468946108) (lf 122058407919676) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10671546503) (lf 8265096191712208519192) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880044) (lf 1117024662405972080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15504023779) (lf 792721498568917004) (lf 15504023779) (lf 15504023779)) (lf 3293449)) (node (node (lf 122608365592731) (lf 9371909845535072895004) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004372998078618) (lf 16576446476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9150666052579048063144) (lf 1071934784022282254) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342667)) (node (node (lf 6912548903) (lf 8486529186987256873000) (lf 6912548903) (lf 6912548903)) (node (lf 35738222010401) (lf 846766897885577252) (lf 35738222010401) (lf 35738222010401)) (node (lf 2023651) (lf 891800694397911072) (lf 2023651) (lf 2023651)) (lf 13423050780))) (node (node (node (lf 900812294652502150) (lf 17047289982) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449485359) (lf 1135017069340753972) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553853078) (lf 140749501890668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099733975230) (lf 1044957166320730180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828750302635278472) (lf 9372062965723380514840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622757) (lf 8855464099248444571744) (lf 12416622757) (lf 12416622757)) (node (lf 1099005867797004452) (lf 96761587040268) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3277083)) (node (node (lf 10625756967207516225560) (lf 900814494077648926) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311917) (lf 140754065293324) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429734148749317144620) (lf 96767358402586) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195245)) (node (node (lf 57727112224777) (lf 9297969755648862617644) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115288670369) (lf 891811144321777712) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980582645) (lf 103365099356196) (lf 16980582645) (lf 16980582645)) (lf 123155906297886)))) (node (node (node (node (lf 89070240841860) (lf 102266124582956) (lf 89070240841860) (lf 89070240841860)) (node (lf 128104984289417) (lf 8265096202707324796972) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 127555362160708) (lf 127008023060679) (lf 127008023060679)) (node (lf 113643749955258445950943288) (lf 1153011673151143972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1728659) (lf 136354743648356) (lf 1728659) (lf 1728659)) (node (lf 8781505959783715618958) (lf 1080973874617516096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332690001951) (lf 8191093033839028895752) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089889) (lf 14899052638) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1279055281669775386) (lf 7084324429206577840156) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9076653869361316282518) (lf 9372063014101892137072) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66527500755045) (lf 13288128524) (lf 66527500755045) (lf 66527500755045)) (lf 3408183)) (node (node (lf 811043) (lf 8855211866882985787432) (lf 811043) (lf 811043)) (node (lf 103915996946589) (lf 1112511164086730778) (lf 103915996946589) (lf 103915996946589)) (node (lf 1974385) (lf 8781695098869074690074) (lf 1974385) (lf 1974385)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 131953073193006) (lf 1543626759) (lf 1543626759)) (node (lf 4094042157) (lf 8486529189186280128556) (lf 4094042157) (lf 4094042157)) (node (lf 6375989319) (lf 1153030368271532102) (lf 6375989319) (lf 6375989319)) (node (lf 139654890217658) (lf 130853695766576) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 954862087250788484) (lf 7822194189957278826520) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 97318524526761) (lf 1035945575461994582) (lf 97318524526761) (lf 97318524526761)) (node (lf 1843297) (lf 140746616209416) (lf 1843297) (lf 1843297)) (node (lf 9482770506746634698944) (lf 9445804950002544263272) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88521357615247) (lf 8486340029205837201436) (lf 88521357615247) (lf 88521357615247)) (node (lf 9150449853405299277976) (lf 98415418376200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136904835915977) (lf 140746079174668) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)) (node (node (lf 125906229469349) (lf 1080973873006903336) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 1112511164489383968) (lf 8523341855) (lf 8523341855)) (node (lf 17248952553) (lf 8781442900588476366880) (lf 17248952553) (lf 17248952553)) (lf 13423018008))) (node (node (node (lf 1188972293469052934) (lf 123158187999296) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477723173) (lf 9150611976940543574062) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 122057804054622) (lf 1744981) (lf 1744981)) (node (lf 70927023726687) (lf 140750105870396) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253401) (lf 8855401009271242670104) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 1144050658216755320) (lf 483379) (lf 483379)) (node (lf 59930162520133) (lf 87968178241548) (lf 59930162520133) (lf 59930162520133)) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 9371954881531346681884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738222026781) (lf 1466380) (lf 35738222026781) (lf 35738222026781)) (node (lf 9150666052578913616040) (lf 9530343438) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244383)) (node (node (lf 11342766215) (lf 9150620980841263448104) (lf 11342766215) (lf 11342766215)) (node (lf 70922862469153) (lf 135800692441124) (lf 70922862469153) (lf 70922862469153)) (node (lf 2056403) (lf 130852622024736) (lf 2056403) (lf 2056403)) (lf 125354795368476))) (node (node (node (lf 147337511141389) (lf 126458065109076) (lf 147337511141389) (lf 147337511141389)) (node (lf 61026184060943) (lf 8265006138411358617658) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967255) (lf 792708304429219848) (lf 8120967255) (lf 8120967255)) (node (lf 70927023841401) (lf 127550597431364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 50031738707987) (lf 7895918118056491204636) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 9150621011627589025888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61029942616135) (lf 1044931877552914444) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 123705863954589) (lf 8855211861385427648542) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810909) (lf 846775145766289422) (lf 68723570810909) (lf 68723570810909)) (node (lf 1957999) (lf 846761399589240858) (lf 1957999) (lf 1957999)) (lf 3211631)) (node (node (lf 89464347826474012186542088) (lf 7896044227642150830124) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7121298999747529801888) (lf 98418102730800) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16980549861) (lf 11006410788) (lf 16980549861) (lf 16980549861)) (lf 139648580960286))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (node (lf 97318121824393) (lf 8855301941074556616748) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602263833815416992) (lf 1044938479656304700) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16443416757) (lf 108862657576996) (lf 16443416757) (lf 16443416757))) (node (node (lf 1216014783430647814) (lf 123159664394326) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524477583) (lf 1080973874214862906) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 639585921125171208) (lf 8120868889) (lf 8120868889)) (node (lf 70927023808609) (lf 127556637229126) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 102815008792731) (lf 7084306414808068325404) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515671) (lf 9298276029010826690656) (lf 1515671) (lf 1515671)) (node (lf 131407277777095) (lf 12616957964) (lf 131407277777095) (lf 131407277777095)) (lf 3162411)) (node (node (lf 123705863938201) (lf 1026930676807270430) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187765) (lf 9530433550) (lf 106115557187765) (lf 106115557187765)) (node (lf 110621361578709332567834670) (lf 1044919782925172762) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 8265105209906579554348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126457260597382) (lf 135805658841156) (lf 126457260597382) (lf 126457260597382)) (node (lf 1153058410315284664) (lf 11811717168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990675) (lf 138554572243056) (lf 12147990675) (lf 12147990675)) (node (lf 35737416622121) (lf 9298167925027583557696) (lf 35737416622121) (lf 35737416622121)) (node (lf 105785658228184424664121374) (lf 846751503984590856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002305) (lf 140753058660456) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 103364831715482) (lf 8486276978811053899804) (lf 103364831715482) (lf 103364831715482)) (node (lf 8120639529) (lf 806234502379896840) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642341) (lf 15570108428) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 1351717) (lf 8412499016312405999656) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 1112479278651703328) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129856913457) (lf 738678304382681120) (lf 62129856913457) (lf 62129856913457)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 131953475846196) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 9371981911925203976236) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 15570231400) (lf 7449731087) (lf 7449731087)) (node (lf 68727329366077) (lf 8781695110963702595632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838725143) (lf 963880281621315608) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607919) (lf 1117015866312949856) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321377) (lf 1044913185854963724) (lf 15101321377) (lf 15101321377)) (lf 3252619)) (node (node (lf 105014166282383) (lf 1035937875927810076) (lf 105014166282383) (lf 105014166282383)) (node (lf 8254873627) (lf 135800423710732) (lf 8254873627) (lf 8254873627)) (node (lf 136904835899561) (lf 90169483231246) (lf 136904835899561) (lf 136904835899561)) (lf 3293511)) (node (node (lf 8412526040113757855906) (lf 8265096200508301541416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 98417028988960) (lf 12819325103) (lf 12819325103)) (node (lf 111830139851395718072385586) (lf 10737975328) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139648178307096))) (node (node (node (lf 110511187370117) (lf 14362935382) (lf 110511187370117) (lf 110511187370117)) (node (lf 12617908397) (lf 900822192135553076) (lf 12617908397) (lf 12617908397)) (node (lf 6376054855) (lf 127551335661672) (lf 6376054855) (lf 6376054855)) (node (lf 141304358887647) (lf 1071965570347876420) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805780631) (lf 9150593950447406153752) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 8855473099850629562452) (lf 1466531) (lf 1466531)) (node (lf 59930162274341) (lf 90164517175308) (lf 59930162274341) (lf 59930162274341)) (lf 3211535)) (node (node (lf 1318945) (lf 9298239962830412316700) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 127555362160652) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255299691) (lf 8560009910810986151962) (lf 8255299691) (lf 8255299691)) (lf 3457381)) (node (node (lf 15503581351) (lf 9372080988917983051816) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 98417297424420) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224480056518695862450) (lf 8781695102167609573408) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121808009) (lf 963880282963492908) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459212463387459588) (lf 1112519962461585468) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 974951) (lf 11006738468) (lf 974951) (lf 974951))) (node (node (lf 95668115988614) (lf 125359358771296) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 8486511182484352008250) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376087635) (lf 720650711733633032) (lf 6376087635) (lf 6376087635)) (node (lf 70927023611969) (lf 999907976175927366) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 102265051635858) (lf 8486258964412544385052) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466519) (lf 9150666049822886068324) (lf 1466519) (lf 1466519)) (node (lf 9076870068535266394310) (lf 108856349327372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326251)) (node (node (lf 1008894837821505688) (lf 9372080983420424912926) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100906021021) (lf 1112516660839645198) (lf 139100906021021) (lf 139100906021021)) (node (lf 140203907735727) (lf 127553684439066) (lf 140203907735727) (lf 140203907735727)) (lf 3424627))) (node (node (node (lf 11074084997) (lf 136350985551916) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577880981538) (lf 9298122878036193493036) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128106595147913) (lf 13288529990) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389615675) (lf 1153018270220582960) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295441541) (lf 139654889193596) (lf 14295441541) (lf 14295441541)) (node (lf 62125695672361) (lf 9150666030031676768320) (lf 62125695672361) (lf 62125695672361)) (node (lf 140202833862815) (lf 74774039003144) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224751841) (lf 1044957166589247582) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 18144022421519) (lf 900815593455075356) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622837) (lf 74774777200648) (lf 16711622837) (lf 16711622837)) (node (lf 13282196226605860044900) (lf 1044957166320730124) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309885)) (node (node (lf 88255274414894044026257412) (lf 8265006128515753967656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 135800424005664) (lf 1564735) (lf 1564735)) (node (lf 70926084153393) (lf 738678307067035680) (lf 70926084153393) (lf 70926084153393)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350181) (lf 9372062976718496792620) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079625) (lf 15972810803) (lf 16175079625) (lf 16175079625)) (node (lf 140754468946164) (lf 103361341325372) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429659287) (lf 1135017067461705752) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 1117018065336205412) (lf 132504104607913) (lf 132504104607913)) (node (lf 1859683) (lf 84669643309068) (lf 1859683) (lf 1859683)) (lf 3211529)) (node (node (lf 122606218076311) (lf 8486457122796149047324) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004373065261234) (lf 103366105989132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 132506789159081) (lf 103363622961166) (lf 132506789159081) (lf 132506789159081)) (lf 3244363)) (node (node (lf 8412526040113757855876) (lf 9150593959243499175976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 1153057305031344160) (lf 17114325167) (lf 17114325167)) (node (lf 2007251) (lf 1071944679626932256) (lf 2007251) (lf 2007251)) (lf 95667980976156))) (node (node (node (lf 900803497552822404) (lf 16107765872) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719399) (lf 8265006135112823734324) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951430) (lf 1153057309863182440) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203773386943) (lf 884804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416458905) (lf 8855473066865280729112) (lf 12416458905) (lf 12416458905)) (node (lf 11363716799950966136882) (lf 9371954913417183887446) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134155989721314) (lf 90167201529868) (lf 134155989721314) (lf 134155989721314)) (lf 3326223)) (node (node (lf 10625756950164884652056) (lf 7822176178857304195102) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 130853897093132) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930661) (lf 90170288537626) (lf 68727060930661) (lf 68727060930661)) (lf 3539303)) (node (node (lf 26940786663433) (lf 7084360466799689891884) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 1153019921904435236) (lf 106115557105825) (lf 106115557105825)) (node (lf 8389566565) (lf 96768029491236) (lf 8389566565) (lf 8389566565)) (lf 13423067166)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 1117002670294368300) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027664488512300269574) (lf 2023492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023655) (lf 1044925280752042020) (lf 2023655) (lf 2023655))) (node (node (lf 95668115988614) (lf 139653010145376) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176731410598) (lf 9298194943326812946490) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12765696389844703002650) (lf 738665110243147784) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70926889525345) (lf 1153030364848816198) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33537319477275) (lf 6420241642551826022428) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 9150666050922397696102) (lf 1368215) (lf 1368215)) (node (lf 9076870067985174806694) (lf 7248314380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 1335331) (lf 8264916056523206393896) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 135800021352474) (lf 106115557073053) (lf 106115557073053)) (node (lf 139654084812974) (lf 999883786920116250) (lf 139654084812974) (lf 139654084812974)) (lf 3375481))) (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966965370914) (lf 8855446056262632734764) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876623) (lf 108863664521286) (lf 876623) (lf 876623)) (node (lf 17114833147) (lf 122057602613296) (lf 17114833147) (lf 17114833147))) (node (node (lf 810733705035399300) (lf 8412471985918548705304) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124826914795126824) (lf 9372062987713613070400) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 139653010940062) (lf 127552476479496) (lf 139653010940062) (lf 139653010940062)) (node (lf 141303419248833) (lf 9445804944504986124382) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 52228882915343) (lf 7822257242551085383708) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 16577003528) (lf 12416524441) (lf 12416524441)) (node (lf 128108608659657) (lf 1071984262045827084) (lf 128108608659657) (lf 128108608659657)) (lf 3195205)) (node (node (lf 99517413499043) (lf 954873083440300072) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 12013797408) (lf 8523341883) (lf 8523341883)) (node (lf 17248952559) (lf 96767761055776) (lf 17248952559) (lf 17248952559)) (lf 94568200896536))) (node (node (node (lf 1188963496369373188) (lf 138550948364346) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477755949) (lf 1008916279371497518) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916691) (lf 17181892736) (lf 14295916691) (lf 14295916691)) (node (lf 139105000128700) (lf 127555966140476) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14429708439) (lf 9150539907251877609496) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 1135039060915486832) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15369789603) (lf 87965493886988) (lf 15369789603) (lf 15369789603)) (lf 3326217)) (node (node (lf 122606218043535) (lf 8486511165991677591580) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 108863664209932) (lf 1548349) (lf 1548349)) (node (lf 8855486620552901755048) (lf 108861181181966) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277145)) (node (node (lf 6912598055) (lf 8855464068462118993960) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 90164517298212) (lf 35738221944865) (lf 35738221944865)) (node (lf 2023635) (lf 122056528871456) (lf 2023635) (lf 2023635)) (lf 116558702215196))) (node (node (node (lf 900812294652502148) (lf 117661971955796) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26941189316623) (lf 9150593965840568942644) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510272597) (lf 140754065293420) (lf 6510272597) (lf 6510272597)) (node (lf 9445881518900173848766) (lf 122053039210564) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1269787) (lf 9372080980121890029592) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 9150612004428334268512) (lf 12685058213) (lf 12685058213)) (node (lf 134155788370084) (lf 891809487940616204) (lf 134155788370084) (lf 134155788370084)) (lf 3522845)) (node (node (lf 10625756967207516209176) (lf 7822194193255813709854) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 1112477078420455438) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429788193594314407980) (lf 8560081968405024210970) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3244397)) (node (node (lf 31339370061833) (lf 9371756731943835041836) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 12013928496) (lf 141300197695665) (lf 141300197695665)) (node (lf 16712114405) (lf 8560136017098110894116) (lf 16712114405) (lf 16712114405)) (lf 131951999451166)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 8486457131592242069548) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 135805256138820) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905641238713) (lf 9445804912619148918820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176664227982) (lf 1144024269400817728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825498701855) (lf 792708305771692040) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926621089857) (lf 130856782774366) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10805813403) (lf 900814493943431196) (lf 10805813403) (lf 10805813403)) (node (lf 3825639465) (lf 9372081028500401651824) (lf 3825639465) (lf 3825639465)) (node (lf 57731273498665) (lf 999907975236206604) (lf 57731273498665) (lf 57731273498665)) (lf 3424567)) (node (node (lf 11208532131) (lf 9150359772062875484200) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 1112516661644951578) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129856946281) (lf 9445777885523826507802) (lf 62129856946281) (lf 62129856946281)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (node (lf 3288702989) (lf 9150611975841031946284) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 14899634270) (lf 7449731143) (lf 7449731143)) (node (lf 2072701) (lf 140749300564016) (lf 2072701) (lf 2072701))) (node (node (lf 954862087519223940) (lf 8264916047727113371672) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106114751783085) (lf 1080981571735781462) (lf 106114751783085) (lf 106114751783085)) (node (lf 8657838175) (lf 999873891315466248) (lf 8657838175) (lf 8657838175)) (lf 9482770504547611443392)) (node (node (lf 105014166282395) (lf 8855274910680699322396) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 1153019920025387016) (lf 1531963) (lf 1531963)) (node (lf 128108608430249) (lf 1153052355081388044) (lf 128108608430249) (lf 128108608430249)) (lf 3162439)) (node (node (lf 125905424130181) (lf 1117002670025932840) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 1044923081459916832) (lf 12953575611) (lf 12953575611)) (node (lf 141303419314353) (lf 103364830920736) (lf 141303419314353) (lf 141303419314353)) (lf 117657945423896))) (node (node (node (lf 1188972293469052932) (lf 131954281152576) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926403915789) (lf 9371972905825460846638) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933445) (lf 135804585082974) (lf 5704933445) (lf 5704933445)) (node (lf 115457138711704186634747966) (lf 8781695117560772362300) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18143619768329) (lf 9150548914451132366872) (lf 18143619768329) (lf 18143619768329)) (node (lf 417827) (lf 1144052857240010876) (lf 417827) (lf 417827)) (node (lf 59930430971973) (lf 1071944679626637324) (lf 59930430971973) (lf 59930430971973)) (lf 3260685)) (node (node (lf 8191210140627843104918) (lf 9298185919634883772444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311931) (lf 974860) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939)) (lf 3277151)) (node (node (lf 15503532199) (lf 9298194933431208296488) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 12013830180) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056371) (lf 140748226822176) (lf 2056371) (lf 2056371)) (lf 126454307012636))) (node (node (node (lf 1206988891270258692) (lf 131955623329876) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3154436111) (lf 8855301948771138011194) (lf 3154436111) (lf 3154436111)) (node (lf 6510272537) (lf 846751500762972168) (lf 6510272537) (lf 6510272537)) (node (lf 70927023841393) (lf 1071984262045827140) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10404224882845128286226) (lf 8264852999531353325596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 9298194964217533874272) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 108203214782563847118798886) (lf 96764271394828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 106113677910169) (lf 9150359766565317345310) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570745373) (lf 98415820701710) (lf 68723570745373) (lf 68723570745373)) (node (lf 69826572574823) (lf 8781496940485470027802) (lf 69826572574823) (lf 69826572574823)) (lf 3244399)) (node (node (lf 89464347826477860678582280) (lf 9150422824656682041388) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9445602264933595545776) (lf 1071955129416925232) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16980549845) (lf 999889283538518052) (lf 16980549845) (lf 16980549845)) (lf 94569274638376))))) (node (node (node (node (node (lf 286727) (lf 13423149096) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 9298023798844391161900) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 1112516663926652988) (lf 565315) (lf 565315)) (node (lf 9298276040562678857908) (lf 8560181053094384680996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1216014783430770703) (lf 131955757547606) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 1135017069743407162) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967193) (lf 693629113969360904) (lf 8120967193) (lf 8120967193)) (node (lf 70927023808577) (lf 13288439878) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 837756402579759250) (lf 900812294920142876) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 9372063005305799114848) (lf 2023609) (lf 2023609)) (node (lf 131407277777063) (lf 1044938474622779404) (lf 131407277777063) (lf 131407277777063)) (lf 3195179)) (node (node (lf 123708011454621) (lf 9150539910550412492830) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 16577052686) (lf 106115557187741) (lf 106115557187741)) (node (lf 110620845065368920025317422) (lf 1071941381092048922) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123400) (lf 8412679162496524402732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126458200121478) (lf 140749501890628) (lf 126458200121478) (lf 126458200121478)) (node (lf 1121531563521933496) (lf 1044931877553078320) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537345157) (lf 139654083887216) (lf 10537345157) (lf 10537345157)) (node (lf 62125695688745) (lf 9371954901322555981888) (lf 62125695688745) (lf 62125695688745)) (node (lf 105785658223678075989245982) (lf 9127362568) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358969537) (lf 15972810860) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1302559) (lf 9150359765465805717532) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 806241099449761800) (lf 12953526453) (lf 12953526453)) (node (lf 62129454227497) (lf 884748) (lf 62129454227497) (lf 62129454227497)) (lf 3440955)) (node (node (lf 55528357437477) (lf 900822191330246696) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401632412) (lf 87965494042656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70926084186217) (lf 7305649331493499338784) (lf 70926084186217) (lf 70926084186217)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 105565599039546) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 9150666019036560490540) (lf 4094009357) (lf 4094009357)) (node (lf 1843401) (lf 16577790056) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227619388) (lf 1153018270220910640) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268893331) (lf 1008916277895102488) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 1135030264822464608) (lf 106114751766697) (lf 106114751766697)) (node (lf 141302345490593) (lf 84666958954508) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 122606352326799) (lf 1117002669220626460) (lf 122606352326799) (lf 122606352326799)) (node (lf 94905178124558541550665754) (lf 98417296834572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474212521) (lf 8560027918612425900046) (lf 128108474212521) (lf 128108474212521)) (lf 3342663)) (node (node (lf 8412490009117514285188) (lf 9150539916047970631720) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 135800424333344) (lf 12819325087) (lf 12819325087)) (node (lf 2023669) (lf 999887084515262496) (lf 2023669) (lf 2023669)) (lf 86871887822876))) (node (node (node (lf 110512261111941) (lf 15034024032) (lf 110512261111941) (lf 110512261111941)) (node (lf 12617883812) (lf 8264979113515059462196) (lf 12617883812) (lf 12617883812)) (node (lf 122609976631495) (lf 1071984266676387944) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358887615) (lf 1153030364848504900) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10268893321) (lf 9371954879332323426328) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 9298194957620464107604) (lf 1466515) (lf 1466515)) (node (lf 107598678076773038304280612) (lf 891802890870751244) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244303)) (node (node (lf 35736342749209) (lf 9372026939125384740892) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 135805256138764) (lf 68723570860077) (lf 68723570860077)) (node (lf 909419) (lf 720660610022637594) (lf 909419) (lf 909419)) (lf 3359079)) (node (node (lf 15503515783) (lf 8412499018511429255212) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 135800692768804) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389599349) (lf 9445777888822361391136) (lf 8389599349) (lf 8389599349)) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 1026930677746794540) (lf 128104984289445) (lf 128104984289445)) (node (lf 1459221259480481796) (lf 108863664209988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 974935) (lf 130852890460196) (lf 974935) (lf 974935))) (node (node (lf 10604372102) (lf 131956428636256) (lf 10604372102) (lf 10604372102)) (node (lf 131403384938639) (lf 9150593969139103825978) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255168603) (lf 87970057289736) (lf 8255168603) (lf 8255168603)) (node (lf 70926889590897) (lf 8781695123058330501190) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 102265185853586) (lf 8855193845887406506012) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564839) (lf 9298276031209849946212) (lf 1564839) (lf 1564839)) (node (lf 9076870068535266394278) (lf 557068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801)) (node (node (lf 1008911880453079196) (lf 6862963506918730334248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557138605) (lf 98415821029390) (lf 106115557138605) (lf 106115557138605)) (node (lf 140203773452463) (lf 10335649818) (lf 140203773452463) (lf 140203773452463)) (lf 3473779))) (node (node (node (lf 1351813) (lf 138550008840236) (lf 1351813) (lf 1351813)) (node (lf 1342130966160048162) (lf 9371909854331165917228) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15638012041) (lf 16577511494) (lf 15638012041) (lf 15638012041)) (node (lf 8523833435) (lf 108863462883376) (lf 8523833435) (lf 8523833435))) (node (node (lf 14295670937) (lf 7822176175558769311768) (lf 14295670937) (lf 14295670937)) (node (lf 62126769446957) (lf 9298239982621621616704) (lf 62126769446957) (lf 62126769446957)) (node (lf 140202699579551) (lf 1071931485487398920) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224751809) (lf 8781695136252470034526) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52229017165847) (lf 900818891990007836) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953526441) (lf 9127223304) (lf 12953526441) (lf 12953526441)) (node (lf 13282160193960349040680) (lf 122053039210508) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935)) (node (node (lf 95119098552483) (lf 8412580081105698816040) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592315) (lf 891811143248035872) (lf 4362592315) (lf 4362592315)) (node (lf 141303419363561) (lf 8781388857392947822624) (lf 141303419363561) (lf 141303419363561)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 125356808634426) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 9372080991117006307372) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107962568) (lf 15973376110) (lf 16107962568) (lf 16107962568)) (node (lf 1153060609606975676) (lf 108864268189756) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10671546515) (lf 1144024266716463128) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 1080990367828803686) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6913040483) (lf 1153006175592333324) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 105014032031887) (lf 9150539909450900865052) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 135802302988300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835670185) (lf 9530015758) (lf 136904835670185) (lf 136904835670185)) (lf 3260747)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 806241101328810020) (lf 17114325151) (lf 17114325151)) (node (lf 2007219) (lf 108862389141536) (lf 2007219) (lf 2007219)) (lf 102265050841116))) (node (node (node (lf 900812293645844612) (lf 16644636792) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228259887) (lf 8855301945472603127860) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 130853897093228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099734106334) (lf 15972810820) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416393353) (lf 9150666008041444212760) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447589) (lf 9372026971011221946454) (lf 103916265447589) (lf 103916265447589)) (node (lf 1099005867797004452) (lf 1071946878649925644) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162395)) (node (node (lf 87046201075363972919820312) (lf 6420241643651337650206) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 135805658841100) (lf 68723839311925) (lf 68723839311925)) (node (lf 68726792429613) (lf 8560027925209495666714) (lf 68726792429613) (lf 68726792429613)) (lf 3309929)) (node (node (lf 26940786647049) (lf 8264952087519248678956) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728433) (lf 1153011673151234084) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389566549) (lf 792723701618835492) (lf 8389566549) (lf 8389566549)) (lf 116558836432926)))) (node (node (node (node (lf 1335431) (lf 95669054717996) (lf 1335431) (lf 1335431)) (node (lf 101716705222793) (lf 1144024268058640428) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027736546106338197510) (lf 122057803939908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023639) (lf 8781695104366632828964) (lf 2023639) (lf 2023639))) (node (node (lf 1237139) (lf 126459138850916) (lf 1237139) (lf 1237139)) (node (lf 1071953480082833550) (lf 9298239979323086733370) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1826911) (lf 7305649318299359805448) (lf 1826911) (lf 1826911)) (node (lf 70926889525313) (lf 9445804931310846591046) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 33537051025421) (lf 6641602571436743295004) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 9372026979807314968678) (lf 2023591) (lf 2023591)) (node (lf 1908841) (lf 130849266237452) (lf 1908841) (lf 1908841)) (lf 3391797)) (node (node (lf 303139) (lf 8412490009113151242280) (lf 303139) (lf 303139)) (node (lf 139101174472877) (lf 12013748250) (lf 139101174472877) (lf 139101174472877)) (node (lf 1144046262788341934) (lf 8781650062872800903194) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408249))) (node (node (node (lf 2617319431) (lf 13423198254) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 135802974470214) (lf 876635) (lf 876635)) (node (lf 16980598971) (lf 127555160834096) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848893111255172) (lf 8486258962213521129496) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11216124835161333678124) (lf 1117009269243183188) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1144037465621446814) (lf 9127690248) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482770506747171700960) (lf 1071984262045859944) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 52231030431759) (lf 8264979100320919928860) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622825) (lf 1044933528968298504) (lf 16711622825) (lf 16711622825)) (node (lf 128108608659625) (lf 1153049056546455564) (lf 128108608659625) (lf 128108608659625)) (lf 3227973)) (node (node (lf 125905692565667) (lf 1026930677478359080) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228243487) (lf 10738393120) (lf 4228243487) (lf 4228243487)) (node (lf 141303419363505) (lf 8560081971703559094304) (lf 141303419363505) (lf 141303419363505)) (lf 98966247473176))) (node (node (node (lf 1188972292462395396) (lf 139650460008506) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 1117002670428586030) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1044957171353976926) (lf 14430134419) (lf 14430134419)) (node (lf 140754468896956) (lf 12617351228) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14429642887) (lf 9371900836136794882072) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564863656) (lf 1144046260170244208) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15504007331) (lf 10737680396) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 122608365592719) (lf 8855446047466539712540) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 135802974158860) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150634525732254580904) (lf 122055320911886) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490139)) (node (node (lf 11342766243) (lf 9150611973642008690728) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567473) (lf 98417297096740) (lf 70922862567473) (lf 70922862567473)) (node (lf 2023603) (lf 127554087092256) (lf 2023603) (lf 2023603)) (lf 117658213859356))) (node (node (node (lf 147336437276676) (lf 123159530176596) (lf 147336437276676) (lf 147336437276676)) (node (lf 61026184060967) (lf 9298167918430513791028) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120885333) (lf 1153052358504087662) (lf 8120885333) (lf 8120885333)) (node (lf 9408965512754617893054) (lf 1071978764487606340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 32437673631771) (lf 6346391615862070296604) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 9298185957018279116896) (lf 16443220149) (lf 16443220149)) (node (lf 134155989721252) (lf 11811553292) (lf 134155989721252) (lf 134155989721252)) (lf 3211553)) (node (node (lf 88521357631641) (lf 7895981169550786134046) (lf 88521357631641) (lf 88521357631641)) (node (lf 33538661785629) (lf 806234502782550030) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788191944845590572) (lf 103364428267546) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309933)) (node (node (lf 57727649128457) (lf 7084387488397454164012) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695649) (lf 16577331248) (lf 141300197695649) (lf 141300197695649)) (node (lf 16712114389) (lf 846766897147379748) (lf 16712114389) (lf 16712114389)) (lf 136350046027806)))) (node (node (node (node (lf 872488965) (lf 13423181868) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 9150539918246993887276) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 12013371460) (lf 127008023044231) (lf 127008023044231)) (node (lf 141303956185273) (lf 103365904662576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537345171) (lf 131956831289446) (lf 10537345171) (lf 10537345171)) (node (lf 1450033) (lf 8412724209487914467392) (lf 1450033) (lf 1450033)) (node (lf 69825364451359) (lf 96766150443016) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926620958785) (lf 140752387571806) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 103914654638235) (lf 7822194192156302082076) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 9372081032898448162936) (lf 8120639541) (lf 8120639541)) (node (lf 66528037642343) (lf 108858899480588) (lf 66528037642343) (lf 66528037642343)) (lf 3473719)) (node (node (lf 15235063971) (lf 9297933724652820332584) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 98416626335770) (lf 139100905906333) (lf 139100905906333)) (node (lf 70926084202605) (lf 1153006175593005082) (lf 70926084202605) (lf 70926084202605)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (node (lf 7315267629) (lf 9298185928430976794668) (lf 7315267629) (lf 7315267629)) (node (lf 5302181903) (lf 16577708126) (lf 5302181903) (lf 5302181903)) (node (lf 70926889607277) (lf 8560289146082511536176) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 954862087519273092) (lf 8855211858086892765208) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132503030849709) (lf 1117010368754810966) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338081) (lf 1044909887589253128) (lf 6510338081) (lf 6510338081)) (lf 9482761497348356702400)) (node (node (lf 122606352326811) (lf 9150422815860589019164) (lf 122606352326811) (lf 122606352326811)) (node (lf 4094124059) (lf 98415820259340) (lf 4094124059) (lf 4094124059)) (node (lf 132506789388489) (lf 84671925010446) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)) (node (node (lf 125906229502117) (lf 1135017068535447592) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1044933530578911264) (lf 12953575599) (lf 12953575599)) (node (lf 16175145137) (lf 8560136014899087638560) (lf 16175145137) (lf 16175145137)) (lf 123155503644696))) (node (node (node (lf 92919001325703) (lf 136352327729216) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723149) (lf 9150620984139798331438) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852433477) (lf 1153057309192093790) (lf 7852433477) (lf 7852433477)) (node (lf 115457138711704186634616894) (lf 13288128580) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1677910025) (lf 9371909843336049639448) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 8265105231896812109908) (lf 417811) (lf 417811)) (node (lf 59930430971941) (lf 1153009474127265804) (lf 59930430971941) (lf 59930430971941)) (lf 3293453)) (node (node (lf 8191210140627843104910) (lf 8855473069064303984668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504365) (lf 2023436) (lf 33539064504365) (lf 33539064504365)) (node (lf 8255283307) (lf 140747018862606) (lf 8255283307) (lf 8255283307)) (lf 3318163)) (node (node (lf 11745419427) (lf 9371981909726180720680) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 16577232932) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795)) (lf 131951865233436))) (node (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (node (lf 4228243471) (lf 9298023806540972556346) (lf 4228243471) (lf 4228243471)) (node (lf 8120885273) (lf 9126903816) (lf 8120885273) (lf 8120885273)) (node (lf 70927023841377) (lf 1153049056546455620) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10404368998033204142098) (lf 9371657643955939688476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 9150666047623862812768) (lf 1515699) (lf 1515699)) (node (lf 108203214755541699262988326) (lf 1071953475719790604) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326245)) (node (node (lf 123705863954585) (lf 9371720695450234617886) (lf 123705863954585) (lf 123705863954585)) (node (lf 95507501207548606221221916) (lf 891811142040076302) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69826572574767) (lf 891797393312874522) (lf 69826572574767) (lf 69826572574767)) (lf 3260783)) (node (node (lf 97318121824421) (lf 9297996777246626889772) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545760) (lf 135802303053884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980549813) (lf 1044925280483311652) (lf 16980549813) (lf 16980549813)) (lf 95668786282536))))))
set_option maxRecDepth 524288 in
private def p28463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc43904fb78d763edc35e46f18f3e1bc2802c0190175400e2ad855909a61452800c26503993fce0a88ff29fff34147fecdbd022635da7fdc1f700b53fe636686d98f3e1b62600cc0118060c6a7fbc2371df53fd67e7885a9dd3007c77441bd85c606f27f9c109002a023a7e4cd23022e362a4f2c01f03ee01e478282b88ddf007c37749e393c6273c34289e48e0b3f243824ff1807e00ac0354fe587823f940b0434f85c60f1c1a74fef8db21e7c3668fed81c201527f5cfeb023204546644feb99ae045c6b145998bb214442cc4fe990c6216c342885e9fcf0b8c1a74fe5860a0fea7f1c6431abd3f861ea82b69fbf0f5c1c04fdd85e6070a7eac00f1fa93f6e22985e49fb30844077806a9dd307dc774478b8f1617127e9cfd302053f5e00b81c69fab005c0e14fd3801208ca7e8c02709ba1b127e7c85d089a21627e6c0e100b51b3e25f80e102d901763c986cf00b70174000805a9f970c441fd4f1f81923c7a7e4c79d0e653f1e0ec8294869b0b8c1a64fc586720c6a7abc6171ead3f0e1ea81709f830fdc18d861f0d7d3efe0e482f306353ef613880809f27131c7c94fbb805a03c410880749f73172c2ec86549f6f17cc32a4fb58c6e0d327d9c33107f53ec677f87709f5f03ac036447181da0c6c2f184708e571e0439546e18e5e1b827d6c11700f51be63c086f89f571c4415b4fa98e0a1e743874fa78c2e11c27d2c03f011d3e8e00f80789f43185c30984b89f3f185c30984b09f3b0c2c2f0850e9f3716cc2c946ef80ee1b5c36c879d0f3e1bbc36680ff000a015a7ccc61d0bc93e5e00f80568de71e043794f958b6e16527c9c66509693e4614985989f1f07c47854f8d9f1201e2167c261059d0fde1f383f706353e2e17382e500353e2637d85749e13007c0fb8f0882d3036c0b4807103d60ae238ac75f0e293e1e10e80ef00e13e160a0814506353e0e0e98ebc8eef1d7c3bb4f81866a03ca7bfc0d108dd3cf630983c91e7919ce30986729efb026400d434b85c60d2a7bdc197014d3de60418f7780aa1b8e371879d0d953dd60198f7380f23dc636c879f0d9a01523a9c75308710d2e1e3834a9edf0f0c1fe46258c2218927b6c38f01693c4e3088f129ed7015c7b4c7930d9d18a630883330a9218a27b3c6110c511dce3cf87729dcb18447724f6586723b927b1c3c30d52100a1a3c2db01ee0d1a7b0c2db068d1eb6182830102b11eae3d687aa9ebf124409a80fe9ebb3d4403c47358f3e1cd27adc3cd05253d662038f53804e3d4c03b4f138a9e3c4a7abc45308e13d5620380791ea710347a8c6e10e5e1cea7a7c31502b13d363a087930dcd3d2e21f803d00f63b2c04147238f5a1c8a7a4c3cb05250bb60af82ec9e8f0f342c9471983f20bf438c87008f3313ac0e442ed85b20bb238bc79b0f31057e38b879682b7056c188815e9e8b05b437bc6d90f3e1bda7a1cd8d1a4a044c6eb4f4189a613b23b5c7870ed51e2630885f9065a188a364c6c90f12171279fc4d30a211c5e3d287169e7b18e433947678f5a1d9a79dc5dd06353ce6283831a9e6f0a1c18d42fb85c20bea79ac243048a33f2799cdef04963382798c7670f5a1c02460c24b0ac215d214cc6350ce10a5e14b830f053122ee460848111753cbe0ce81e88caf0b8c1a685d10635194e32b85c90ca53cb630885f511a93cae171834a9397184479549b38bfa195227bc611139513c630a81e109ae143a202c4f10b9613da200c405060210024d8c9b3135a1a144d84f2b866e17dc3134f29954e2c0c34e8b069e4f2ab458c86811635289e513847b14613c9630084ec9e471aac1e186729e4303cc0a4831a9e3f0cc40be80f28edf0fd41f2831a8d8f1b1c3b74f1d9df63c6e77e8f198eea1cde3c987369e2f0ccc3144f158c223c4e19b8628845308a4188867491bb17242ed84608cdf19942ca42298c2611bc2ed866e8447088c181822891ab0cdc31348d391a6235446e847511c93c4619c862893970ce431349c791b2272c4e68475138d236646c89c908ee271246cc47b0902270a469c8d111b211dc46948d188f6120446848d791e6237c23b88d69e1f0794269850e9e1b17d431044af81aa12bc1e7846f0bb619ca785c025049e3c2603c8f07856a3c1636c879f0e213c0e047809100de01b406a83cb066a2c52780c5a91df53bfe3ce87049dfb101c26e8023081d1b1603c86db0d8a1cdc2074efb89ba15ca77cc82d104e14944154ef7880e13942074ef5880e1394014840e9de700840f980568e171b1c38541ad8052101c20781ad1de31ce437ec75f0df91c1e3cf87069ddf00f4776c27b01093bae0428ec39d861c1a053c025014e01e2774c03900ad3b9e2b38273045d3b962f986249dc700a40f884e103553b8600b80131dbf086c0374edd866e087a76dc7a50f151cf63ce873c9db316842b94ed78ac215ca38cc7ad0e313b56106806e9da71c143ce86d69da300f40424ecf842a01ba766c435045d3b2e36b8ec98f3a1b8a763c0e906353b163ce86ee9d871e7c37246fb8eee1d7c36f40a783561b6c3c986fa813f027c053801a962b18540ee831a837b0f2431c834e836706cc0de801a95f3079428a49e193c22c5429389da93c3146428e89e095e714645694af195f22bc428f8af295f3149428d8af89d83033423742078432081c18d4ebf809a109a75ec4cf09f9) (ReplayFast.packedGroup 6 0x10f482b4f31829e40323b0c1d31e621d82891cebd021d448675e84b89fdf00cc7f7511f81de407a88ec0170391446e7fc9010a23305b437c86e8a22f1b2c7649112a22b013c18d5113888604cc0415111807a10fc094811301063b2c03b510f865603ca886c0e1209d442e8788076868b092c3c0434386860d1476d51098a0a1552883cee30dfa1ce484d5105849e01e286ec5f921b943be8778ed0a207119487b4abb89f62aea880c02b00d9181605a8605016d43fe0a38fa4a1fb403c87dcf851f4943e619482faa1ef10f427d8412a1eb009c12790f389c201e4878cf51081d43be37286d900f14356013827121aa3b42876c0b5016e181417d50eb81d64132874c41704d613e42c950e788ca1052872c24320cb159c0cb9064a1c71d243ac50e18bbe11ba84cc43d2131437e0f58056a183110c86050dd865a189286dc019038d430e8619012a18b105c7a68ed0817f1b8486240b9817e004405c50d99f463fe47cb50d7803e435637290d38db2434611e8078a19f090c03c50cd803e07cc84d90331f2d432e7fc80789fa33f44146900f028a05047c290c9840e0fcc16a47698ed21d5427350c7827641aa398c3c50e61431611e8fa2a1873fe47d150c1826a020a85fc243217b3e8c36b8ec91f6942ee0038416a17300fc0bb814502821e7c03547918dbe1b5c3858ec90f2142de3c790b58dca1b6403d50b38dae01f2858c0390b2613e420b50af8d7e1af4856c6350ced42ae269850e8ec7139c3b1874ca1533b347c34fb5888a3ed217ec76b05f93b4e769822ea14f3e140478093008e0a2418d50a5811e011c18d50a388a611ba839c44520e542860fb8057213f40cc2064ec781e23b1a84cc4e12131427639e8732a13713842075099881e13ec399873d082d425e25190958eba1d0a849c00701014246022806ca11f1cdc206508d8cca12c2845c31b2113033c069801aa10f116c206508581123b0c1175083832e08ba840c5df09e941fe2828420801709c400586e50109002e383856104e2002c3a4507d8d961cf420a507b84e23bac7815079880e139480c5075a0ea08ba83bd01f00d541d63868752a0e700cc776507187f20642837c75f0ed141b62938056a0d7047482550698bb63e9a833c21b05a94196140822ea0c7012c1358094a0c3067400d505f823a40d282ec3f90b6e0b527afc11d1ebd416e33286baa0b303a43cf5035805e40d282bc4fb082d415620b90538b0e41463c18744a09b00b4826504f80660152826c20d00d5412e04c8108a0530f8c8145049803e01da823c28d01214116013840ca087081c16a504188ca1e7281fc5050b25002e005822ea07b00cc041503b84ae3e8a81cc0e501da0c6a7e8c28d01253ed60198f9d850202127c3c03301093e0e02580949ebf026405b4f218a0e07a2781c56104e208c275ec63907920d32579c27b1da1234609a8f5f000a020a3d2c55d04f616223d1c50508491e7e102821706351e7601e84148f37012c047479380661b5c76480848f230214003822e8f1f09c4768478d84e2021238cc01f0e311e2e0648f208f0f00fc78145998ba21662238c0cd08e11e062038fd08d8b101c362476580563e1a3b0c60d1f0508a630982288e9f121c468465f8c1a3af227fc60d09fd13f630684fc881b101c206440b880e102a207c407081d186e304861a8c17182c32f465d8c161972209c409082510662048418882f102420b42eb8a362bca16cc2d905d5105620484148e630b8c7da47298e621ca237ac7310de91cbe3cd874e8e371e6c38d470d8e5e1c3237fc72f0dfd1bb639786ec8e931e7c3a444958ec212523b1c7870ec91d7e3d2878a8eaf1e943d147558f4a1d8a392c7a50e491cb63af872c8ea31e043aa400d8f2600323a0c7930e811c763ce871c8d831e7436045c58f2217123a7c78d0b891d363c785c4892b1d5c24a44398e9e10e23a5c74d08711d263a584388e3f1d4421c471d8e9210e217ec71f05f91c6e38e82fc8d871c6c17e400d8d860032360c6c100193b4621f8ed09ecb18447b246298d6618a27bfc4571efd0a6630982989e7f185479f4f238c263c8a257c613095d3c463088f109e1b18447864f178c223c5a46ac61111a93c3e30a8f0e86a70b8c1a9435185c60d4233bc6130ced19c630986708c4f184431346238c22188a310c6110c4119d630986748a2318542884af98c2a2be228ac6150a29143630a850c8a1f185428745138c2a144a0d1c2e503453b0630b8ec088db185c236446f8c2e11ba239c61708e53cb62eb8f9c8a8b1514796477f8b1212943bf875d8f021d7281bc6190a6540d618d80ed05e602d2819c7350d9940b60758ff1042e08147c2902d031540c6142831a8f071d7c3c1502f8cb61622816cf8507c60b0418d8047011940ae08880eb0325406e075901aa0530fcc80f5027805e071a362c02704ba1394362501f8082407a812c24b00f1408e1f1828b05a940860f584f90aa9407e021831aa037406c05b47199f2e01541918718a03b092c03e501b802a01aa798cf3103f1406620790179e3215ca80ac47900a91b5639786d480eb086c039c073001e01d2809c0391f2d404601c8fec9db70bf42e28edb0e350736109831a838b073400981c4a01f01241478090a01b052c18d500b8012040a804c0270d89401e09287ca843b087418d472185fa)) (q (ReplayFast.packedGroup 6 0x74c7cd50e9805e0bd40e4801905ca067481a4f9b899e13fa77bc3970ca51e761468f9a8ec710fc3ce471f8ac245da379c55d0aca1d8a21cc03d1d921cf4874808482071584124833f08721c7c379870b020600248e243a980523bdc39c870b0eee13940cb82450ac206b48e2857705d20cf431e83a8a2d7410401e916b0e8d425e01c8465212e105232fc11900f9157e26784dd0abe41bc32f479d8e7a3b2401e879d0106478e23191e2a2af455c32f50cd8066433220bc039082d48e60f78056a46f095c03c522187b6488291ac08f0322011c02483f6a467114c06a846ea463051c3cd522f87d2082c16b5115809a4452916c151021d48ae32d8582a45316fc2ad5227822e2342912c019002602ea802c02f200a072a50dca37090a286a886c0232219488e26084bd1bc148862608174a43f0d34086521d8226470290dc04b08450ffe19883fea43303347d3521786220c0407947d78fc21f5423b87d6a42b003c88e4f738066007c7b95213805e02ec908c0190391483e88e806aa2df00ac8b7806aa41b118c905c43f0f3943ee2e785c721f5482602e86daa07b04d481e494388ee250a903c1eb00b548162fe864ca3f712b46fbc3cf0ce92b462128fa6815b02b4051801a937b11bc3a749b995a226f428f89b8941f284c5078525142933c6678824da3f60932678cdf7049609246784df79bee33f28f5d1eb19e927de4f589f7048e090467649f7849227ae4f58a0713e60d5c4ff49eb93d627dc1b189ec93d70d741b789eaa4070fc40c740c78196031c00d5201804601528ffc02700f13dde0198f77010947f6406852b113147ee12b8df691a33b14764844311a1468e26e840e9fcf0d3c7f38190a217009c885425b84b633c26fbcdf71c4209646f74df784a6093c6fb424da3f234241268cec957f033c00d4ab999d6139469948cb806602023d7c62b2346191c3ab87ae918b231455c88c708f6232a55cc47f08fa2b12462cab9118a121c55f4a87807a10fc044436186f60d8454351f984ae094412a8ce2a2bb17ac8ae495f8a46257a8fbc7230f412b46295852115a13d560138f54a3eb18543098590a3e700cc02b425b84b63382850c04d08492bae01780b495c7025c05a4ae18046428256fc4dd09be2f5a469cec91da11d3e469874f15be11f423c8ae295bf2b842418aea8e9f12143a7847f15bd47c629a8f3ea3df2e3c7688c34a2ff00bc05c80b705c245fa8f6d01f00e126de4db91ed159614a456951ed8a4e14ac56649b7937626f429289b6a3d7119467c51e98dae01e27cac6651f29479e0a88fa4a3cb095c2d08574a3c7049c25951e1807a105a8efc3cb0529424e11f8271056e1c4438787071d92424c8b151dd856e1c4438786d91d9201e40008080a3b7044c12b807aa3b3034c064806ca3af010c14944a58cb612928eac33504493e267c4807ca3a704fc25951d184d602423adc43b08ca1d6a8e7c14b228d473609d808ea39704ec7d251c981de471e17880b4a38b158411951c3807210528e0c02700ed46fe0f2850e9e4712a479185db1d8146f600d8f8b03be0c6a8ddc33901e546e629f84eca36f0ee432e51b5801e005c0e551b3852246c60a28092a35f09cc11851ad885a01143d151ab8d7a1aec2f988d4a317009426f918aa013101c80451a98c623d827f3c3bd1fcd469e2f78646a34b012c04851a38c5619721a7c105069d46868d089bd1372146c4db51a1a34214a42918ac8a3432b4428e8acca33f18d433947618db61b6439b8ef70ec2103a8cec02504ba01e2297c52f0d8e1d128cdc3cf0ced455e0cc81d5045d139e0cd819909cd1d8601c86cd0e7e015402b841706461d823aad1572095139e0fc875509cd46660a381909fa316cc7e847558eaa1c0a8cbc0470edd465608e813f2095464e3088552801b003436d5191828e023a8c7c3f905ad1bfe37f87789ef7090c7bd40a783e6090c05341ab832e06aa8c6c01f231715cc8c4c6fb00f1461e764870ea30b142418d5019880e13742d49018a3073b248b65181847e00cc78182710e161bac04051698c0645a28bfc097063545f68a382bb01923fc28bdc00700ad45e684380bc88cf09ac23351778b523c72883c029220d3bc677881aaa28708fc8a151758daa015a8b9d03122e30554047516f802a02ea8b6c03d087e020a3a5c7410e9545ae3769112a2d306fc17d51678ac21d228b2c27b010d458e2b0823f045d4586138915f8ac208ba3c3c045084a1e1c2114eed888a3bb28aec31f0c35456e1408ed08c730c5414a43c98c720f24338515987a20b528abc3c7021945562c387830dd5454e23a841489af078426b81a2a2a3139476c514f88b6423a8a3c03f20621e7c8a3514d8dc201f28a5c14b029e1e7c8a4c31b228f03bc7f8514581aa11ca76cc55d1db10876104821ca287158478051418922110438e5135807e44d4826475b8226124409584a30eb21d6c378874101fe001420a5031811e40c4048513fa1e201f289ec28f05220c6a89dc0071dcd413601f904ca27311e40b6513782aa055c18d5135811e024407780e720630f2c8185133805a00fc76a513188ae3e9a897d12f202141f680880390876119483e512f8d9a1b648244467824e025222cc09b08ce1162896c1b9003544ae180815ca25304ac893c49101fd44962b3822ea0af011c024831aa01b) (ReplayFast.packedGroup 6 0x49c83153618032070a9afcfd906354d7608a8fc2a6b70a447c1535589ca09443bb856126aa4d5a9accf7f00354d5e11f8ed6a6ab1c2c37e81ab054e420a9a9c2f507454d4610485070ab1073610181cca69f141c797534784e608fc9a344a382561244251534d8ee61c429a5c7250d854d2604c812115d54d1e98d8fb122a14d1627282510ae5477e3cd91df23494d0e13985869e030f041fd4ee3848a065c2b08f010dfe3b8a9a0c11902e14cfe01f802d1f154cf601f804b08614cee144809307820b4a896c1c12259436e00890daa6730b8417281caa1bf00c486f8fd69ffb2be4214850e9fd73fac7fe5337912e226428f889aa66b4afc0925171808e45c2999c6130c2e051c25c533185ea048c997c3ed0755429e01790a7038a46d40e581ff04164c7c17290a4a14f0b8417990a7062a4cb60249030a6570a24049532980961e6c0a09030a64f185430b804b084d4c9672c81171b214c8e08881191ffa3fcc729532188a611827a8c07d1ea2103298fc289028a023298ec3f304320b5a97dc0eb1fe11e1e0cb8ef080cf019c8d28289050a1e6c01f802b25f23fc47c580ef228e4bf430a842680cf4694144879b256600fc10d82170f0e019c21284231e5a035458a4787842e086c8d28289050a1e6c959803f1f161e1c97e84270c2a13c497d531b832e449298cc43d23854c5e248871ca40f0bd480281c501b6481a98ac1c5236a0b0c048531380724032177c20b05dd4c4601f9172a61f12440958100a61b0b9c171810ca61705440475309842201aa983c353078a0242982c099024200bc17a80bca607051c04942ef85de0712980c60305f542967c290a4a5ff012404852fd8c2e035418d51938c2a464a817c2d105a60cbc1124b17888240ba2d1c4fb0b46196c58b52fb807e1e7c0338abea5f3039c7f842df81a20b7a778c0291de141ee11f907aa12f10ec84b516b887e45aa915c4412455462e12e918aa13300a484c52f780463fb23d2c5a10f4911c630b84709dbf10bc76f415f863e057a93bc4c724ed4a8634792a0a08310fc820465f803e197a38fc23f0e3d3eb612f8faca39300ac8e4509b8052426a97ac02121353c0e11f8f02a5e710bc770473187821cc291fc02b247d478621f91e08c170ed43054f9b8a3a3e6a8ddc0cd237546a61da91a8a02f405c207529d87264a72356c6ad1ec93dfe30b8f7e8b131dec2c452f185ea0712977c8ab10c61a4c45652ed808a10ac76a52eba1ba154a974c0c902c149662d0858688d3085403942df819a11a492c42dd805603ac7af400d85be0b74013800d23813d1e7a38590a52b00b494a5291885e01d42df821b2522113a922c02f2489480601c9200a2a309448a85059a5d201b482c806ea5d3010c0208ec70f3e01ca973c4bf08ca10ec25152e5808a10ac7d7c02b1f5d3d36093826b01113bbe01e843f1e9a3bba76ac02d1da94b8e7d291df24914b8610d842f008a00ac03752df8672189296ec02721a14b6e015901aa1a7009c86952d9a02a105296bc0a10035444e0199112a5ab43742ad52d3800e3fb2053c19709c2029a968c48d259f1b243d08646a59b095c3c05267a4ce1b6a88bc033222e3fb28bac1f722ea3bf2965c5f70c414b26133881ea58f003c0484ee9803e3ba47fc9236a58b12b433952c38072439a960c0390dae1cf48734ef19de2103a95fc099021d4af62218082a57709c4766878ca2eb45d439d52b988861e3295bc5bf089d4ad62ae859d0ae54ace01f9046a5630a5c41b51d9807e3e948ec92488e6305f41ff42d987161cc20afc2d902be4572957c099020d4ab609c906aa557013c83050e78876439a954c62d0c8d3ffe7f58ffea54f0c9430d52a585ea072a951c3c505254a862f3852b0c354a7e2a58f1485b317ac16c529d864e17fe2ff82faa5371abc1998ee4a5331c8c7b05297848a336a94ac20d038d4a4e2f98620a523062416b528f8c5a3d82946c3cd0ce94a2e1d283c506a54a261e28594a50f17d427b500b8a761642116ceff1d8a08c4116843720154a163ab8796a4ab111492a5283879a467a305c6310c154a0626c910a8f4710a43d1527d8bf24a0207fd27d01fd42a636b8ec90dbe1c2c8545281865a189a93fc32d0bf20bea21cc43f08711cae39586dca4fb10cc041527b84d60b5285bc23d216d49e63518ee49edf0ccc3538f6ea3b30f2c036806f23b203bc0ec831a9e0b0ae4782807aa4ef19a40a484b49e9b3d3480652759e223c540395273872a1002190c2b506420ada938c1971dcd44160129104a4df080c2848f2ea4db012c212526b824e232a934c04b003540f6221903ca30f1e348c382b49f7b00cc7de51af8ace46ba933cf691f9949960938092a4c7114c05d470d8ace065c12185870e1a08ba92ad25501094986022806ea4bf00f4806525d851a4692096c03b025a020a92dc0eb00e5393668a82471c9949663028461016d495e3a386ed22b53f5e0078fd6a4ab1bac3c18588a4a7005c2788424a4a310f420b5053887a414c20b4aab95561a3457d470d8e1a1e12927c42b008a1092926c86f24971134448450d89a61432924c03f01213e763658ec91f39491e783807a813b027409c8108a48b0bd40e1524380961e8a920c1211fe548fe04b80e7017548f610682d6a457159c915477f811e0244093826b0efd48ee0bd879a9f37))) (q (q (ReplayFast.packedGroup 6 0x1f436b86db1d921cdc77a916d1c0d02261fc85c1041a0b5491e826127f610ac2648027011240aca01c4dd280540ae13584c9004e3a147518e550aba08b46c6902b0dbe1b5c3858ec904622a1c19e8127257d02261fc85c1041a0b54135802d27f610ac264802705160a1c8fa808909ba103c39d86e100fa04440c980611f163b1a044c3f918863a14763843f007a064c8388111024e01f47658088a807103c39d86e1205740ac03e514d8e7604448a65401824e0222978c26125e10a0e2e08282a313009c8c453ff8dc2092c7d140c3888a00cc36b86db1d923da40418085018601528c4d1891df50a0e24a93f7068a092c1414f37a0463cda141c3f9099232d40138fa300661b5c36d8ec91ed2015402b80db03d60a0a9fbc24b27ed4ff60a18191019a12ca9fdc5c127e14fde3c093f6a7f315742ce8f1ca7ef12546ac50b384c24cc224ac4950b7a10bc9f84495a16612543628c98a7eb11149f9c2810f231e4403c53f18992113a98cc0790dbe1b5c3858ec926314f3e373874120814c669e78084a4f7155427c91e0a167092c859820f092a16f41fc84c9089e0b5c16a8429085e0984013826b0992328c93d822d232a322293dccb11966410439f87470db21bb403e8a870222049c0c7526b885a4982859c4950b7a1324227842f190540962b093aaa027098416b4139a0d6026409c90348683232c2fd855a83f308bc118800703320d0402a8057064607e43808b8508ba1b22805c6670b2d232e2ad83b78ab2134c27a428383220b54093826b1195030e06183b705061c627c3c43b0ec108b619f8117045a42ca2b1c0330d9a1b947cb8f8709d707ac93d4495804e409424a83f90b7a132422784eb0cca15ec36284290a2e0a7c01386d70db63b247b485631aaa3814019820f00aa0b5406d826b24d606422b1c0270ec210fc21d8d56892b16f4264844f0d8a10a41fc8495046e0b4c16b81eb041e153c35e86bf079a18d433b8e0520261b2c3b18d44892b16f426483f9004e01e424a86d70db600cc7648f691f2e01540f580db05aa06441358127010113ae80586bc892b16f4264844f085235542de84c90a2e0fe4013840709d6103477a840f08ba117c26d8b83170e35145c08d5d170a158c107802f05aa0b5c13582611a9a125436b807d0222045c0c781931a7e0f2c06480ed013240e42f2c1e32379125677f873d274a08c4961849489d716f4264844f0852355426483f9004e1cec370807d0222064c06d86d50e661cf439c870b0b7a4b0c01c805903d60b5413584eb26ca3512275c4c907f204440c785bd05aa0f2c16b819304c20a746ab8317061606740f1813f264a00bc98c8463003612c4050809b0cc60724274c4eb09d217929f7c02b23b14fb6993804b00563e2c8ec53eb8ab646ec464534985ea4d229cbc03f1d9d4dd6217842b1d1d4b6601c92d8985f4c9c6175263804e103c82284d9272d48fe03e84d921e12b1686e8ac4a1d33dfc931846e8b0b048c874446d9f361612229d1410dad036606c846d0b9a114c9ba923f02460bea904c1ef2412441280ad3190072405289cc475227143f601f930921f94fa608b81131b814f9e2ae859d1df5468e01391a2a73b025c9ce53e588764c5a9f1c19f003515962b2848f0e393c1e0f285128de73c1c91b45638ac61bca9f0c4d9240d129e32c84a6a7bf0c9c18d4ef189c23bc29eec73721354f6e131881ea7b313648044ecf805a3b3a9ebc04b084a4f568d281e523bd4f4e8a08732a7a323744d953cf800e457a9e6c55d22814f2e04d84609f3317942758f98a7930cfc8d753c7867a18f41d253c58ac2405a9e1c08f002a02d4193818aa7830bcc05c53bf8bb63e9c25c53bd84d64da29ddce371c5e13ec71d53b98c2e184c25b53b7a01e46cc170832721491e1e27082390f0d4ed610e8ec700e54ece24887490ef53e6618d81cd1f32154a9d8c49122cd4c2601680f126114ebe0ec8220a75b0efc1fe53ab881e3c642bb53a9812e006a894c6f122514e9e00c8aeaa74b157421e871ca2f7157421e874884a3008c77a84e504a207bc39d8ef10daa45ea9d1c05500ae18ce06d81eb242517161359162892b18cc19f84950b894e8691281c2a73f142c213530f822a0cfc987539d813205729cdc73b0daa3f329ccc1eb03914e5e22d9212a72b15742ba47698392006405e44fd817a00640e544cf899e1da427e5393a6e646929c8c2f324254e3e32a86b8a71b065c9c44fb18b523ec29b6c0ef26d94e2e1cd81c8a6f316a49bc46398eee450a188c3110c714e262728ef0a70f177c276538589ca13746d55383832a457a9c0c70722bd4dfe01484e504a2405a9bec2e105ca07229bdc2e705c202ea9bcc26b1f614dde17082e50b9e178427681c8a6eb00ac0738097016d4d0e27d9342a0df1174837426f8422080418d426d84da09bc361537384d64d9211ac33d04694d7e090810c9fb305547ec935e894711942515371800e439a9b7c0c906354db61798aea9fc309547f043c7878e0e929b5c73d20190366073809701b14da677a873926cf1c2c9b2c561048a420a7d8c4dd0ac208fc7d88003202d4d8e2ae9016a6bf4be40ae51858eee4d5a7d8d1431f62458a3b2c42d0eca461421243c5878a0a520aac02d007e05549af4fd9805a00fc7ec8f30a687159c9a14fdd805a08447ee5063856e) (ReplayFast.packedGroup 6 0x167c72c8643280a431c6c840d397be022410785bf050619e43298d6d0496009c0698cb91cb2190ca0285611f1215d456a8d9102221dc42148ff30e7a3a249618e9c81a72f7c10780890b7e0a0c6b6824b0cf2009c96a84d923263bec847865b045243b404882d50126003c02480d307c60fcc9be831aa1db196c2ae86790ca609ac1448b170cea1df458e87410c86328c9618e4ea11f02245ef820f004e092c96a84d90b7e464c77d82831ca6190ca0290c71b153bee8c88147098a4c0c8b8800f002e01247eb828926fa072418d82bd06560642167c3ed059d2f7e33c80890b7e2f7c70cc28d260646cc8fa8efb0b292f7e0448d6d0496009c5ef84e51dea4b5439c873319721c2c39e8e191d3a4b0c9c98e8897bf02246b6824b004e383c64c855d25aa167c26c8bde9adb16fc2178fa500ea05fc2274bdf8b7e383c33c840717be3824220865b04523814961873f0e9212448638d6c845310a490d822915ad2f7e2df8bdd17be46440a384c524624c0c8b880491c0a09ac144831b040e414c1f984f903220ce42a9501b87da0fcc0be90ec9df73f442ee86729c334dcc9814af789ca137470c4aa995ee2c3c34f8aa89daf139426e8e169747141483f90a10b223d1c23785db0ce52e865d08ba306352ce625485908aaf13d42ab48c1802e004c03647758b4e3bea1c0c1eb0505030e59c8b370635022695680c30112092c76b87811d4a423c8a7900909b2009c3ba908f2036044408e807d0dbe1b6c3bb8737081a116c9648cb501d60834875916f05c20bcc460859b2046407c603838117394b26013811100fa1b6c39b840d08b63da436f8777211e194c01993a30f122304454869b0d3a224c0c38860a037009c3ba908f005e4b2465a80eb041a43ac80d80150086010422d8aeb0c0a103417087390eee23042cd9023206a4cbe2ea8460a593009c7ba8f5501b6116c05c87890ca612144544775a11e3a943ba914f8c8639523bac0270eea044403e86df0eee4bac75147759d4600bc01392eb25921dd4106914f20354b2697587790dc23e8c65a4ed78496022401392c909ba103c39c87771abe169c76b52c981863562847c02707da098409182f5265e0e8431e833d005e15849d584d9039600640ca80bd0466116c84787088ae315742ce85709ef300cc7bc52ad8186404a833c6130b2d404e1258fbba012324e27284dd1c152f4e178831a97a30bd49d347998032004c05e40c38496030a395c2e105c60e82061c72b01121e6406186c51c21030e2df829f20264fdc06183ed0d8a383c2228c991f461b642b140c38a2e009c3298fbb25aa50242728c9317a62f4406150138d8a404c2df829f20ce048c956857b0a2e009c207840d09b2116c64c8fa31eea1d8406d8e05017210a428290dd0aa14ab639d86e11f463262833c57b0a2e0a7c64c8fa30ec2381421492c8a02716fc10d842f089e01cc07480f10312419c8fa8f371ebb173c31288ca8f331cac0448027041e16fc95694070f3232ec7d18f750dae036c39e90131eba13e421491e11d15501e10785bf0a2e0a7c013857b280e32ec7d18f750ec2036c80985051d1544262149108a55b083c2df82830e56022414f92ad0f32194c7dd9409217a328aa04c59f28193eee72c85170c8632e47d188710ec210a474447998b7e083c21792f3005a4bb4767844f1f7601cc021818905aa0a74189900321ba1e6431252ad841e16fc1418517053e15eca0392ad281e5024651540f8b7e083c1418653255a503632188a4a8133e8c3b0886d0852393a956d407041e16fc141857b0a2e0a7c01392ad19463e8c7ba876101b6404c2828e4ea55b16fc10782830ca6408c0138643255a00cc7d18f7520123d5443886df0db6036c26c845b0e5a3da480991932746141c29d82e905e645fc45481110d3a0e0a956c643005e501c2df820f2046009c5988b352812503416a83f3255a501464452ad9ebe4ab48ca88dd063619cc2838596a81b2cd4598826b050e08b4644811d0271502e04c9034a81303b407285bf20462cc459a8f370636141c2c95407841e496e217925aa74f4e9c9224761804e1d82a02c11707011cae125872aa7fb13149fe5403898a113a395c5bf0e56022401394031a9a0fb46a284eb89ca3bd439c86fd0e164d9427581aaa807009c7f18d4509ca4092395c24b0e56320c9fbc42f22b303ac03a438180fa1b7c396822d067e09ac8ac8380a72b3bd46a252eb8b3e4e52395c5bf041e0a0c6a680270e561ccc39d873d0dc201f40888117005e2e1c5c18d3f255a465404c8d57258635549559035027a41aa395c0890b7e083c1418d5f005e009c207840d09b2116c32985bf0c8615843958d5d0b3e23047038ad50ee234fc214873d232a35549618d568e5716fc5c1919320464fdc16a83d107e64bac69f8117067e01f43958380a5d7464c956811d01320c6c05e850725d54fde5c1826b050e08b481c8f5f1a7d4d8e27292d58b3e4d8a3b0c43f0ec13d760138f5d081e498c26c92d48187030c7d15013a0123d5426c845b202540ae86e9212a0274bac9094e078c86045c7c44495881a116c7af428387da404a044c283092a4fdc12583f90992009ca01808927f610ac26485c107f2009c815806905aa09ac03c86d70db63b2439b8ef51da2381a91ec6110c261af2815c3f9004e064c8388111024e)) (q (ReplayFast.packedGroup 6 0x31e601392f105ea491426c8019081e2bac39d80db18ef1b548274c6d84c2481a634d2d3045d2fa601782f525e2491400c819f1e4a02f25d0c0271f0d224639e86d68f3b4f6497845bd81121b14645450380924d3a167c11702f30cfc8e2800901f9034e32c8fe90d0e1a344484089811205e4924879d011205e401f931f256643fc069802704d60a14281820d209a4c247d290fb02fa05fc313824b0b7a0a0c85792ad059d16f604480d302f200fc98f82850a0641343ce824b256617047038c7718f23b1a281c089050a09ac3ce8179007e4c7c959824b0b7a140a3cec0891ada05e229ec5c70ba2184c9c744eb8276043a114c11f031505e60448179051a403c8d991a5260608a42dc85930b2a14442ec8c6d0ce508a60448179051a08a49fd905d0a7a1e720bcc0d30112009c0bc84eb234a4c0c0488093009205145d08be9081e137476b8c6718d23aec80d90a50b8245ba5f4c7330e7a2fa4636c43127f52fa66608e9725863ad25d0c093028a02440238049260616fc8cc8c7718f2432485244eb811205e4125826b050a0a24275850317420fe426485c1247a2fa410582bb214a173c2f084ed214d2fa62e093fb07f20a24142826b050610c4264802724621e6c857813b059e0ce493e932500fa1b6c39b92629743092c0bc826b01120a1414484eb0a06034c0138c7718f23aec66090a509ba3bf42b0820b0e721cec78e93ab0e161b842cd823100fa0a0c1b48e5a8a07022406980271dae103c39c873b0e161b8403e81110a060fe426485c1247a063c0c98147215e0ce427b85cf2149140e9b28e1c89d70224144828502f2034c2df84eb041e0a0c7e08eaa89d702242df81790496034c013850317420fe426484eb04ce35bc6cd44eb811216fc01380d3049605e45d084c907f2140c144828509d62fa46b78e1297430a241428c7718f2387485283f309d50b3e09d8141174208b46068c0b1f0905e612580d30112009c77d8e17260605e404880930092051480d914f059e082c636810309921704130923d214a17748cd8fb6859f022406980930122012480d813b2606469420382cf05aa17047488eb11b3a396c21e90eca29f0224069802704963bec0bc8e1701260244024901b028a4c0c2ae914f05aa089419b92c9099242ba964c027255b3bec752501b87f20fcc636cc6b18da3e1249ec73d24a105e60448e172606092c06980270b7e024c09d8145233219d480d820f059e0b547958e5b02f2364c1168117067e24f42bf8940a33316fc1fc93f109920b542a790aea037385c0448091001e00542df80930496034c80d82d503d64e34708501b82f2406a8bdc5c70ba6184427a85509c2f009c1258efb01a6022413582891c2e16f47038ea527e210c426483f90112009c918879b027623541418e55045a363246ad0af235623542e486769c0f09ac04485bd004e3bec2ae80d30b360afc2e0901718da381a2dec0271df616f4705514f8b36170457b90169df7157426e859d202d385e0448289050a385c10785bf05063bec7e0c3f927e21324214923d1ade42bc30f90a50bba19dc7db4efb9c2e083c04485bf050609ac12580d3004e396c11690c71b25385e044826b0496034c2de85030b7e0a241428e1107f213246b78d9b04ce2f74709d23d214a0c1430f8fc10d7a192433b4d9b8b7e0fe4264923d27e20a2414282d7263a153c85286bd0bba19da6b7c289050a051c8cc84710965140e21493fb0a0516f677a85758e0a4c6a229c20f0b7a0b5a081c3f90b820b4a069c089020600fc87580890206492413591cb256643fc06980270496114c76b840f0e721c2c2ba93651c2d28162cf8e1282070224069867902060a3480791b30b72469498185930b2a14442ec86728207009c6b7824b140a040c26e85758b4e4f12081c08901a619e42038c6718d215d47578efb0122469404980491d1e04ec7c2843b1b36082c24882cf0206397277dc0d318d2319c044802704d60a1414490a5060a3bec1308e5d045a366c08e940a9df702240698c6918ce0a1414490a504160fcc2b0802705ae166c80b8e0789b2429a2bad2310ae928161258d6f0112034c013855d0b3e4b5426e8a05012604ec7038679011235bc1258a052606024c0a286750122012400791a5004e4b5426e84d901a63f5c99c820b214a316432d8431142d281601392d509ba13642cf808901a619e42038289229e3bec33a8a05057e098495686530c862c7432d8e98940b167c502917b011d281633c8fd7236a0b0c1608789140a29243438a46a2f709ac09d90a70b3e15746198c59173a2c5c248917b0ef53bee14482852322051c262800f27723bec10582bb267242928a7c02725aa137426c859f0aba0224069879b0276453c703c261255a381c6c652ad804e4b5426e8e54a29f4c9c8534e1388824ecc58b4d6f81a635bc2cf85a71d4535be12580d3004e453c0138c9325a9114e01384070aba4b5427284dd1c2635bc2298078a2df082c16a514f9dae4f12876c4910207045c081508f8c864baa70cc49120e90bbe13082ee97bf45342074575828e13149819171051212d425990690ce1140e21485bf089e1314993879b0096486c212923b028a05040bf846f2146140c2e685e309ea081c91490dd0171034e33c808901a608a62d98e1881a72f7c107824b0112009c2df828301a6) (ReplayFast.packedGroup 6 0x7ac23c8e0d241606a4743842927f648a486e884297c73fbc03b44a5848e12943b64bdfa3ea36aa252c4a5046e00345ef82431c2a08345f492f102224a025efc21b0b7e10bc97982d7119a49141ee83e907de3d743ce44a58e42129411b800d177e0d0497884d92216044463c8cb69793044c6c74bbf801a356a3b6c00d1cad1c860068ea0894b083c1a043d384862f9a1a0c00d03ab090c7064179848636b2098c73b0daa3fb2096c02718f207ac8f94081888a124409a84a4801b009c04081790496003495992491f4a0a24096813109ba3bec207873b0dc201f408981191afa302c60691ce826304b4006808124920a24142826b1f4a092c1a081790112009c0158131023201f436f86db0e161cdc2078ef509b20754106937d188e3f620eac02b007e2f8c5f0915f228e06549d44131980e301489a93691be904b6006808124920a247d292b304960d040448027177e41340648bdf1df62f2c5e49146801b092c3c080811ba24bb45ef824b068205e401384071caa046403e86df0dae1b6c36e870b1d921cf439b86f9081e10346ef8e85087e00f48b68ed123c2482c096800d02620754306856122b6454c23c915702ea1db41e987209bbf0d046ac4dd197be0d040bc8dd102320d04013824b00fa1b6c39b8c93081d37463628df497bf02241a08dd68f3b00ac037911f00e51ab60e182d105ae0efc3b783fe8683092c0408341005a086c01386ad0b6610bc76f8073119a0054021804101de36ac17085e30b9e4df423084d917be02f2356c24b01020d04016821b24d616fc217844f1dbe2334039804320061ab43ce4dafa1ba18942fa81c89b570c6c0fe82d51b4f0f0c2ca4d9d8e7a49ea0fec28703f9366e1068ba0977f4e1420787390e1649245df8efb277a36aa6a3c03f00563b7a6a0d311060a0c048a34c8b885e44ca5d0c261004e2fa49788111247d1dd62b0877482f32e84040820d02f12e861a09012957f048482548cf8986113a1a0c081049616fc217821b089e01cc1a0879c919b185430885588f3b4024467886c8ec3009c9fa41f9805a08340e192f1248a44d426a81f883870b8417281c288a70fbc22945bd81ce41da2b5c42b24c10d06356834083fb0a2c18d4081868a02020fcc5c709d906b62d39036810307e465a85bd03f206b4040824b03fa009c18e807d0db61cdc20784d90ec20a342b54761841e16fc8c9879c8ad707e42de81ad0102009c12581fd01120c7403e86db0e6e083c20784d90b7e464c36f870b0ad600bc13582850512457c3b08195011e2afc466479d81262e8404845bd83f232d40d6820f02f3092c3ce408183f232d4125900909b206b412581fd041e16fc0fc8089004e4bc464180790dbe1b5c3858ec91d8a1cf418e8ca302f216f42aa84f923c2020441b82811972442465840818ac209ac118915f067a001c0408127266a1f4a2dec02700f21b5c39e8ec9085216f41358281197232c48b691e1024e13e42cb8ebd266a4abc64445bd88523b44658431d8232328a0bcc12902f107f604481f9191d074610382d0835b0d140fc829f004e092c2de85611916139477a819726d24eac39c873b271206b438586e103a20c748e2807d03fa0ec41b4862d02264a643804c8b83f232622dec5bd03f30d140fc4bbf851a4dcc6d74ba180920b541e0876095f3130c6ea48cd841e00bc9be9193004e233418d809905e64f8c57c85530672498c8a68aea919b0224013802f25e23e2c7f58125063601f417986db03921cdc00c91788ec300bc9be8017008e3efa2b5c42924361e6c06a85bf089e12ac85191a505120574025820f005e02642b5801b225a06dc9128f1f05ad0b3e1f482d483f323340fc8761004e092c03c86df0e16350401380790db63da497b802700f21b6c7b48f5508b6402426c8c6d005e1b5c76286df0e16022414f8bbf178636fc1678dd100724e8c1798c8b1bca2e84146900f1bbe44dc0494c8b804e1cf480a42cf80961e6c8d2812704d60b3c8af8d65032a3df2466c24b03f2233401380e11eea3562466c0891bad07e60fc824b0ec2402426c820f1eaa116c044802f0ad6369c46648cf8ada21c2466d00909b216fc8c98f5508b6022446788cd1bb5233e146900f208e024c16a8015008e3c7c1e08cc1017523367aa802700f21b6c7b486d70e7a40546e7456b841e00bc9be85bf232610a4025879b2436156c06a91bb272240c20fcc027049601e436d8f691eaa116c3b0900909b231b410785bf1b36156c2aa8c8b0dbe1c2c26d84e30d8a022414f80e11fda351c7ba80310a0a108c9f591bb0ada15ac90988cd05e649e46a68b811aba07e42bf88ce9b3710a46458d47804e01e436d8f6901c240447ba8d549917083c80484d90b7e322c2aa808909f2009c03c86d70e7a351c6a191e11b9d351e03c86d71d9214146a18fb51bb5322e01380791eaa10a436b873d0112350c7ba84792416373a3b0c027049601e436d8f690dbe1c2c36280890ec236ac6cd8d9d1a8d1d8612587610112322c6d3c02700f21b6c7b486df0e1636767f68d41800e00c48e8915e99171b146d44761804e092c03c900909b21d8436d8f69221a009c03c8c8b0db51d862df86db1ed21b5c76486c501120a7c6a08fb5006636bc3b08f971b4e07ac8844d9b8d8a02246d586db1adf3da48864cc185c24f7a645c7372729)))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc5d080d900ce07e46e18df91afe0094089924904d6159c12190830e161b7c80e8e62974349247d28285229503666a0802b00ce00fc98f92fb205a1e7c10b90b901b12bee7888afa95d312fc5744b6f805607e401f8ba119aa49247d28edf050a0a2409391471a26452c8b88cc716de34425d0c02b00ce07e401f92b324923e9476f826b050a0a24093914722fa144c8a5917118e231e46fe8dc71b0600941218113174131e627d8829048636945b78d6a98e310f42048dff1b0a31c47394ae988ca2ba2638c567032e090c70c4c0b89e2068c8708426980b2c1c78888e696df12445b74ba180fa2dae2b386df0dae1c2c39e8b6a96df1194973909521ed2dae117800720192d5e122824b19c928c626f870493df27bc4ca81a914612d260668472944f097c12e8df083f34acc0fc8b49041a289c5b68b6f1809289e5a4904d01de039c10691330056019c0fc92b3181649247d2828505122e842899377180a4bf42e385d30c222dac5ab84ed09ba167427d92f116122c2c5a7844d057e09245134c0b99162d2237ec6fd035709140d54c05807e3fc497c80ef20612d2695981f9169200fc6778d39277a02425a4cc0500ce4acc01f802b1dbe49241428513080a0a2413581f926d22d245a38ce719d6302c27d84dd0b3a0b0c5844c0580ce4acc01f802b1dbe49241428513080a07e46768d1f180a34ca637c77b0efa1cd43a0840f00024032604c4e11d41301627d84e1112d2f9e32d8aee838700b40e14ba1807e2d945b390309377174c0d143d39a0e045466c41f9807e00349248fa5051207e40a089bb21d64bec5df83d30f3d26ee7d281f9028235b48e5924905120a140068027007e03ac87592fb042e0b0415d843721f60d4c638811115da064c1d384c90c991c1651d89970a4628f20fcc00d1a8e00ac382820d137608dc0fc81c3181244d24ddc705041a00ac6a3800d004e2e84606807d0db61cdc20784d926fa312c89a4705a4920a240068c6f22e21c145df83d3228d1c1600692b3249209ac6a3870518de479c5e491710512009c03e86df0db61c2c39b89bb180a2f9a637c00d03aa31ba3adc4bf0eb531be7d2924905124e74959800d04d6351c382802718f2052c642807d18de2f945f3cbe7228d321601f8111181a47246248c4b206131e60138bc918e301f47068c6f8db64f747504c09848e3022636cc6f18e20c6a114c13b0451104e232841298cb196c44a4c0ba5f24522602d09b26363ada4ddcc6321362f92382c1791b5a378c38289ba977f090c5f24acf978a2f1c18d49bb9b5a4c6c6f447058e0a426a4dcc7830b052536064815c823f043c084811f06991cae2ef850e8aeb15d484d4563895611ba2abc10f02120e1c1c482d689fb184430a85c70ba6155a21bc5d11e7510ce1b7892884b3092c12c437f82460bd41d0412d85ea04b2119c1131911067e4dc8ad3159e148c4dd412d805e13f2041c0c1033e2efc096808281fb03f40808009086e08ca096c02700f21b6c39b840f21361b5c39e800d1c1a0834976872b1d0e16e48f085190a3a2042041cbbf025a067c060800d010632dc006802718163dd2041c94d001a32dc017802700f21b6c39b840f09b23da47aa845b001a00cc7ba93a301b60ba47af8aed1cae363c0138f7501b600cc03c86d71d8a3b2436f872d0e161b6400688d104fa0cfc1bf843307a2020c2b181270b7206442628eb295db395c08b8d8e929f4fa46bd81191acd04b60cf80c10a2e253c6cd8aed129e09840964aed929e067c06085171b3600340cf894f04c2321401380791eaa1b6c22d8f690e6e4f84207494f833e03044a6c02721e63012484c909129a148c4a7472b9d4e497c74344e7807a42621a0c20b03fe0c6a0cfc72b068200bc11b80c10a2e0034273820d15da442c26c92951fae07140cf819d25da01ac28880a918c31f2428e87dc95db08dc0888aed1819139e3958341177e318411b812d001a139c01380770db63da4006824700663fb46e04c61846e2efc1a0872b025a0034606ce5702323762096c00d004e101c096910b00ee3d4c26c86db08b63da46368cb6825b0bd4017800d004e044465b812d0d9a1cd427ec40f081a136422d84fc8e5703041a082370e5600341238e568e57145c09183ed26620bd45f4872b074207fc31b802f18c2006404d81cb0bf613b432684610ba613240818c0d0171318605a80bd0bfa118432685d50992040c606d0390796063a602c00d1c19096670682591cad2bb61068be88ec3011421584228e4346f40f1831a8e33207c165885889cf091c65244a59d3241047424435887e4b62219c433086a3f4a191c12307da064a13fc465097a196c57640c1894a03045df8721043600ac2df842f1dbe15ac8ac88cd006200340138c491d0e37643ce843f2222363c03c916b0dae3a6c7648153010a4afc13583bd05a909f62b38760818312940068027080e0a7c60281a50e3231846328d61197e3dd47d180330dae1b6c7aa8f690e6e47cc20783230be2139c36090a9018209f413f4719980a12945df8c0d041e00340138f751f461b5c36d8f551d921cf439b840f09b216fc23c920b1d0e3ed48848ea684ff09fc38c4c05801a3a842528bbf180a30360068cb6980b00340138f751f461b5c36d8f551ed21cdc8f98c05181703846ec4c05804e103c39e800d09b2) (ReplayFast.packedGroup 6 0xca40c9874f11ba26cc7f389eb1c91018e033803f00c64c2481641638b8a353c13588d31fee1714477854b089e10bc36b8c15064639240b1825f1bf62c7e0128078864703ac0158123163e175419181931b820fac81693af20ed058e0758b1f00c6058c80e82112025058e0758b1f005643ac10680150086010480f9029053a417c179819101760cec0b188dd13663aec9654ff79cda1716477854b089e10bc972826b004e17147fb80831d0e3a8471c8d5b21ea3b4470686e50db21cd403b8079022208dc129812d1cad3fde2e288ef0a96113c2178fa5028200fc6fa806718963a8471c8c4901d63fc41378e13a1ea38322e2c8ef0a96113c21792e50112384c87f91cb1f4a00fc6fa8ff70b8a09ac74c8fb11c691716044814120b61ccc39e87390e16101c87380070b8a35cc2b093e4a0b7468c6238c431dea468c705826f25f53fde044826b1d0a3ec47174e1391de02242a5844f085e4b947098f939d0a4b347174e13a5ca152c227842f11de0224013826b1c263e4c8d187331d923b447d88d4a9f2738dc6ac84a50e7e1b6491b4e138112009c70984dd1c6e356491b8f378ec61b5a709c089004e09ac20787331d921cf481b8d4b1f623562477c54b089e10bc972826b1a1e34946938d1b09ba416c66190511a52102c47785a90b4e33dc695828707f2199484693fd0b222a1e7d385df0a2123be1358d2509ba102c68d8cc320a234a45af8b5b11de049c1e5906102862a1c67b879f1e6e1b941f9877305ae15847fb48ef81d623bc0c8440b9986346c6918e130e7e1d1c39a86ed08162a1c22d813505ba3322477cd2509663e4c2318d2b1e2e482c30c873f11de2bfc39a848308154186135905d9f62349282dcd271a1e152c227842f1a4a09ac0338fb119ed414692f904da0a226f281bca8723c6482a816c5d52039018e0168f8b00c64dda80ecb1f005a41dc0ec90a5052526f62ce84fb0aba10f42c345d5863217543088ab51f3e26f280dc12720d5404e01691d700d53fbe2d492469fd74e2c0e34013802e004c037454b81d6152a7e9c24f04ae3832793cdf50529152e22492e500e607641618b1f1e4e152c2d8829b21fe3e940a0847311893ea655a896704dd3c9e22492e5163e3c9c7d4830508e643fc7e980729f53185c0398fa9005a01b4020901f1fb3178c7d34fd383b22c7c16182929e4f11240398f270b6a4a7c4624f27963e112403982c31f8d2c7e1df83cb03212c7658e8b1f1e4d3f067df92ee963f2c7458f4fbf9f823c9c58e8fbe9f831a0c345867d15652c7e34b8b1e963b1a743438b1c9f7f1a0c33d8aae963b1a4c58e4ced861a178c23742c180e6062c160832f27592ae66768ab899cb33b473684df19c933b626e84e119d93ea616193ae975b2eb43734f87a1ce42549734f5d84ae09c498c410ba66a042a7a9cec91dd93cee98581510efa01241e280929e4b17dc3134ed782a212d275dc4c720b504c6011803302613ade0938eb587b6424a758c01f223648da748c12922d9387603380c09c33033420d80f32262144403080651c2f078400d4b0781324db455a8967005a407c58380e720c20c6a583c09911ba4d2490f4ab58b8e4cba4b3c5e30b9e11824abc96712c61a144ab4aa7954e2ad4551868b160d2ad634486a115692a9e34e869b0d062a9a70ac02f2549032e06480cb011d384e6918cc32082346a703c67b10c137fe06988949bfb4e04372427d849609f26fac0910796023a6f8c02d223a01c26efc033257920162fb86248553204440282a90ffd374627d875a89d70b8c17384ea9b83173c2f182e105ce118405e4d9b80063b9a6c3c5cf0bc600ac2308d6c9aff1cf48f0478783e21e1a6bec2e505c200bc0e44d7b847a09f2633c2e505ce49a25f0cbe121ca319a6b6c0eb26f535ae424884306ae21626b3c51f0a56203a6b0cee704e63ea415a4b41967e04a45a04d47847a2da25c8c273172135061398c4e972309c45c8484185c60b84420884706c62182534c36f06ba29a25dfc25d177d2e7e17182e7021e2e7a5a0c12705c60b9c0878b409a2f460c36b4b9785c60b9c0878b96838708340e14c71808a31c2677c0e10f6d33ae05b832b0179339e025921b24a64d621a4c09906924d7a334c6bf0d76187c334831a998f116c9824cbf84c24d4a652cefb27ce00049b58770991702640924c85822636024dcc65b13721d1263cc33101e530867fc91c097b71b6c5d6cf6925ed2e860a884b288a709842294b6f8f0648aa5a9c15102111df60a892be8e9702649af470d8e964b0a297cefd213a4c4a0fcd09d1df9036627d859d03e6137c297925080cf036403392b303f23092033c067007e43ac386475b8aba10f42c3877b0efa1c1c3a090bb22bd1c3606c81f9184203640fc8567264e304421e8bad0ba6171c033820d2492351c1358b53183a13b4978824b09f616745ff8b6b0b0e04643bd901d0e0e000c8af40d981b2019c01f90ea81b3019c106802d01b2145c9bb913481b3019c10681f91a8e306c9248fa5050a0a247ec406783f24acc0338c2500ce07e49938c112492351c1358bdb183a2d4c27d843d0e1a1674610406783f24acc5b78c2301b22dbc0fc92b300ce399206ccb6f03f24acc06c8d17256607e46e68d411cee2e843ad8d8696df2dbc01f8c7180563e2a5b7c0d916de019c0fc8d0d01b2)) (q (ReplayFast.packedGroup 6 0x270428d852912a52706525892706d227f24cac9950a5228da4d5ce5709be37ca4a0c90320b5244e49b893f0d0a2502481c91306ce0df44818529127d244e4d58365122614a44b449ab952a14744d549bf93460b2c38289bf127324e41be8365152526fe82d870492bb2c44587867f15e924e64ae893906ce248a0f0c1e111f9195e19583bd0cae390417d49a393a6278458689d7161523f60f390928caf0ef419582e1015223f41a685d10cae407c78f49998bda15b42c084ce92a724344cc837d13b90ee64d1886b0a46251c52b8adb156e285456c83b90b0217bc4a949a39026203c4d18907137e27044c883b90b02179c4a9c37d0f5d195e19583bd0cae424a4a8c1e3212523fe5af8c0302322ee247ec3bd20963caa47dc8fb11fa2544250895a91fb127424d895291f723f447d849911fd427e024808ea13b0124142808c9c8317241a64cf988ee228a12fccf904a6097c7204cf999f209546974657833a195a84cd12d2601425619582e10636075e0ed81d7212702ac96b505183b64142841c6310f5609cc8db506d804641f2739c43f1ce541960608d06a0c3008c8788fa2a0bf04cc402505183ae006a239c79b011e011c2394d33a0a237b46998c98a0a3414471b81ef196941460f881f3193d3e1e27284df1cd53d86820909d1de91d669618dce89470a04828412b897e1244095843b09463e1c3ac80052251368e6df84df1b453cd619f8d84883f107c6e44f3389aa068a53bca7706ae2a924c6d385083e378a4c0c98b130215fc4c64b098bbe172c23049d9a3560b524ebc52113ad274e4e98b0913aa146c4ec4b098a52148c58449d38a56147c29289d2883f107c6d684e11b95107e26e84df1b49035e7bf801b083e035c2394eb980a603ca0d4c1a91c152bde2e085bf1ecd1bfe0119174835706ac37f935691a3044c4684a6ba42e2532468c8d10dae4872503c12b02263d1490e49f3803e41f24f6c3c107f91156122906486f70a4404a437788aa04321bad1f30d9a1cd497a436d86da0dd41be837714e10dd61b68a0706f627b21b6c37106ea0db44f94a63851e3cc2517d1f71ec1289675c8af71cfd25fe1708329063506061e0818102c117ae1e690ac86f30de41b38a6285db17ac176915c92f33cd4799497792ee28944bc84a1147125de5178977093225fa517c49b093a28ba1b5c35906e60dac535505b9cae09641228ce2a0b30c0c18a80f2a05b07bc699c1f71c15140e1238d328407080c281501d8b624422809c40927c93ff621593ec9fef09849174ff183ca3ff27f3d32726511e9622287a49f7f08e4938475581321d526b6c02b1ad93ebe21793968bef17dc9904fa9864a4a82068c0d122611dfe220877e8abf138c2af434385b60d0a005c23f00152dbe98984fb16de1d127b6cf690e6e41b42074f5ba3f64a34049405d83ee01727a3c2230ff925be149896e9e1702643aa8b069da3018c9244e7d8dee470273dc027222139ce01e86650b2a164413584f92189391e0a384b29c5b10a495b4e21a01e46cc8524765808a1d926fcc55d088249626b0c409274934ce125823d1c413436000800325753426010923883a3411c023828d0b664cec0e84b1da08e403c8cb4a9d8b4a3582513cf470525282e1ed8e5a93ef15748f248ef8b4a09ec7c748d38dbe1c2c87248c18066434c3668f96900b11148b2454b803e092c7ba440b84964fca191d25724bd0b0684f904e8577186472d41cb836243e20c5c42f030f16ec9f8406383960c8c03184470896132497280eb1f5e00ac0398015007e010c402818b0222061c091865304d6020c15d8f5b06a10aee0418027057601f41608e5a8317005401580eb016a02dc194818a8583097c1298e4685771b5c7648d5f1da23a2a0e5c063088e072c07582c100e6048c15d826486a33efc58e8a9c83970c8c03184470896131426492e504d603ac7d7802b118201cc00a803f0086010423988050a96072c194818b016e048c1a8840b252233c42d6ca0b142a11dc506440b9572102a1a8c20d042a0d446998d3b0b5a33f21a8cd2509ba102a0c5c2e101d62ad4059818a839700ac075826b017602d446e818702460474902835111a6083410a81cb052e3cfc7a38fa891a727dc684936919c5201686e8337100a02ea0c5d01f077e0f2c0c545d585c20ca47c242c180c6111c0758faf005637041608073002a02dc1e580b5156a0ca480f42c180c6111c26480eb1f5e00ac0c582c1002a3db21d5c2b10ff90e86415882f0ada209a1a9c3a1075618dc1a945c581d6048c0c5432380c6111c26485c50646112c97285d511a623bc60d8c1d1cfe39ec2cf8e7d051600ac82c48ef9ce2169c73648d3899249d4262854b81d6152c569847f1191175626484c524ea1754469854b08ca39cc4778e7891a7234c71385a71c5923be30c8ad291a716ac2d48e7e8bab49d473d8e811c5218642d68ad28b8b39b41918063088e112c26284c925ca39a4738846522b238942d5854b9f5e01042398abc8647018c223844b09924b941358d0d1cc6399c19180eb22b201cc71181eb042a16ac7858df88647399c93a8e610c32169c5694063a5ca17140318e5e82c74d9c36f40639fee1714477854b089e10bc972816321fe472c7d2814108e600fc6fa806701d600ac7f883230baa018c7c581d904d2289c852832f066e) (ReplayFast.packedGroup 6 0x31620d8c1b121251c6605080ab2556078426bc55308610ee632b832b014202a4957817d077202321e9c3d30222195c38c43d389ae1f4c02883d307c602ac05088490bca301c5ce811716cd17961958cc1212a1794168484988920df226bc5bf09ad071e0ce81c68e632d7c60181171731135e26b811106fa195c19588490c064c040dc854311b20c4c2e8861310f6195435b873107fe4abc5af8c1501122bb243dc37d065621ec84948f9929e278246cc32b09ae212498081b90fa60b441df89511981135e088865706560b8410782fb0b8e135c10348498fa60b848c988490aa649fc81390dd033a1dba424c8d90fa70cac8b4805105961f4c1f183f9058e43744248b5f1a4a33040f0855290931f4c32b83e302fa212407582370656036c47c811717323224660801f213a3dd469f48f99802328c84e801f1eea3532424c111255d1f4e08886571ffe1c66050810c86fb195c1be80a911f20f443e9871906ca212215dccc50576332a486c9131982185c9dc8c5916ce091c4bb48f980a223e2484c4450aba102a47cce550b7e0df61be844e909f2424079437d86fa180c05485f90b8e195c17088f90ab6213c10348f980a2062405480a10cae0cac0798067011a4abc47c49098f3e1e721bec37d0312113a250c895110a12843f948f987a61f4a12ccd851c9637246a88f3504b1236641e82d087a723641e98cca91b323646bc81191ac9236608b81131b7d0df61be865701520ffc427c4d70fa516b672486431cd9147e4ab851f0d2a19f44ad451f92d21a6c4ac422b867e08aa1bec32b05f60df410680f286fb01441be88cd188d0ee603380f286fb0b841f2879d221d0aee19f8259825223e2115c2471231014628b927d00a106fe4a4893306ce2472083c107037e243428f890e837f14ac4af41079222258c2908960811b0f043564051815e06fc02880a90b5a0aec1dc8107109e0964195865704560b2c04682e11212194c30c889d1cb6135c1be8cc10a46185c46c490b896e23ec72949098a2e0c5c1878f2f203e4454218437d9212120450e837d15cd242657e836915192276484848112aa148c485484f8c06134c8dc43b980a2180c28b8f41015216b40df86a907f20f9415d825906560284115808d0cae03cc0338061021a3cbc7ff81591982185c9dc88fb187d0aee0548657045606fc1658107011a02bc4278659113a0aec33c86b10771227612c851700a2134c44e80a12259213e12c80510152028432b81bf0596041c0468517109e134c896889d8c2a079c660851107c6011490b484f90e61aa415dc84f113a0aec47fc9070a46251244eca830a46269a427c9910a46284215dc365057516b6028860301520cac32b81bf020e0234057884f0b5a21ee03082ea8b5b1ad40c483ff061e145c07980451e7e16b49c38fa68b5b1ad4165889d0b5a21ec29189b48b5b11dc54086191cb60d942d6489d92862422427c18906560964079844d1da9014632b8259037e0b2c083808d00a202bc1708fd7015602a40e3819d1226227442781890d6a0ffc2268ed5242d213e446884f0d0a23fc240894a91ff0b2c47f8e5b06ca209a47fc3f911fe1dba489c61307863302481c6850d222c4a0dfc22b04b202341688051037e47f4083422b820e0234162883d045614ac450c523113d08ae6b38810820f023408382c5107a08ac4d1483d877e18540f28cc08457041c162808d0a2e0cac170822b1026228c3b6c521114108ae30a81fd1e1d041e32b8853020e08ac41646ad821a056226bc3c107c610769578ffe845708ac41e42eb831203ca083c08d04b2145c19582e1036a06fc16589b7134618540f09093083a36ac289408d84b20834887825903760b34028832b05c20f8c58a933680a3096428b8657015e0cac17084d900a20b34163820d03fe02340c483e302fa060c1fc8b1512fe10dc9dc867305d6185c2e38431020e146c2928af109022b92083d2af1fce194448189d313820df41b28a98811b014412c820d221d014626b84d904b202340da82bd0596268c30a909303c2018420e8cc100a20f04049408d84b200bc26c825909ae2504046844d038e06744d186150d59023612c84d9038e067426b89410cae1db439883ff07860efc05484d91fae023486d93e30656041c48985171c3212dc48189bf124a25dc4ee84dd1cae2786666811519b5277673689d7849234024dfc4b70106253c4df824b12ed26fe72981191b8d240e25b88fb1ca624940418e791206360a492cd1109ba34ba489cfff18c1240e19f89128edb250426c865705c21dbc30a89a301521ac447f892512062d3c3b68bfe928313641f189bf1282135a4e9ce5709ba39224dfc2cb134626ae30a895383c233024a0c25902fa0f8c26c832b05c23f5c047844913460b4430a81e503fa0a7249cc67b13a1135e4378529100d096619582fb0b8e02a494e93010cae250466084d7046e416c12c8ce5127121ae1758acd1592147c56542eb85d621aa26bc32b24fe4c0428b84d7059a0b1c1128069141d135e05480a10782041c19582fb0b964a7493f93010a2e254c28889ab136e107426b909293570b2c26b9093083a207a4a9c3e30a2e268c165870512a6249472b84df1b46338c0898d68924b249c28d8924928302ac054832b260249fc0508657253a41440f089a3059626fc4a089ab12a7))) (q (q (ReplayFast.packedGroup 6 0x20f4521406580a20e3c1958065034e0bac24c41a780ca0d1c028838f0726069c71c8499089a0e820d3c065034e01441c78391070a0fb405082f5021a019c041842f05f637ec7368f871245069e028838f0722349c17a8ce903070ea46874065868e060c028839300ca0eb403481b90aa634ac67b8d2707da15bc66b82f5098233a40d389ce8aa7014417a849d893a09740ea449d849638321d6c051065603cc17a83ed12f106e61a381b91c72092c67b41b980a20e441a3806500d2028417a838500ce0234086839303722234240887885f7020c0e0406580a20e3c1c8838506560624175806900ca10bc226842b01420bd44bc83dd00ce0b44086883d13460bec2f2434780a20e3c1a3818905ea041c24c4347853e060c028838f07260d54195840305ea0eb41e183bf068e041e7e98106868f12642268346830701441c7832b07e20fbc07982f500d2060c24e84990576041a24ec38f05ea25e424cc825105a1204410418380a20fc41f086b500a20e3c24c82f51356268c7058391070a1d2c0c144998aa6464c4a9436787820d9c0ac43b9a52e33420dcc8a91026226c0dc856f034e35c21bec347102e0ec440d4181878206041b3c06708050d1e40b882b105e20b4418857f0bce19f43d742fb978630745b38b9d186639ec5c642bb847a25e214ec2e11982407c0d0801a83cf062488740f7a77203da0f0ce3f047a19420c1cf43030503de3088617053a2e6c62f80f70371075e18b932c838332146e240f78382075c07b87d90d221f8a0ebc8550d2221320e0c7f30d221fe20dcc7e110a603dc3fb41838f921f6c0d387ca823733dc083c23919d102a66ea8d230226362a028c0a903ae0cac02880a90cae0b84083811b0bfe02ac050830f07f605f40c1819d07fa1a940c48317003644540dc84b5255e0aea0dcc49716920a7208dc10706560144054830f07f6060c0be83fd0cae046c93f8f6f0d664abc0dc81c103c206744a841e183c20da46bb80f70fd61f9c15387f483c3200c42882a71065070602880a9033a0c5c32b8e1f06d2424c0d881e70b2e215c42888330afe38ea0dcc32b00a202a418783fb0cae05f40c1810710aa0704195805101520c3c08d927f033a0ff435981b9102907060e080f70ff106e605080ab01520c5c452801b054e06c441f411b8372046c32b885306560144054830f07f6062432b84811099046e0dc832b00a202a418783fb0312041c1fe867902fa07842f78369037e1ea437a811a84b30ecc1a3411b82ca046c07b82fb0fe50786195805101520c3c1fd818911260ee40dc41c1a55e35ca0dcc0af1102041c195805101520c3c1fd818302fa195c05781b9130e2a2c07b8369255e35da0dcc10706560144054830f07fa19e41fd817d0cae02bc2f381b90382148c0f083691c3e07dc0758ca283c302bc0f08a88838319e42f392a70f2e1d5c42581bf86d24aa20dcc96d13520ecc07b83690c5a28bc9544107820e0144054832b061e0fec0c18189015e09643ec4107820e0cac02880a9061e0ff41fd8183039e0c5c32b927f1ede1acc35781a5033a49f40dc9093036206fc26b87e30fbe1f343f287db13321f720dfc55522d206fa0dcc19d11f9041e28b927d020e0cac02880a9061e0fec0c18498820f145c195805101520c3c1fe83fb030605f40c48657015e4c040dc91690382028493e92ab020e1aa4358822b2126079c1b384b51ca50d9e44e8366820f145c93e81e1020d06fe48381bf125a24741508e1e84b312743ea40a981520144132422b892e2d2447d40a984b202a41be80510cae1cc43e98cf7045635ca3e9c37d01520144398823b06fa02a43e547198e32387a398ce1f0f961c6611f8e568ca324a448f892b1232245449389010bde19ec8418795254d135e2a1927c86cf24fc4b48367124d12864d085291481127624087e0893723fc4a344998fb61f8429487c8883b395c11d8cfc84b302a412c43e78a2e14448d042598cae09641e092ae86fb09641e0865702224abc1be81891ffd0df608882590782195c1be841c87a723e472b437d8cae244c12c83c107ce437405784b506f90ee624088a886fb044495782bb053a3b042e685db0ca20df442687f3112603dc1b48d7686fb0df424e88ab0902220a1bec7ef05f712043fb429d89420a743fd84990fe10aee7e48e52853b126c24e888a84b30cac02883fb1982195c0be8183255e062448980af0e624ee4308861709ad08b6123822c83c705f40edc3c102b906c61df81e31981014615d80a907a60df4028832b0362018478f80f307c6096416381db212a185c2e38849041e0bea12cc37d01520aec0d884490656018407983f921ba0f8c78f80ab077202841e980510cae02bc12c829d22d2179430b86131f3e135e43d88fb12160cfc5cd429d9e3e1c644898cc1096a185c47d87d284b30b8498082fb0b8e330488a81e709ad06c61be80a106564264849825905f606c40da819d0892244c16883bf107a23642c8861723260a7421380670861096617c85c706560284055837d04b203cc1f1844904ce179212cc65701520ee4050832b05c2171c818808d01560f4c02880eb1dbe0962046c17d01190aee223837c84b3019c12c8e1d05764192486c04f273d236605080ab057a0efc2f2487b926a24fc24089369093244c486890a85770aec66c47d3a326) (ReplayFast.packedGroup 6 0x3dc5b8808d169903de1389246815f2da46318b8f18e609c47c78be5015e2f1406281eb056a1c3c76492e523dd03160169376815f09c41ed91dd024e04a45cf40a9814e16c42cd80a9018a2da46318b3b015e2e3a062c0c501ee2c845918183a6ae1dc43bc8ec91dfe1b840c0cd0d246d03de07b8181167d03de07b8b65030340ec8c286de81ef07dc1389357269a0ad2062c0f7018a03ee185830905fe0c3406184dd165503de5c584dd16f9031662184dd16a202be1388f08815316e42d88bfb17f22d2c0548fa30db61cdc77e8bf0814f16c42cd80a70b722fec5fc8b4b0ac2462c5e7933f01523c745f840ab83ee4362053c29f0b620c2c17f80a7015e089c9bb80aa815f029c01f8f8a814f173c2d885e109da029c14f830b05fe0b84057802d0442098c3fe882710322b7c0d440af801e173c2d885e109da029c05780c481eb2b7c1318996815f0bfc185829f0b62089c2e785e109da16d431180910b1603d40fb80af164103d6409880f0a362032062c2ff06160a7c2d882270b362cdc5b28c1b1f46158436f8777268a35f470540ab8156098c3fe40a78b62166c5b480c516760bfc185829f044e318c60f80a71e122f9413592c726ed03166319249183e09ac01390d11f1e1b7c5f28715005a0ad40f59376815f2cec2b082ff06160c342d883090186166c8c48b2a815740b4185830905fe0c3406181f1164902a62dc8b2681432e4c5bd808d87ae2102032c0fb2389018654f869315e90146030832b00a203ca02fc1131b25014602883ed00be060c1c780af05ea0192030c0eb00a20bd403040699142228a030c0af00be014403083ef03060e3c032c11b0931018602882f500ca180c04684f300a20e141c780650656031407a808d0722028405580af00d2017c0c183930ba6177c2ec84d309aa1d2c1b380a907860f7400d8061008a486425b80f7093608ac0f08d2c81ef046c0c040a985c2330480f81e8811b031403280690a7e004c170832b00a20e141c88065014203141c9805f0a7e023420183c11ec612d4170832b00a20e141c88065014203140558393071e017c034853f011a100c3a583c11ec603dc00d80451692046c4bb80a88303127405440f7a4d608ac08d82fa811b0f74033884f011a043430980f6818b0cac03280a1015601a402f81830c0601441c8838507260b8406283dd030206242ac88cd1982407c70b4189885e0606028838507220cac03280a10726180c0c1805f00d202ac062860309e60f742e9829c818b100c18783c107864abc062818100c2011479f819f1e86147c7524181861e06fa062c30f076e01840df406980ca0cac0dd80690302113c02fc065065606240d880c5037602ac05081e700be069c0dfcf330035069e187820508050606166854108060c3c11040c5818a014417a81b8818b01441c78391018a1f2a07ac3bf058a100a062c051071e0e4c417818300a20e3c4168051071e0e1440d818101ea01441c787fd0c5a0b6c30485ef00a20e3c1aa8325034e0ecc12c87270e521ea40df867b03c6244c79181cf0e360314514844d1419078e028838f1492113450b41a78bde01441c7835503c60aec0d3883085771ca43d481bf0cf620c20f1c1b100a20e3c0f187e8834f18b433d91a70f421eac1be897b089a25ca0c0c0af030601441c783851326287c4fc83250c5a069c511867b0301069e0578051070a0e3c4fc82db0306287c30481b106aa244c79181e3039e28644ba83b304b203149a54181831202bc0288385071e27e43168183143e179c0d8839106aa0cac0df87a10e4609640798975014206041b39241011903d6057818300a20e3c1c280f5034e264c50f89f91f52179c3479285037d069e0288355070a0e3c0d880f50bde069c79181e305761a3c1a38fa90f2e1d5c0df847713f50d1e4c7834712d50aee2f7818300ca01441c7838506aa27f451582db0c5a183c228897d04b21c9c39784cd0c060bd427a41e3878612b4339834903c5069e2f7818300a20e3c1c28355057627f4526867d076a1ebc2bf857d034d0aee34782bb0f4e1e8438b87230f563ea44d0898f0c560df412c896a81eb166c057818300a20e3c1c28393133e292c51089ff064a14ac2f483ad149e1a0c07a87950c350eb60288393015e0e3c510818314963c8c23b8a2c81eb1c8c3d5805107260d541da863104b246a4305865d01ea125c0f18981131620f42be8988836306c402883ef05ea046a1bed1a90c1603d424b81e2857717bc1d641b180a2028405586ab0d6a02bc0c1838f070a0e4c1aa832b06fa20b441081b108ee185c411418380ca135c0c1411b8576046a0e0c1c11a1d127624b855312ed06e624e81b919d1154e1e1867283630efc0d891bc87e30f0c353840280cb02bc03243a1847e349a032c06510d2014417a83a107c3349c68784e519d10eb60df91a70c5628021d4cbc91bb105e6125817887430194434805107260e3c032881f07520194028838f0742207a1d4c56f10e10e8602882f503a90d1e316825923ee06fa17dc921125224ac33f8e9e830717e4308805106560b8493e862507e20f840798cc104121e72032c051071e0e441c2839306aa0cac03285f90c52189493e867907de1a9c29d82f503060aec413882f103620c4414882b0bda0ed42be87ae830733a40c18d268373091469341a793d2)) (q (ReplayFast.packedGroup 6 0x70c10680c504c210bc32a844f00e6130c1ff862505aa400c2ac858f00c2020c1a88b7081432fd40b085e10b9e13d40e280a100c2019c18582ff0c4e310c0df842b010614445a3909b134600a439c81eb0df906fe2e782ff0c4e178418581bf18e214420e2c0610b9e0bfc217821b089e48a4261862482c3361c0e2816103c630c20b0c1c502c2078c5aa40c597ea0834062416183ce07141868bf500ce0c240b081cf16fa303c099842b0fd9079e0e28baf03c701142158ced084507165fa81c517522d0c0e7c067010507161868bf500ce0c240b081c5182e2e245b0802722222e5a0e2cb5b22d62fd4033808316f906fe03085e10b9e067c435820d09dd06ee61e8133170506a617182e7245906267658dde8307044c09487c681f7007c20540f781c21f0a061c42f280502a6270899680c3030c054806101ee092c5fd40f78186018412b8d4681872da40548061047e2d2a054c0610152030c1228b688187018405481a5177d02a62df85cf0b821774030823705c60b840548be516d203dc16682471cae19341d140a98b8217742e7864d0b7e018411b82e305c2030c07b82cd0746092c05440f78bc2173c17084ed0389030e030824b168d02a61248b4c811b008c7da86e50dce1cd47b481bb081d01860618061015202342f085dd0b9e0c2417f82e10b7e17047968c6318e619c4311818301ee469416182bf09da06a40e280fb0a361c120c1c0a90b7e0bfc2e785c10c460c242ee808d0ce2060c0618e5718e6318c796806100ce2cec0c485e109f606a416582c904c213bc5f291a103e611344d889df0d0e276a0d4ca11148a290c22686851465060e05480c300c2019c59d81890b360c2c18482ff061a060c07b85bf0b82318c6398b69262613ec39f86d90cbe2b3c2b38b6f20a6316c135930283070d5403080a905c60b848d282c5057e27ac2ee85cf0b82193a07bc0c31869036600f8f8c818702a42df8061015203dc15f82c90122003c9bb82ff06160c3418480a900c2019c06c80c316ca007c2e08c6b0312028496a8c1a81b302a403080f7057e469406c8b55001a303a06cc0a901ee0afc030809100620bfc2e785c10c460b24165808d1e5a06242ae80670b36178421e84fb030613bc8d0844d201a1d143c1858309f606a426f80d91616186459e41a997da18645554183815203dc15f80610122003c164937681ef17842e784ed05fe173c05485c10c4601840468f2d00ce0c2c1709315044a03ec07b8c6b14622fb207dca3d133a27c4521851d035103de054806100ce0c2c17f82e1262a089418485dd011a170433880f7148227d44d084a1035103de054806100ce0c2c17f82e1262a08942e785c10c46023479681890aba166c32d867b0d0a03dc07d8183234211344ca418385c60b847058b6518ae00844f78f890efa13147a140f78b9e17743268a3e80c30624054808d0bc217742e7830905fe06fc2df85c11e5a19c4311924f00c2070c27781cf040a028451d8a41147a160434389e7058a280a030c1bf011a02a42df8f2d249e0bfc2e785c10c460c242ee867103120afc1658061171e31cc6318c3509f60a045298a610d0e297a030c0a9037e02342df8f2d249e06242cd81e303d20284030863d0af21dc477f80f70502060a07bcb8b17c22d92030c0a90b7e07a40df85cf0bc213bc05081890b820234796924f040a078c16482cb05fe188c18485dd0ce20c2c030844d07ce079a030caa901ee0182102cc6b1876329461341e981520b240df85bf0189079e1408b8a83c702a416482cb057e06fc04685bf1e5a0c242ee85c10ce203142f085cf09de078c050cadf0142382a0f1c2ff0b9e188c4d28a5114b6297452c86870a4631aa0f0c7931f4506fe05481bf039f39b40418b68837f02a42df81bf183600345b241bf831215742cd81bf1e3a2d4485e8b7c837f02a459580831641062604680a906120c3418582ff18da2db40068c22815331240c48309011a0c2c14a92490152166c048800f16b62cc481d86df0eee1c549ab84d91a820b941708817056a4e6413140a195be0282054c08d037e02a45a541bf8ace2ff207bc90312b902a60c4808d06160c240548295249102a6054859b164e46345fd40a997f606240df80f71f5e02a207bc1bf09b203dc6be80a881ef2c9c046818903d603dc2a6926d21862fca0dfcbf909ba2fc20ddc51d23e506c67d186fb1db10626224808d06120c2c14d8189106d069e131881683132e445fe828116f1060e5be8ca516fd060613d8445230d03de29c8f2c81eb0e7c0c940af807a3d4a054cbcf09ca2fc2053c31f05d902862728c1a811b16c42dc808d16962fe45fd80a100f21b6c39b91a317e102860138bf0811b02a42da85b9014e16c42cd80af011a02840f580f5170609c415a87110e1e1b643838ec9030102862d880a9018a028207acb71167e2d0c5a08eb48143166c2d880a70b6a02a405780a11c162ddc5a38adf030502862cd85b1014e16d405480af0b9e178427782ff0b720c240468403014203d45c58c1b09ca060a07ac1f101e902862e785e109de2dc45b28ce5168607c41ed89ae811b02bc04681eb018a02845b281f1168d028605086db0e6e03dc0f88ef5183503de705878117ad028691b8b1f004e2f5a046c5dd0b9e0c2417f82e105ce00ac07580b50222048c32683fd0142) (ReplayFast.packedGroup 6 0x1a3c551484b929224cc1b1892e8e4f4bbc3938e0710bd06360c689ed032521264f18939139912be25784269083009c7a8437b829e0dea41fc0d325dd0dbe1b78a7715210dbe41f836f06c629ea41fca6706ba29b241ec85d10be1a0c43145298a5214ac293889a86af29a453c8357152d0f2e1e783cb0b2920ce33284c70d7920a62fe9320904f2a9c7948aff0d0e2a821b9c36b13d60dcc538835f14fd0dae1e8836b13d51fce04c802f1e1602f2211d2fd222a108a371c2710066110c8f986e30109013e02787f2902b20544d64821879e467a40ac9cf0d022742407c0332571203636d8f6923e5200e0198ef286eb0dd404747fd80563df23fdc3d526811e4e145866707ca2762072c02f05ea048c0728ae287c70a2c1f182d28b7b138435442dda0a2088209ec2dd023a41ac09e8b0681d300ac2de407584363b8403a9023119a03a40788ec703fa1e4a3fcc03d0ff114de09d85368ff34f3c86047f7804a4442209c43b08251fd61ed82b708ce05c23f9ca270b251db60f98dee80d301a4295876c8fe300bc05d8c8b0f5d1fbe13590b08fcf199426184b48fcb08f465047e3831e064c24c82d28fc309845f447dd85ea048c57547db8c863f7a3ecc1191cb11cbe79380908cd7001c3a4459989ba1cba2b4c66b0b31123e24785688fab048c12c47d38022484223fc47f148d1f268d5918e8f8f16cc14687691fa10bb601182ec822b13ec2b140fd82520cfc08a80fc8f5f4f048bf47ada0823a6a15ec2bd0b251eae2d68e708f5349043be8151224108d60ca823487b31e8471e83d91c3d1e9e34088a68e9309cc8b145698ad21d223d0c3d51415158e01e856287bb0a2c16882d507ba099a3cbc2fb22091e4e80f8f2085931b6438382c88ac70a042b385628f1b024c02383cf02b91de684d8ef10e6614846bf40658052019214dc3cb1e9e0a6a167c219059d1da630a90668eb703046e24731a26e146a397c561049215ca394c58f0bd514de08e92ae83bb077429b8f3e8d8318047ed40658ac2065c77a87390e661c2c38e80650d811c9e34086871151134e2ae85a109a50e5e1cb82648e370f343904529913214a4451419f936e3cfc0cf4719822642d474847179b6a044c6b9470f8b5227920eac1d51a4d1c163828ea11c72169475347058e0a38dc2ce8e3a8e0b16842d48ea28dff0c147e546fd8b52168472e46f5860e0c4c1fe46f3824649fa35ac27b004e43ba359c303065219421c2c25507091ac62dd86528d5f0c1c18983fa8d5713842728e428d53009c89f46a7860a0c5411346a580a610c224ec16526450026089800886f3019c24e423b84764f220f3c5b703cd0bae19882ea86e70dcc1bc4669804e103a1f8c33307e1080e14782028cbf013c93745978be6165a32ed23d0cd105560ab81548caf03b49e1455f8aba157a328c8cd200514f6308853c8acb11042b2464f895605721c4c3891d7918c61e792c48c57153c0e446298bea13d2311c5f30c6a1932307cb570c1d186e1df8da68c1f34541218e008c17393412589d68c074b2c78880ba8b9f173c14082731a9117fe71282711a9d17e621f84b68bdf482c23191208bcf0cfc07e45e5803e3dda2f1c61506260c5c3098f908bc31574649901681ff17ec27640098012001c7628ec901fd17768b58d1a8867245c219891a8baf02e49e580b481ff04a407f45978d5e0a722c0c5810b2e28e43418a368b9f38ac1388d528b2f1a2434d8a4c8b03291c524868514690eae1d5882a8aff20ac3fe82a7102d13c627890ab039115e693e89cb017515be9618c770e8d06062d08257030209ec00086f28ac710f482a4499866a12622acc3d10b360ac415444879176120c2438a1e8aa708fc6694541870a36e229acfdd00324db2286c5350a1914e61e083bf0125148e06a8562858f0cbc16383fc8a3f4454213451ba0ae02521c7c327071e0ff2028c0e500a113ce3d68f0089df16440f2859489af2a6c56a835d150913567368f871bf5134e839827b088a4552266c3d502323c1225bc25704e23d742b08003000208bc761878c8943324c413449da4920764971449b84921c6224cc1d9044910b60139236884b06549cc442195fe2c043498aa08817413488143ef89da268a1f3c6170c2a10821ebd0331ff50ee601c90e7087613ec4dc43b7864e0cbc0e443b58ac209142b943b38bfa11821d6c561047e40621c9c34105a90b362ae82cc8723095c76c87710ef23b243708eed000248da046cfb50dd61e0c373801f0066159c1408445011a3db42c34071808a10b4038417982f20ee21c2c23d19b50df65ba932717610c96013832486eb37d40ae436780661bfa1a8c2711f610d26027850b08490d1e27d82730eb50cae01192d908190c9621c91e8863f00cc8f986e31dd90bee36f870b1f7d0bb60f9837485b709747d142cd8b3a462a165c15d079e1652164c23d1b36434215dc7c90fbe0ac43e8429d8666188a12cc2f5005e1da2115c3cb211508961e5936e841304141a54205816e02ec17a812483d307a40218041276907a6036806f04123b1a0f3c3f91d75078e60981c3838631220e2c68311b5070e5fa800d16b506fe2ae84450ea5058614082430ae902860508c12818b145c06040a197ea02840e78b688143173c2f184611ada01840b08bf50b9e019c2ee830b06120bfc2eb80a125da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x346c92784f90b0d02062d0827b0aba00f457992550dce19643a089072416130c2318d2b1d6e12e2028c3b516b6330c5af802102ca15ec028820f0b7e343c0408c7f005a4bb4979842f1dbe09d468d8469089e010c0208d2308ca2d24265876f0ca204cc4c182d50c3e08aa040c445010109d62df820f005a4bb4979842f1dbe11a42278043098619446d7861d25bd01466928d2719860084687827500a231fa13acd251a4e0ed42bd92ed04e90ed61da8cf719d2349c22ad3471a1d02060198080876b33a46618021076a115469185dd1a1e20f49708c7e8bbb177469144559a4e11143178c7f00660a0477584548c5f16fc217844f0986343c6958029048a4d8a1dacce91a4e34941da8d0e89a7070c5a8432b975a41ca0dfc5c1089d031e06380f282633f041b98e5a81033e7497b405182623bf2010c0211986335c028841125ca31fc0408cf71a4e41cc37587830dca1cd45ac8b5d09a61e946878023037e0c7c207862f081a136c271906f1f35020621484450af616fc71693fb280612ec6958d271a1e348c2cf84070cb6020456b8cc923f641aa028ccc30042346c2228cd700a233dc3848c7f20e61b9437387351ed21d041958d0e8e13349c38485a10aba335c075846919d24dfc6874709885e31fc687878520e5014668d93f718fe16fc693855d08122d6c5af8d0f0046240c1078283005e1c2469192c30e1a1cfc24887351992103408e80990eaa04e422d809d017a02dc18180510e420b52384cd050aba13148ca8cc90502092419f82310e121c2c3a086eb206d240e6938d0f19d23d8477a8d230e661314764873d050240da1c2c385211d1e1637286e70046240a2c3c5870ef61e1438386ed0cd63bb2481c7351ed21d0448149078b42157413d803d15e6495437386590e82483425841bd892210242ae870c8043335c4838cc31a4a31fc0108cf703ee0c7c0118d0e804300840de8d26920f330c69292e50646346a481d015081906f668780231a4a2d6c2ce84dd1dfa3bec39c82370eee15c431e90b31a0a190c69585c107f213243f1811d037900866938ce91a4a343c010859d048a17821dac59d09ba0ed477a490189ba31ba47fd2530ff923f60d1801a8fc70fe48c7923d0fc523ee11b812c8fc304843f047ad8f5a3a1a040c491010123e677a8ce88f3f1e7c16a47f382421fca13accc31a52128c68d425b84ea3b6a0f3d1f904b503d62db83ed03ce20cc07a864b09ed1f262db918e81eb1f241f681e7098e03d23e4c5b707f2199426387c891b708e470248d99eae12ca11cc1f1032e08e454e48d3883612c2466c41b211922f614f811b04c640b47a348bb8a0a41fc850846e8caf023c00786569157418c0b548a982a21e6a2d9c5b3208502062ae90e30101228663f8089196d227670f824b023236e2188c31106e916be33285af0b21226e14491b08e37184c38d488d83e64e6a121c243032e3b4c8ff488b805e3df2042cdfd0109220e3858f6918d1198e33186ba91034f54213487b8622012c9938295060607942138f7f0e411e2e82c878a850b012c8d2879b050a052c605487981b6081242fc40910bd1e663cc8e1490bf1584386485d804a234c86747f385ea1fca42bc3bd07824afa42acd73104e38d2429c26506e109be016826f00d50ed678c83b490a33f8c6a64079a1d2109a01dc257007601e2427c23f0a061072425c90d1efe4aaa01dc6df00761b5a3c8cf1121ba3c54786920e86af11945f341bd8d761afc0de927d06ad01c601680708acf0cf4781445784f611142b3823d05921e443728456908f392408b8d80907b008c88b403b8e2a1e0c764803a90774c9c6084827a44e1b5c7d64071842a01c2074c31901d11c3621d870c88af000477641bf880e06fc839410d88ae043209cc755027111ce8a284728e531afc39486bc90374f1c118480581c23dca1c1c2b107050eee960903a85fb164c1e58f3883a7110c25b418182524d7201dc2570b42157413d84450722060477687a515e62014190858703a63e6c01d83bb05f920660f58fea837f1bb40df41ab89be07c42d4802503551f3e139823d05923eaa2f3c2470bcd121e2328aee831306247d14371890e0dc22accaa7104e156434f868d163515664138aa715621a1455642a9855220642ac87ce90332174152883a8cf72b4c56b867b15a91f6e12a87da8fb316949a1419f8a2e067a359c32d0d650d1e11f83468d831f646ed460d8c2e1b020ebc30b03ad133699f90fc840b00bc1024155a67e0552129c25309990d1e2d083468abf18342af41d7862a075a20fc98d083d1ffe18b87fe80e706140394013802636ba3ffc31305261da23e7c2a710691e9e05287d28aff1f4c5754371943622f21b2caff107a2c02156c84b055a1a5c34e88a8855b217c347886085471a5442740d39fd2034c6ff869f11550a862bf82a310220a8441d42a3855a0a8c3ff435f951e0d7c53a4363905e20641b1881a86b721743d388a4802300449b0435986b20d6c1b88365108d0d6e40d835b10390d663e787cb06b21f4241ec67b16051a1e41e86870d3a1a2c455468791461a1c453484b914a228c349885c86af0d5c53e8a6f06c62aba211c3490845199e35d86bf0cce3f121b0c84b06c229941b48a72909f1a6c3508ab2909b3af49448f2a884310844268b050d3a2a92426c6970d2a) (ReplayFast.packedGroup 6 0x4a8c08740fd84ae2012074c7330e763b24370842d0f1e3472046c4c1084101962328280802300440468cf680230d140e1808d000234a407e8d270b7200ac0218d2509ba004468d92ed0856493c02281fd0ad610140368d23042e039c0998b1507962612008cd2701fa010c69284dd005616e45af843f007a00446828065041a158412480e9081e000c0cb821b1a4612fc0999041210a1cfc3a1826b0ee61c1c37c82d50aee47141e883e507ea41dc06d836902dd065e6828d251a4e34ac32982ed0b4e18643218b1881d3349439c87330eee1cf42cc90e70b4e348c10d8d2a80cb00a46744011807a10fc01585b916be349c203819719920194674820d1fee098417a924505a2004400b828b01d246f20cbcd251a4e00a4674820d0fc100a62b084dd005209140cb8779202d07f62dc842b0ec20f9c2b5844f08d612a410b81fd0b2903f60008d271a5231fc01992f7004620f43668d230de21c1c39a8efd1dea103c6928ce909b2083c80e92f11a36341412480fd034e33221a2c08d1a1d0b6e88c916c8437199426184b5089e13bc846842b0b22035454341a7887e03848088f790d96049c39e8abf0bde4afa046c1a71c72069c04640438086086a13ece8722d63a6a0d3c1a705b609f421983451c6d10ce191842f0b620b3410a8433049647fc80486d709b23672219c323235a38ba191c0011c750b6e0d3802704fa0b3464f803301c24bdc36683dd1ee61cd408888fb11390b363628dec84fb10cc0d3c2db034e0b34712832325da09f472f43238b720c8c6fd87f71cbd0c8e2158045089e12ec19180db22010c8e0948113064609746fd42cd859a36020d3c2cd034e111465341a7834e321a222c11307bb007c5f143239e8a01ea166c2cd05b60c8c71280a1041a4bb42dc80430fc2092c7248e5f023201ec21c86d6808716e4106842f1d9e11a4021804101de2f7a191c2db059a0284712802b0b72086c2028dfb1cd613548ce88991ef61b5c0f585210e7a15ac8f08e5e843716e4217821b09fa0f743ce42db800239ba166c1a7194d0a0620a87430ea2122a13ec24b0e31069e070854a804b0484133402185b63fe44014001804a000403f8d7b0041009603f80210002009413e4001800239b20a4c2970236069a08ac59d113d02162dd88ce804b00940428001196d009622b802501c211140a4408d80fe1e12042c0850119030637d92b4810b0004976845700fe02140608e6c810b115c03f80830646398a000c457088a0a04484824b00060004042408d811a115c03f885d018237ea046c45700fe020c3c282cd1bf500960128457003e01fc04680831212372a012c02508ae01fc046875a804b115c03f8025011a020c6e58c8d0b3a4bb408a8dc289471f043dd844d0f7d115e03f8020886701fc041441f80fe020c71c418f8c6e19342fe85fb0f3103ee2178468818b209c6c0408d80fe008422b807f004203ec0c7808d018a09f613e8e3881f7063c03f80fb00410f0e2e781e0831f059403f818e85fb1da417e4065848a01921b6c4090e190cae0728584863f0db421942ed805a1e4213dc1170bcd03a618680e884eb3c442c3424d853e0932127c29f109d07a621e87d883af0c0c0eb4139823a04e2046c0fb010638dc041808d193d03ee71284450f0a157407d8ca6831f008422b802502c20084012857b031e4b9404193bb1c5e1c142b1418f831e38943c28e6b09461c220c7d2ed1c4904fe09f841e82c3085492d414985021792057c11d031d014626485c10fc500ee215804511fd0096012805100422174195803a80a3009401080510106371201dc4571b410096057879f004a00ec0108ded120e38940c582ed1c7900ee01d80af88ae008201dc03b121a008201dc021007638dc0b08dec807737ac9728274804b1e7c057814903d200846bd827b088a0c7c012824f03c200ea18fcc95003e139a0f4c27b085e018c41b4149815e1e7c0f181490042241c6f64149898a10bc7cf802b01d607a40a484b507860642176c0271bda38e412e9362815f1e7c17680af00420c7c6bd824f04f6111447781e1195502be01092e51216093c05790f50d6a3a12057d10511de1b5c0578e609217382c7778e0485db1e7c48582ed121b37b47128e37219a327a176ccfb19c233cc1768c7a921737b47128e3721361ccc39e925f25ca38ba483d0bf193d0c7e6f68c99003e0c7a3cfc79f0041240e26490708f3f1e7c28b80c11bf64fdc85f8ca68f4b1dc465387091cda3cdc16d479f8ee21e1404482cd1cd51e26031879e8f0b020c73647719c1a02246fd47099cbe022474346eb9ce2022475445eb8d7a17ac35f462f91464a4c45245e18dca1cfc81b441fa3a612d406891228723099c8c7432b8a2e03046d2403b993a2ca4596803b1959014620f8391004a01445e08bbd1bc600ec6db4051883e0e44012832b21ea36e412e805086572eac5d38dcb007636ca13ac2751c7e390c7138f611c6109d619582748b0f1e2496580b8872336841c88dac89cf2f645ea8deb0076380218fd02d063d0ed632d87c48657097426f92b500a21dc4711873d24bd09d671484e71c6502062d2855d04aa3c72028c59d00521782010ccc30042349c0288cf704f6343c13a8c7f0102348c82f86eb0dce1e0c3a08df9208213e49278d1a84eb00cc19540818b4209ec2ae84450102)) (q (ReplayFast.packedGroup 6 0x35c0998cd5015637240278070815700240998cd501ae36cc11e8149191a00cc0554149801204cc66a80d71b6609c46e580710b5210ac927886d0b1620da099c0d7001205240a68132809f16c4282804f0f4505366da8dd91bae053425b8087088637520a6cdb521aa373a0a4c0091b6a0d446ec41338012335a094c00d19ad035e03f80091b8a020c66b40719b66372c2fc8dc2808b234c2c8403b85a60b5c1458340802338ec86a8e8880130044004803b008a00040a440458012042201dc0110002002406b803b021208f472c83d5005604947ff829f00fe01ec36f86dd0e2a1be40998d91030604a42158045050205ac0b4826901b601c43824133800206046c84109800234a201dc0d70012004400081331a521b0475380011a5208f403d86df0dba1c2c37c810907aa05640938153029a05c47a584bb1d123e7c6278765007505662b392be8267035c0048011000234a411e86c1021200040b7807b0dba1be40998fc28213000472c40d78012004406b800102b1035e06b810900120044000802b02b6060e69481a71b221c64744415b8856424206bc0090022000406b81599a52052665c81a71009035e08480090022000406b8d9102521fb47538d29034e39bc21787811d45035e06b80e70292044406d81090012004414f800100fe049c14d81590782056c2608ea71a52069c7558e6f0f023d2c9ba80851d45056e09382db04e220e441a83db034105260848009000205246c881831a510526084800900220a7c000807f053634a46c881130489035e00080090212035c03f815b00220a7c03f829704e21faa084c109269200240a480108213048404c8009002200040dd874b02120cf40938ea7230232e2099c1331d3906ee073809902424724015807f261a0024008829f03762ad414b87550fe6407c18d826320a201bc22482a083770024008930502930a7c03f82710291069e75382571a51068626184ab0ec23a5a0b7c4bf1d39035e09481331b2d0026008829f00fe002406b816f0802199426181a109e612d20d0c29f0802130c33285b50d5e215c8468fb307f60c0c19383330d6e20a414f87f1049a09a41b8416f8022002406b816f007b16d4261844f007a05ce2da86650986423425a8fb701aa41a20b7c7a1053e085a0b3c5b5098600f422740fd898232ea06bc011001203f4729829f04be035c4028d2281fb035c00880e1001212fc099883d22261b9437486d90df205cc1ea8e572076340206bc0fd0012004414f824d04d2035c0b38c81197a32a43628c9a82cf0a7c03f81330fd23f9440e83d51945035e00480d71cae0044126816681af0044004824d01ae05bc7298d230232382473484e50d5105be25f81330bba069c8b58e4e81af00ac0088009049a493c3b091ad01ae38246918e6921ea3a6206bd1ad097e04cc06b819502de06840d3c11900f61bdc3fd41a199d2343c8838d2482df39246828df321ea395207ec0fd0012395c008824f02cf3a6c6938e6d097e04cc3fd86f723fd03f6008800901fa05bc0b3819798fe17e4658416f8496095463e4167802203f40178009053e01fc1388265102e212c7a482930fd2485c1df87b502ce207207ec01101fa04440cb91ad02dd065e11f8433096e01ec22186df1cd218e474c40fd8012004414f826504e208fc03f80fd05ce0b8c1868309061606ec356896e81fb0024008829f04ca14d411f802f00fe178c07e91ad085e08541b4875520964ba48f6416f8bba17e425b84431d0503f607e85dd068a065a07ec42b05be3ffc48e40878b62021a01ec5b50cca130c4668590801716d410d400980220024005803d196e349c1d483dc807b03f401e8257085a009c3c086db1ed244346448cb511a244442d88cb31962021e214850520fe2ce4227403d98fe332488681290d963b247de400b853e01fc043803d001632dc7368e870046069c13e400b801607f4687400b80161b1412b88051eaa331c64c4087810e3a8465b8d271cda43d40198e0d198e2b82043c08701fb343c07e8ca6810f002c12b842d0f021b6c6b78cb4807b02642d88429069205bc81f400b98fe008c88682510d9a33a439a908726090026008800b1a4e39b40048ea1235a43547434009804e43d47068271047a43447aa86df0dae116c3858ec9260a363c09480091d9a021a005c01103420f2c0058257088a00440d083cb001603e4094803c81f343546c4403d885a1b5c76486df0e16095c8b6821d1b11002e6878cc91a3604a421f803d1d221b9437386e90e0e1cd43a086f9082a08fc005907b22c203e4001913908190da62ee825706d20f94222cd810e32397a1f2c8d122d636221b4cd8b02520da21e5d1ad0342004421983e5235a0f2a1f2c257053e01fc6c091db0dbe1b5c38580090bfe457a1e5c257085a1e0436f86d71b1a1c2c10ec00922c10686008829f00fe0264090930d23920f2c08487f30eaa05341f28445085e16c43ff901f063608743fe850726a206843148554888b0a7c08d84331f7607f2219cd0f06a234921f2d24f0856185421143cb824202648e4930d05be177455f812703a60da67348e831a2e10b21a2c7811cd245ac72f4197832e3a6216fc02b249e1d8430a850b05be1d5418d4281923613cc47b424584e21f3210bc265049e2072107c4c11fe907f62fc8e5e832f45ac742416f9e92) (ReplayFast.packedGroup 6 0x74c654403b8052343a019c3ed04c2039401d4029805200cc020804d00e601d404e80d70002069405f88c10e761d1c0fb81ed208a19a4743845f087e133c20b409d80520104026807300ea00240118257246e3d548308f730dbe1b5c36d845d08be11e426d80e301be1c2c39e8f69241647cc0f68c2d232a36241a18f0280eb01d404e40d781ae1b346848e0c813b02fc39d866909b223040f581f7203a3a8203ac009098a01fc041802304ae48dc04e8f5520c23dcc36d845b09b2036c7b491f303d64074909807124fa214a039c04d00fe00a402080831c7201cc03f808327fe002426280230e761d1c8228e2f087e1d8c36592d880e701fc0418e3900fe020c9ff873b1dfa021c71b404d80520104026807300ea08f40a4407580461b1412b92371eaa3dcc36b84790e7a482c7028023246e095c7aa8f7308f21b5c39e920b1d92036c22d80091d0600bc81e8f5f01f101ce03f80831c724ffc3a38e2f258638d2026c07f00520104041802300a6013403980d70d9a47cc03a902c81af1b640838fa2813b014c362836704ae382c0a6906080e701cc86b880f1d3501ce011800906ce095c91b8f5520c23dcc36b86db08b6136406d8ec91ed247cc0f5901d1d3200bc7af903d1b19013603f80290082020c029804d00e637bc86680751c8501ce026807f01060b32026c07f0106107c0f193ff0e763bf43348e371c6a2fdc26c85b108521e8c2828443203a092c45d804d0aa2078410985cd039a09ac8058624808300a40398041013a035c09a8d2681af349c00484c500460d9c68d80d71a4a16c43b186cb0e6647cc827840d081e07ac06d8d2b08b6121424184d90b5603a204ec029008201cc0818251013a33a2081cd1f1a5e4b0c3a386ed101d027602080730052008c0048d231a3615bc3fc802f01b6332404e849481d340ac57f409d8e6603a4764880e808333dc04e80090082131403980290b72040a09ec3f90b5e14ec419410380460f8468d840f087e1ccc39a873d0fde178204ecd2719ee002402084c503c601cc01480530b720564227813f08620274329884d1a0a3324124833f1a56190c54b8a9113fe1a6c3508a9914fe14ec15e409d87f205ca020c0730052349c0208ce91a363d84691404183c6010467b85b1004600245af8d1b1a464b0c2b0873f06da1cd40178491081a332422d811d0272027404c906b19d60a1c17e404183c6014c218804119ea47ac67d81f92415010600485b927f6349477e84dd027a0102039cd2700e600a4081813584a233a2081c073005200240818135026633da09ac0231572103c39c86c702ce33a46928d2b03e606b2081c0730052014c0048103026601d62148075023622ea081c0730052008c55c840f0e761b540198ce91de63492039cd27005201cc043842920fe118c00485b107ce0d242828ced1a4604e42218cc9207a124409a86e90eba129c2c84073805201cc1b38d2480e700a4004810319ee16e40b38d251dfa1374039813d8e721b1c09e40739dfa1ce43bb807282b313142dc8f9f07da09849fe803a820733dc00481e3004600cc2dc8d251dfa137402087390e7608dc36386d5020604f669582490b4e186468283810a65040e2dc83e309920fe43e48103247a07ac10581ff2356163c02c851f01b64bf40c840419dfa1ce43bb804100e71dd469540419dfa1ccc76484dd001216e4011803309920104691844300120fe491e87931dfa1ccc76484dd004600cc2038561262e4eac664863d0d761afc330927d00e607fc09c407385aa1f4c1359401023d0106691800907f2110c02086bf0c7a4092020c0090bea151427b82d51e9a0642014c041005232dc09e8073008200a400480890d8a325c86a8c90827b0104014813d196d053626c8074827b01cc020802902b1046e2e6908080eb10a41a485050b62407476e855080e7010463f80298012046c0148153027a030c039800903c601d471c413d80fe020c71c8e0d21ea3a82039c107029100a608d8153005216c42178073027a095c36283251c0904f6004808910d213946f640738236054c01480090b62018c2c98501085e113c27a81dd0c0201cc96d40299926002404480270cd21cec3709237027a37b40148e36827b00240448f928237349c004814d0236030c219411b829a04f4217829f02364f6a09ec00925ca04f20adc0630b25053600492e511f21ccc39e8cf70b72018c2c984f923c2346a03ac5b900e904f647c87330e7a33a468d80290949010609e8cb7027a01040a6819702b3053412b87810012022403f804f196905360048089193d04f609e8040829347fc36b873d0f59030e2d880c2827b05240a9800900fe020c0a6813d15da38e485b8e8682a74b94004414980120584004808925ca03ac0a6813d0a0609940a984c500160bb41b8845b108204440a44153801202247c990d510aa387a020c0411a4d03ee0c5800a8083010463f800901d633dc07d8432829b03ac017812301ca0bd43ee8dc10172175c00a8ab50bfa09bc1ef83c70b89052629a818c8083002402088a0826716e4214808727f62e8a020c29f03c616e49fb820d21d6408c099902900821e2203ac42f00e904ce30a85c70ba618441f78b6680e3008c09182f504b215fc22d80db05810026004800100e2376a06bc5b51ce502ae00f903b03ee2032038c00900fe))) (q (q (ReplayFast.packedGroup 6 0x19c40ab81e883ff2254439844d114d07f62dc82d483f7341c63e8e571a16340c2978d0083f30c4404841f3a33619dc0f4c3cd01250786025888083bb212414e881483a7007465c41cf87ae3bf20dfc43b00c906ee2e69386835b048405c41a19586120c464419b862e26ea01dc23f0075065e2db828d208e024c58e8047029e0e4a03dc25700f61b7c385915f032a1ddc9ab924709b220620c6c4c10b561fd2000c00110a1062e000837c8313000469f41838002352a0c0c001198505ce0008b8482df00046a64169800235520b1c001190505860008d5882b700046af4159800235720a9c0011a8505360008d56829300046a2413f8002353a09ec001170d04de0008b80826b00045c14133845a119c13d410985f21f4a081c813055620b207dc47908ee1f0a05fc015001e02d2050c28d1f29007600e80fb020638e40008d4b1c4a492413580a1085e10ac71b80bf1c5d02860008d4b17ee02849f74103800203ec0338d4f1986073c07dccb7003a327c07ccca7001a31fa06bc5c1009637d43cd81d70852486c06a846f25fa1dbc10385cd0bb6187c16b86b91196098432a40c5889a2b0200ec0d701f2031407d803f003a00b414f857b24923ebc6fa826b06f20a54035856b03be424c0e484d90206402473583471cbd040e82e8d0e81f7000400e802d0b4203ec6ac81030ee64f9c6a74103800209cc388877b056a07a40f5856b1aa903ee21782730af60a7c958401d8206007407d803f053e15ec9248df5052a0794927840511b6329427d84d5112d007601f85a10aba0a7c2bd9249085e0de49eb826b00de0074131882b0b7604246748e051c2200a416487cf087a1a042c4410988aa058c8824103800216842ae8d451986441436f8777268a353a07dce0b268e39aa07cc0d7018a03e475080fb0472383207dc0f5249209ac6258e6d1d42312401691d908563a1c5b591ff1a4d03e60008d5b01ae3ebc70687971a4d03d60008d5a81d3065444540d798fe035c2d08cb681cb10a49eb40d7996e035c64c82fb2339038e2dd861f0ab5035e65b80c501ae1b7c3bb89f71db217b438587830e2a1b5c0d2855d165e2ccc13987cf0e9246bc15a83210332066c1d7862d06ba329c26e81fb0e021c0c3b387230d921d5c94784930c8e3584340846c81af10b465340c5847a0e82055cf1b0155030626181be813b157404e40b7816e02e404b8bd2817f24044de40ab89ba15c204ec59f162d01fe2ae859d077101a6294850d00d101d612e84df018201f2038c49106d9018e9228235197d01060709208807b0bd401dc2730b421ddc38a870b1db20ad477384d90849000e0fb803b00062a7201dc2730b4a07dc15a8a9d0e26001c7b5402197d62fbc9674011a28632d2004c6490cc50006020803d000200840088e6f00420004004803b1d4d002600080211d4e18f403f80010042002404180270d8a38ec2168257259a1b7c36d8f5520123a8c3968f691972383c22d84d90852413c8f9802f01b6120c0f58f5f00e2484c3298e59264a1ac417484c907062b0a01ec07500420004753804102a600ea008c075004200047538041002200ee0048089004e0084000809d085a095c36286d70db63d54707873d1ed23a2401e8161087e4b6465c4011802200ec02080090112009c010800125ca018c3628e3b085a095c96690090db63d5475184d91ed2116c65c8e0f0b7647cc82781eb01b6120c2428ac524250276004808900420c8a01dc0110076010403a802100023a9c03f80010042020c013809d015610b412b86d70db63d5439e8f69197210d474440ab80fe000401080831c750276227842f0042000401e403b8022010401d807580020084737403b80420004753803b00fe020c0318021000232e471d82571eaa40247b98483158e15b4561406380fe00040108083085200f671d92cd1d4500ee215844e802300f40108001008200ec73780210002004201dc001004201fc01d40418042042201ec009098a0004010807f0012010422684c9007a054c69480631c5639b473b8caf04ae110c1e14063800200846268ea7197238ec6288e9d1d56095c22190611ee621c40c48f5503c2138c26d80e301be18fc09b845d04b5010601e80090992111c00080211d4e0084000886d1c7616ac755403d8002008403f8d290077020c7374033a1ba18aa014c56104963e32010c0291cda00a401d802100fe00cc027807480670084031803b0052329c71280ab1cd500860148e6d00120104031803b0052008409985b9098a0a7c0f18ca70e121e9421c81590dae182c7d140218012010401e85b9098a3e7c031803b0052002414f81e3194e1bac73585a70c3200843178dfb00661eaa01ec5b9098a113c1fc813d01ea00f2031c0291cda018c004803b00524b9403a4063807601fc3c28009008213142dc844f0856030c0ad84f900c603ec01d80290e1247843a286c71cd61bac2d386190a6214b40f584d505aa0a0c16882ed1dee1eac58c407583fa3892020c0410052002472f8e6920821fe43a38d810dda406c8b640738862113a020c03b0052002403f8041009b04cc02740419cd601cc0a9804d00e6054c02080ab1c4901060208c9c809b32b473a804d1c5101ce73585b902a639b48fa8ca70042002414f81e30ee239a401780331096392409c80c4809b07dc00f86e28083) (ReplayFast.packedGroup 6 0x55c1038557088e042a01ec777007a0e146de40c3822e021e00982470185020e0418dd51a46004c61f80871c6a3a6c12b80c71d3213748308011099a3b8c70440c78026031c7688010818f004c0438e351d36095c61f8c3d1c420c148d9906104a2136470481cd05e600bc1229000810f022474d40838002335c00980011bb2020c008900f00260004924826b1f4a2ee40aa93691b51020e0098dd9001a36d412892dd04ae4b346d486db20123d546eb8f6909b2116c041812505ea021c11a8dce810f430c31992008107004c0298dd91b6a4b346eb82572012136496e86db0e6e3da436b8ec50dbe1c2c1288da9004e358c04190df025a04cc6de4083805e099412c82f5042606bc06380b8809b223497a404384ae06c2009c083027e05840098011008605340c080f5028e060c2038135027a04dc0b98257207641847aa86d70db61b1426d84e308b6117439e8f6902924b0c0178169009a05642ae856522821d7c0c48099260a4aac0b7813901ba054a026c7a3009a00c497b8152808704fc07a80130022051c0c1808302c2050c0438043007205a2021c00102a6074c97b40138106058407a8135027e014c015842f02ea16c48d68181008605a40c1825703423d5436290090dae052426c873d042a156c2aa84f908260534101847908ea094c07780850025094e6f888c709864372101c42f083200c47674083840604fc0c08083030508ce21580108407060407a92cd027d074e36686d9207606020d0c42d030504be02988bc81bb168412b801f246e1b7c38a811d0dba1be41ea825302323f840fa82790d8604bc06e816a831f17cc3134175803a05620b3c6cd1f99058e89d92f68287050c07a8181001a04fa0a1c18301ea05640c0801120761b7c36d8f690e16007c00081530cd63fb208ec27703da0ad207ec12307da098417a837f216601440c740118022058a07ccdf5237a0242066c14309d604ec08e86571c41004663f8167019a03e464f8cb71966074c2b08ca704de068436f86d70eee4d540088c9901fa4c146449013046a32c207ec0f902ce2cc459a81d3196e327c65381a10dbe1ddc0088c7f04de4d5464c820d191e080c36e86f9019a32cc18e8ca307aa03f418082f30fe2036c25f817481fb03e40b38b31166a074c65b8c9f194e068436f8777002231fc13793551932083464786d71d8a03346598ca3261e32241ea8265040600bc38584070ac203f4798823326b632c421d871d20964cd475e83bd1412127c4b842339e620c6c28d804704d64e0c7be420d840600bc12291b31c42099481c821305e64e820d0cc7f194e03f48ff418d8cb6237a01ec02f0079059e63f845b194e3d5407ec0f904961f92066cc7f196e092c0b1823302ce03f465381a11eaa116c1068cb7085a1b7437c86df0e2a1b140008c8f085232dc0e98c990b62063465d84c30cca09ec102908d019a46ec07983310d7909ee06884b0831b0634910801510f108ce65381a1041a32dc21686df0e5a49043be833d03a6328c10b87db197508360008c8f022208cc7f98162834303e464f40fd82ce021407c8c9f02ce32dc0e985b1197616ac0008c8f01fa2b0c65391ff0dbe1c540008c8f196e03e464f85ab07b63d5480486c514263f3c15c845b09b23264200839503d609620b3ccb5194e1e0465b404580e6113c99e84310122023c022858f095d01ce26185b502ce01ca07cc0f9196d056e01280be81af16fc227932724ba1e6c90d80d70a46176c0f94147801a0602085c1511dae3af408541438276024c84f83c50a6d030e013807d045a1b7c36b826b0e163b14106404f88ca1ef2000c14701ea00040a3815b0306030c0ac8665030204fc12b804f027a04d426384b524ee4234277814325fa0fdc419861f0f0205820adc1470302022409f40c3828e00040c0801d003e1574027813d026a131c12b85a1207604fc36f86d70db63c743bb873d1ed205848a885730292136493b80c302b605a47aa8ac308b6120c23a81a100aa2af422c80cd207200c456881e50cbd056e861902124a1030e00e801f08523d5480a8168809f051c00081810b7616d42e0816101ea05640c18257003a4fe409f400184f6051c07a8561049604fc01380890306000480c816080030a040a3815b01ea09ec09f8089030616ac013824b0ac21314061903b00521b7c36d80010eee4d5439b85730292136413e8169009e056414b82730f9e1a6452a427d804e430c13e840c8503051c0ad80f504f604fc04481830b56009c125856120f20eb480b814902c21364061842902d200a47aa90c3000209f622d81eb0fa909ee0a3818084df009c00f8ca68187051c0b1801d0186056212ed3f90039051e8b884c5246209bc12e8147096a12cc83481e884e340b43b6426f828e131c9dc826f2462427c8b88fd9246a49dc81c426f898e391a12fc32f12fe0dca12ed1910092012c0078015028e4ccc12e84c5236612cc2388191276e02ea12ec4c52322011c025814711b1096e2ef809b11f909562f9864c849f137c2708e8080bb470402e86da849b012c3cd921b1bea03543274245a3663884807823987d6048c81c82290992064a11ac04b0f4508a61f5812320720bc411480b9017e237404892052515045627d8114843b1df41e48ed6843712f43bf415782ae4caa10bc1510fcd0836932827a83d3)) (q (ReplayFast.packedGroup 6 0x486c9368ced08de035c395404f8026013c06d804d001e170433c80c10296053c0338011025205947c080f307ea0ce416b82d5215e08dc13584bb0116346c6918465258605643a18751091234a468785e925861d1c36a873f0e6a1c1c304843b00721024011845d00b2349c5ac825d254e1574247822f0f2a103c26886c88117022c0ad8e5e8117004c09480c100ce004404589f31cd104a609480128117004c03380110182022c4f98129a18e04a2045c00d1d35013e060804f1a463a6c0068e68809f004c0338011001e022c094804f13e6051c0adc00d1d0d051e4f98e5e809f004c060800f011604a4033801101c211cc0278d1a825337140948dd88117004c09d8902809b004c00785c10296053c0eb8067208e0a343b4804d0ede065c2d9814905a647544bf815a801f0a7c0f180130182003c14680930276022c2dc876924ba052c0a781d70636074410382cf0996051c133408b8026411c2dc808a801f004c007814f018205cc23981690b7e19d40ba8161218e376c0628dce82c3004c25e80670022059407084cb02c218640ac8c050cb63a220b0c165097a05846328e8e82c3004c2398067002209fc0b041758026003c2df81d702e6144c0b480c100ce00440ba84cb1baa03842608e991d063a7430c84fb15f623820bac013001e16fc0b980c10b3604ec049826b1d36348c74c8e831d3a092c6e841738026003c2df80c10296075c0b941698026003c2df80c10296075c0b4817382ea11bc0b941758026177c287844924d905ce0098449243505a600980c11d3e003c2df81d70a2611cc755817302ea05940b441759a42004c74f8ddd027634ec69b809304d6102a0b9c0130182019c008817302de37720b9ce9f13e63a2a0b4cd211a6e337c23284fb1576113457440c58cb61194062827e82c33abc69a8de513e63a3a0acc039037d003e00780c1029e19d40ac80130182052c033816f099603cc19c83310ab104fe070813f1a3e05a469c413f81c227cc1da8e9280cb37847468eb301c21f1480887c10d9615f449e400f80260564060814f0cea003c033801102c201940b784cb244638b42398e9b0cb609fc47380e11ba5019600980c102b201940a78675027d058600980c102b201940a78675001e05cc09fd0c70026019c00884cb027e0384260816111ce1a0c34588e50666230a09fc13f19b905ce00980c10b3e05bc2658e2d111e1f04239847d110d05be863801282c3059407084c10996238a0accea9023f39c40068d2a80cb004c0a7804d0296075c18d8065185231d40068b7280cb004c0a581d70182053c33a804d063610dc0328159239a04ec00a811e82b3185c567818b17762f2c2cf835680cb01940a5c013008e052c04740658026053c02681d7086e0c6c00986110c2e053c060867500ce004407084c102b2019462e8c19001a2d8a032c013264e185c32d8c39007210ec23281c500c9056647888d711e61a3c90288f4809b0a7c0f1400f853e078c00780130182023c01290c70995003e009800f02de04ec0a5814f0182075c03384cb089e10c4993831b0682004c7fb8653018204ec265844f00ce10c49938025029e19d40eb809905e600bc30187f1017a13c47be8f1f020a0b5c7e081b71d3e396c4d1836f097e379a007c0130276019c0088159001e3a946ee8e11009a39c20acc01302760304045c4cb004b004c99e844e801f004c007809902de04ec0a5814f018219d40eb806709961304227840508624c9c142831b0036009408281210162194c133808b1e2a3c5c16b408b84ce156430383650b020cbc0ee905b02e614ac1af402584ea15641f483ff198202e2007c0130276003c048826b02f20582007c013013205bc09d814b029e030433a81d700ce003c025808b0a2640bc0ac831b004a33aa0b9ce0b0482416a0b7c0130296019c0eb80c10276428c00984cb1612113c2878431267a109a0acc159179905a6232818c82c3375c6e28da90aea376a0acc18b17762f2c2d18bc2829f004c144814f0125055600f807d0dae1b7439e86f925861b3c6e7410f8182043a0a9c4d519263024706414d944a05341278e1a829b324c26f8e028293004c14681fc828f004c0eb828d208e16e40a182d5001e005c22791f1076d050e009828d0b72164a09fcdcd001a37a209ec0c1018e043a09cc485111104de2268137249611d443f413788ee11ec43b413599f221f2099c475116104b63e087b905621eca087cf3b0025031e00980c102a2031c55f810b8a06126c20e40c7802603d4063821701820004920840104ca0f6440e40f59152004a063c01301ea0a440a880c701a2043c920834d0bb645c47d340c7802603040a88001174212e4223877d1fe60e24063881e81eb004c0a88092818f150412585528183004c06e80470092012c007801500ce05447d081a90002055c0498721051a03042df820701ea031c2ab86510d661ea413391bb0bee1fc2060c01302a2024c14680dd002a043c023804b267a03041e493bf00260374023804b02a2024c146810b1f4e177c99e85cd09da00545a9810f02ae0d341c3838d1e0e08743388621089621ac7e08ea48217004c0a88ba10972130c0f440f5802605447d080dd0092011c0d481570636012c06381d1040e16fc16b83330ca103769858012818f004c0a88fa10352000400a80470b7e) (ReplayFast.packedGroup 6 0x552045c01303ae0a3402c85b901261da489b809a810f004c027800f00ce0044043808b1bb2363c1d4921d01c213040a386db024e3da43cd92011d0d02860708a068117004c043808b06060c1c182806700220a7c0e1804f001e37646c78ea9243a1dbc36f86db0e163da47e692f703d6001c16a82d7029209ac11b91251d4d021e009830106060c1c14f81c3009e003c6c78239010d022e009804f0116170418080a106060c1c14f81c3001e08a4043ce5715da021a050c00f1b1d022e00985bf0b82166c0338011001e022c6b18d9f1b320384260861909460ce4926408b809e003c04583d3010e395a045cdd9002616fc2e080670022013c089921d01c2442c36d84d91ed20bbc97b814d006213040478127028d0146009800f00ce00447568d9501162244028409b8b72056a028d21d009f349c009804f011a01442df85c100b2000400780670022158404d8d191a7a333c6988d37080e4f4c77e409b8136013c02c856104d6023402885bf0002003c0558d131996101c05040ab8026026c135804f00b2019c00880ab1a5202743bd87351dfa343a055c04f0002348a050cd35140a34b204dc013234a02aa046c89b0025018e11c826680a3004c027829f03c6075c02890a506320602028c04f00b200041f9805100c61324857861f0049018e0278001011a014468283f300b2003c329867500c60b5c1338f2b013634ac7e090dd242a150c6b5409b8026013c329804b00ce0164008933d03f6135c69285a70181018e009804b00ce013c02c801104320cdc99e815900c50146046809b0026003c79580a1011e024402783f300b20004028817b016200bc13382d7066e235407940518026003c79580a10122013c1f98059053e078c000802f04ce0b5c0288275065203ce329928d02610286027931d005e099a04dc013001e0234795808f060e0c140278059053e078c00081d7014213240bf817b1eb6111c329863b022a4c74133903501e6026c274411580260c1c02780590002075c0338ce703f60d84692832d0baa067a050c08d009e0fcc1838305014202ae009804f0ac2000400780670022332468d80711a450286009804f00b20a7c0f1800103ae38b405084270a1e172c2ec8fb9161207cc35d90390c421d3a050c0131c5a113c0278059053e078c00081d71efe106c237801b0b9a176c2ef81f309da068c7db83410c4215644d18d36811b004c0278307053e078c0eb823880c7030469b40598026411c14f81e30b7246cc3e3925d0002075c0a1811f0a22176402c8672809f004c0558063009e0a7c26981731f3e02348b88157040e075c3b782d504d60454050865d0636187c35e863502ea05e6687936919d105d600981d708a619547dc85cd0a2a3e62046c01302e645c414f80ab09a6055c031804f1f3e075c18d8067002205d466b80e1011905d600981d706360a342d982cf07fe05e2046cd2b098234a42cf88e306720cc404682990ab1013e009806301560a7c269817302ae45c400784c302ea013c13581811a1e34ac694859f26d233a47fb81251ffe194c682864312c90606009829f09a6075c5af831a809f004c14f84d302ae45c40eb8093009e05e45af913682f3004c04881d7001e0c1c10c82cf05aa049466080be82eb004c0ab917103ae003c1468769208e16cc027873119820fa409280be823f05d400941158026003c214824d1c5902ae6928013030205cc8b88115264e012c14f806309a640c48d2826b02f234a403380111a1e02ac08f864326d234147fb8ce88303004c0b99171022a4c9c025829f00c6134c81881791a52075c261876f1a4a343c009806700224fe405582370c7a0b5c19b86be822b34940098d1b03ae018c0b981790a26045469441798026075c033828d00e64974823856901260094318859482e7348c009800f092e05cc3cd816900960dd406a921b0852075c92e8ebf0a1e172c313829f09a6469499382251612111c3a74175851a16520b9cd1b002605cc248806710be00420b9c00f199105b6009800f0f1a02420adc013001e0a348238093008e0b2a031c01302da056c8d2826b057e0b0c00985b90b7e019c0088d291a4a343c2ae8efd01564fe412493690e7218f46828ce90e16018a0b6c0130b7216fc03380111a52346c692852f1a1d05a6182912a82c3004c2ae804b0cb6167c10d415b80260b148d241598cf6056456e868315b1056633e868f15b5053e21082a3029e1a643488aac829f0a8c557869f1631051e73e816c8253004c798851a80ff004c0338011023e01fc0068d290a5e346a03fce5f1cd201fc73740c18182346208cce49001a3412086ce551bae046469240f386820bcc2bf40d785e206b2060cd210a5e34f2045ceb326263a3202cc4c90049013e009806705d63e0416a404d809e013445b852711d1013e47688b90a3a23aa026c5190a4222d2007c013001e03040a5804d009e012c02c8429011633b479684268117004c027814b0182003c026805908524c9c2e0814f03ae1dbc045844711a9022e009804f009646940a580c1001e013402c808b084e075c993876f029e0c6c7f885d91612170416b8447002607cc2e085eb1f6e1aec1968339073e02e2045c0130296003c0eb93270ede030402c8429234a17040a7846f0bb607cc22388d51f6e1aec16b839f05b2043202cc01303ae)))) (q (q (q (ReplayFast.packedGroup 6 0x91c0f081b703b20564011805303c600043c5819f09b2103c39d86e1035a023458488dd0c1906b610f813f028e04947958358811b056401182f5248a02e411b811100fa02320cfc02f00c6072417a813e830701640cf81ad0002060a0d6c19f02b2101c09b843b258605cc0cb873f00264ec40a8419f826e056c0ac8023033e40446108111035a098a0cfc159004641f40c141819bee4a3404940b382b2382c77a818c816310a40e1408d811a067c059818127f2329400881db01610a2611a821c84170e9c1d282f5001d042e105800110960bcc0d440cda4ce40ea04bc0231f463d5436b86db0e7a3da496c4015802a025c133400d801a042a009c013001a0332106c013001a0832114c22900250936126801283f300340fc801283c300340f0801283d307a40094287801a0e5a022c0450025039600680e500250a16006872f002508e611c8012848b09140094283801a4002140d307002509fe239801283cf00340f3427d9156004a13cc00d10f6004a13bc00d05b909d600693d5002509c61bd801284df003437a42699c42004a133c3750025099600683d884c7003438b4261801a1aaa12ec00d0dfd094e00686a6849f00343574249801a1c12123c00d1f8d0906006838e846b14e4009422f801a0fc2113d1cd0025088e84f801284430034699421f801a387a10ec00d1f65086e0068e3c8433298c00940cb8196004a10bd26d0025082e6338012840f37d40094203a2e2004a0fed137002507ee90d801283e744f400941dd985e004a0edcffd00250766993801283af00348ef801283ab429400941d39e62004a0e8d33d0025073624e8012838f3e0c00941c5a34a004a0e1d243002506fe0069272837b46cc00941b78f36004a0d8d00f002506b67f9801283533e1400941a1801a170a04ac0950025067e0068cfc832f003471c418d801a390a0c5c00d1b7106260068e3e8307003471a4181801a33ca0bfc00d1c8905d60068d7482e700345fb416d801a38ea0adc00d1b6905660068e2482af00346dd4155801a0a520a8c00d1ae50536148801282930a3c0094147801a0fea0a2c00d0805050e00683fc8283003471b413f801a099209dc00d04d104de0068e2e826700341104131801a089a08fc00d043d00fe01f8012823300341114115801a37ba089c00d1bd903f60068da08127024c009408f811e004a048c091002503e60a8801281e704ec00940c58282004a060c145002502ce0068cfe8163003467a40ab801a334a046c00d19f5012e025801280ff40447024079938e17d427b807900fe02344e240a1814211d423c87be8143221424187bc813b04dc44288750902222204dc1232405023623c89c88117004c05f80b5273a023a044c0131e0e4bfc2894063802600340314087801a40b41388e4280f301e4459407f890611f44e14079826622ba039c00d19e1019e07c801280cb004c00681c9242a06743974063838e3f5c3974049802601240ec809080bf265c4ce8525133501660068cf6809f0c64189815c808f017c03e400f801a098a005c00b00e50036023800d00b2018c009829f03c6075c0468001009e022400780ed2149018e009829f001a078c0eb808d008e000402c804f0112003c852806700ca01e4031843127f601fc735400f8026003c0338011183230945ca81bd1075018e009800d0b7e023414f81e303ae0c1c031931c80f3004c032800d011a0a7c0f181d7264e3f9c11c807904ce16fc98e407980260034046806500f20a7c0f18fe707e6011c027808916ae4c9c0eb800f0472211c32982671e561f2c91d811906e61bcc059837080f3004c006829f03c63f9c1f9932700b2023400081d70b82132446a8239072101960098047009e00340448059011a0a7c0f1800103ae019c008801f001e00bc07e88470c1601f436b873d010e4294182820b05e6022c03284f10b8213249fd802500f210c2045c013053e078c0eb808d0002013c04480670022007c007884700fa1b5c39e8087214a0fcc19d86df0f0616fc30e861f05aa175c135809b1cd24b0c045409b802648ec716408b9cce027473240878026019c0088c19258620ea032c02f07e6082c19d8f0d04ea1e9c30140518cb60314243400d809e011c0068013009e011c0338011003e003c0e08dc500a249748d280771cde09ac36f86db0aba092c44140518026003c02781c100ce004400f8dc5225e397a023ce6d001e363c0098087053e070c023804b264e3f9c8b98dd91d3612fc009804f00ce028400840478026075c043829f0386011c8b8815718960c6a023cc4b00260a7c0e180870116075c00780ab05120c6c85280470196023c09380cf00a207cc46e82051d36075404d4051802601440eb829f0386021c05582890636011c04781270196429404580670022013c00f8065016212fc6ec40b1802612440338011212e3a1a028c01303ae0a7c0e1808701560a2418d8047011e049c06590a508e6022c03385c10b7e2bdc33a843100a102ae0098473053e070c043808b03ae003c03380910126049c7c28a6b02da02ac2e085bf15ee4cf4028c8c5097602c40288de08163004c14f81c3010e022c03380110922425c6e9813f1d2902ae009816d0122011c007809303b6019c5358127053e070c043808b0022013c00f82d300ca08dc04dc013009e003c03380110752) (ReplayFast.packedGroup 6 0x439c39f8735004a349c77a840d19d2116c106403d9a52348c5af8d270aba01c2001c1c300c2043c0468001008a4b7436d8f69047a3d54001844f10ce00f424180e51bad0236000804525ba1b6c7b486d70e7a08f40118f5500c2376c80a808d1b9d018624b80c7010500f60008045047a4b7436f87770b6216ec6ed8dd91bba454401e8da880070004022823d1eaa4b7436d8f690dae1cf424b80230106376c80a8dcf0852000c6eb4025804a04d40888b5b1eb2304a012c025007e00ac7c54025826a259c03082ff05ca0c3417082e703c600bc00d80bb1d72048c0c2844f004a04fc0d741e38402078c5ad8bdd00822ed2100c2ff061601b40f1800119da2d6c5ee81ef241211e4404413592ce0b846e080b9005e00ac06d813518922d6c3628bdc826b078c5a8920917ad0376024805280a3073c02880dd007e06340168207048e079206ec045026a158406e8d24826b3e8c36f92cd1d4600bc17a803a80a300040e780c502ea014410081351d123a7421d8096826b0114000827f0b42221c022804309b216847aa847508b621b444781350faa1324789420182ea0314000856116be348c68d807180e2004c66440518002031413f8175039e166c2dd8181040208246948d231a36014469542099f4621cc7aa886504123a242328e9c84131b6c7b486d70e7a008c80a8e8b0cb63a0a07ac1d10122081c12380f50d4a00b40f2c0eb00d503d6048828503ca03d2100c54d040103c601680f083ef10ec0fb42018a7e018a0fbc56122ce41d439f937081e303c40c441e78a9202720f0c24700dd076e0778189831201aa0e7c1cf0496073c11e8196839f073c69341d7807e03bc03341cf847e01620d7cfd50a8e46d20a0c3391d71033e18280cf0192422403581af04ed003618381b1007e00ac077808f00d6003409f83290282082418f41c9829606c418d41b9897e348a0dac23303f5019609e806481130ce419680ba80cb00040928fff036a01940dc81c9126224cc0ae80890016099466b40898466057468d8d25011224ec27d8d28839300fc1a5808e80cb070c0708001024a3ffc02c8d0507aa01920e1c00119ad06ee0708cd680e706ec0178072837702e405a85d70c020424039c13f00e61f2a0dcc001007e00ac103821d028e0cbc03541b599920cfc68241ad86623ae2032c0010f620a243e84063805e067c03181b500c9069e181830102a905d6016817502ba01ba0c6c03f0121062e01f802b011e0244098c06f0932004208fc5a104e608fc15b405380a604c2036c053023d0046036801080df01bc008406b80d60042078c0f10021039e073801081df03bc0084189842200420bfc201002105d610a801082bb10bc00840eb81d60042015c02b002100b60168010807f00fc008407b822201ea0abc30704710276226809c82830c0412f40b7a6f602da019c5430065046e097804480bb017402240038006011208cc1a702d904564f2804482173c2402240ff839e011200ac09900290206040804481fb1bf410f40e59ff6011206ed1770089035e3518622818b02c407240b38496079a055cee9008902a638f804480db00fc036406f807e01ba035c03f00d5021e0ec8c3680eb07dc022404d865e0512022c183009605640118053008a021c05480b301ae037407f842902321014062841b0216268c93e91bb0bee02e4026811101c2062c07e815700ea02aa085c0a90306035c059804b01ba03fc2148140811b02340db40ff849a113a06bc0b30152021c02281830096081c0e281b700a6031406a815d01ca0354237811b0bbe176c2e69233023246fc0a089a324fa46ec313833301ae02e410f8655069e04ec1b940c58306021c0f040b38306012c1138001010e01140ac8407018a03940bf80b3031a06240858174818b01140ac8517022a031407f41158a2e0114029822082174f3439940ff8152145c0438053008a046420289d50a2e0922054c18301ea021c13a8182810f01140078183008a012c3d18159080a06e42508159080a014c08c818d022a021c05440c59926098408a408d89560782022c183009601143d180e4808b042c0a580530306023402280ff088e07ec23781bb214606dc0ec81c503c60864062802f05e6070c9828f81050503fe0c181b7011a07640e281e3021608640a580c5033a014c02281b1009606b4017809905e64f8c0e18c791f020ce4333872901fe109c14190a32609070e0c181b7011a07640e281e3021608641798099005e05649a480b501760034088845b108201620d6c21b030606dc04681d9038a078c0858219029603140ce8053008a012c103802f01320bcc30181ad18f215648cf814e835b060c0db808d03b207140f1810b04320bcc04c802f269202d409f800d020a06b2085c0c5030602340ce8053008a06dc0258207038a07640f1826702d229ac06a8253019e108c1028427088e3c942c7810b043605142ac410b8e521adc12e8399050e2f42062c183011a06c40db804b040e07640f18227018a00bc122810b2072087c795813f001a06b41fb83731f7203fc9e89004835b087c3298362833b06740e24045838a01140cec58b01eb112410b4045809603740008045088e0932046c1830096081c0e281e3011a03d40ce408d8306012c10381c503c602340cec02f04f102360c181d7033a0c0c0258207038a)) (q (ReplayFast.packedGroup 6 0xfac11a802503aa0124111817d001e02e4195802f0c02175a009c241028609bc1638331002603ec0394089872a04fa030c04d002e0224030844b1cda005c0ac85ab002e00040128679114a0ab41ad85ad0c2209140c0406181ae01340448001004a19e403086130302091409f4089809a009433c80890c223b9418083030452194a044c04d0cf2022400081090896034a044c67900020424343404d81ae04fc02680d7011202fc07a8103021e01141ed820e821f000c6e24103808a16ac08183db0006372a081c8610d2a216c223885881eb19e41cf839d01ea3d9405c88dd04a903d633c808901ea034c225868681eb0e741cf8203004a184c31a81e90c9a06c433685fd0bf60c6c00780b9066a096205fc203004a19e401f818d011e081c08180bf0c2612b40c58449029e03d414c40bf8cf2040c0c68203004a02fc39380f58056043c00781db03e502fe33c8103005602fc41f80f51f81040e01580250c22040c08bc15d031503d601f8207031a11340f040bf805619e41cf839d017e03d4012810f088e062a087c5c70ba2193207ac0250cf215640d0815d1f3e062a05fc5f31eca175a044c0890cf2132c06980610be63d9486e8ee5073e0e2c18280b9017e099c1bb8460812700fc015801b03be0a12044c0150cf2132c0c08f3d021203d43a5820b001e0e6c017810f0ce6237405d80cb129a3ae404980890b1a053a087c3cf029a024a07ac03f031a081c07a4109a5062084049406180c2218c430867f10b5018603088ad0d322252030c6810d1a224a026c67901ae06fc0268061066208d412080b9021e175c05a86010212003a087c0d7005e003a081cf6706720cdc03540f58cf2132c0c092830ce616342e4844f01ea053a07dc8471a1d03d60ae862081af035c41880f5103a1a2c346882b021e209207ac0d7106203d433c80610666207c41686830d0a20ac226882481af035c4158449103d035e07d881d0d3a1a5c41680d7105d03ee07a822f105a207c34d8447104903d601286790002005c0ac80f51062184c79e8181037a09a48cf882f0b5a0fac1d1881d06520cb4349810281eb005c000865901f6209407a8689105639a42d8865b1cdd03ee07d882b021f113440f40fb8cfa1a0c345882f105a4a6c40e40f5904a20c4342868d0cfe20b440e8597105d03ae12b870e81cb0a140fc80df83be3df2064c03f080a06cc016806a818f032475c40b784d60712050cddb1baa0236058875881072f1c0c54061846a051202bc025040e4bf4047404d846a013202ac02b03c90146015806a806700747514017802e349c0e78017004e00cc62580011d3600947aa8fa320c2116c36b84d90e7a4b0c743804b036e0714103812700a2075413480c50092077c0cf811a80a3000474d8c4b0026363c2488197004a0c0c0ab8aed0dde07ac0f7808d1c1900ce6258025007e063400e8207044e09ac7538d8f036209a41168060804303ac0c9401782ca020c01e8083008a40ec36b873d0002008400b80490362020c0228257201213640318050804307749618c3e802f020c02282571eaa015c81d86db1ed2008c01280510042005c06d903900aa00c41034017805e0004214827f08b6028426480b7002e00c4019805501f604e205bc207011e05ec3d740578002020c022903b0db61cdc77e8e9918821b5c39e8257080e40247aa805704d607140498e8501e6430c21d91c31b1a07b498b841708a2157a02bc083008a095c80484db09c63d5481d86db0e6e3bf47b486df0e16008c2b0823122be001c0cc805700aa07d46238c4508ba037c00983431b19020e01f82270022057407a8027039e1584041815120323632041c03f044e03d400e818d04d600440ae823301ca043c0e78841208a1584075802b02ca020c0d88733040e045c05b9013018e393a087c16d1f623a8a07ac01102ba0634135805881cb00440ae818d04d6039402ccd251f620162072c01102ba00fc113802701ca03d40a883ad1b19039600e803f002203ac015806b0092081c0128c53023203940ea40f582ca063401f822700220574075802b00d6012422d823304d6081c04181cf016d039607880e4816f124401384070ac2030c05b901903ee04da05bce55188e048c05b4011805603ac00840e580a2116c0ae81530d52044401580eb00d602e40248329026501460008fa320c21b1436b8c931c121cf4010842925863812010c021008a47fc36d8f691eaa00040c3886d018a09fc432847924023a1c2d58e8a80433d5422d802100a20004062813f04fe079c40f4051808a47fc36d8f690dbe1c542cd8071004240b409f881f0d4a067407a4021808a47fc36d8f690dbe1c542cd807103d6418426c8f5508b600843ea902c80430d5402291ff0db63da436f87150b3601c40f781eb20c213647aa845b0b6216ec0728051008a418426d8001030247fc36d8f690dbe1c5403881ef0dae1ddc7aa845d08be101c09a810f1c1e07fc2b289f7097a008209ac0011c11043e0228e0f0aca196c01089f681cb048c12c8e0c818f009455a815703a9023681c939080e30ad47cb826b0062024201ec003007a335a030c1571cad00f601e8d250152349a01ec03d00c201c42488d27011a346c2148161030e34aa046cd1b016234a2038cd1b0096089c6644061807a031468e403d807a348c5af80390046) (ReplayFast.packedGroup 6 0x1c547b48070801300240088045025e00840098517000a00440048355008e0124036861f05e20cd403780a719dd01be0088009009201b419a80f7000900860048011008e16ec010804480d3011415582af102101361d580448043073c00783aa8023002402380110b76026c0ae861522f5004601f808f040e00ac0c68009008e00140b2802100220484034806b009a027a034c03f011e081c0c68049048e01a40994021831a0094178802100de0144024813280df00fc0478207031a424c026c94d03be002c1424011802200fc103802b031a002401283d10bae03bc010800f06a50086015803f1efa066c05040118056171c17b8011013204840a581d70169004617b80470c96172401f800907a20a0400783a28013004c17a81a506aa00140b28011001206ec01088430f76032c0a08eb910de0cd4026815e8043004c0028165002200240dd804505ea06941aa804707a2008428b85bb00de032c0a08eb9042601e40af88010562211203cc04510260ac4451406f8026145c3db812d02be153c3e14021800a059400880090376011c0e88091040e023c01093491a4a01d43d980dd048e01a600581688043074404780090d4a07640488045000a0044023802502ca126406381a70b6a002c0dc84470041002600883d1008e073c17a802f004a00140b2803f031a05d40ed806f0052081c11980a11a4a02ac0aa81f9048e024c0ef84c300d61f4c068809f014601e494384c3013a0024034818f251502ae01f808f040e06340238025000a05942da800b03e600544a680cf019201442bc8ef8814300fc10381c9001900a601f808f02ea0c5c55a8029050901be01f808f040e05d40c6802f004a04c40378ab5048e00a6982800b009d0046008818d04d600fc103802f03b605d40238005003a00a403dc03f011e06340e7802523fe1b7c38580330f02007401f8207004a05946258ea70316072400582331b1e0ea474d812b1d0d00ce1358c47015200cc0ca81b1045500a6012816502b230547368e6b1cde07242d485b5038201ec3ef4011800a011400f8029002239b4062903b2236397a014c2f5000a01140e791ff0db63da436f870b005e02840628fcd003e0f4403a82b1054a00a475040a9839e457c75040a18306008c00280e1039e47fc36f86db0e163da480892f700b63a1c00382a522bd011e0098d2b0026001404a80471ce20106009821b004a384487a8ea50082045a04dc025022d02560098c54808f004c0028265008e4c140e7845b01023d547384047800a011c041408d802639c2041c013010239c4009821b004e3aa47459237259a1b6c7528f69202205d2040c0131a55011e009800504ca0bd4017808d036a07ec04184290102011c68c80a91a750236009800504ca025410b808d046502560ec80250836062c009800504ca023617a802f010634ac023c013039e086c02386df1d5200ec7554083800a02c40e7808100ea059c00986d91a56011e009801f008d02060098ea48053095c2b0802900f6206a018cd0f01fe349a010c80b0562223a008c0451a1e39ac73682570b5202ac08580b71cbd003601f80df05090016009800d002e39c400683d1000a008401f808f02ee048c02a803f040e06341238001002208cc13f8055009200ac01f808f099200942da853d035203c419b825b0e9e0ecc35f4021801a001426483d10041001600684c90102005c0ac83d100620304002808303d601d415882ab1cd613240c980ed002e056401280010b76061c91e82a9105640e413481df001e42bc2a1819e810713240c980db003e016c0e790ca800b003400b8e6d001a000400b83d10992020c0408031024e0444091815920921b7c3bb86d71d8a39a46c08e490922449c080835d000a27dc737800d002e020408890490db63da40ac8123047a16d409f882b05623e5a018c083003e056404d8191011e08f407d80db00623dc403e408381e602ba040c00d002e343a006ccd71b8a02040ad823d23fe1b5c39e8003001a020c050823d23fe1b7c3bb86d70006101c1aa8dd90aba010c4fb84e309b6004c5d98bb71baa11042b292d10e39020e0ad8081047a47fc36d87371bae3bf46ec40819b8a02040ad8027010605746ec83ad1bad020e0128083007e023c0c68025011a02540168bb9026102560128ba503150236040818d04d615841214081804a2d140c58cd5031a056c0ae8cd926f2336a006c15b010202540068dbd011a371466b823d1bb6110404b8dcf00964b7436f870b047a02e411d8ee701d2358a05cd2dd0dbe1c2c7df8da8812b004c57c8ddc811b37140068081011a130c66b92dd0dae1cf411e8dd52586373c83080b11bae13746ec408d8006132a040c0810113004c6ee408187a200340408dbd19ae08f47d186db0e6e1b5c39e8dd91b8a043c77e8dd51bae02240468dda811308f47d186db0e6e3bf42038bb717661b7c3c187150eee1b8436b855d13ee168402184410aca1d4c31e8645023a136c24686bb0e9a19643b58583012e13fa040cdbd0b6a16ec6ec8dc51bb602046eb400d87a236f466b803f040e009400e8bb91b8a376c0618d630392052c01f81b100563df400681db1f72068a039c0730129014e187830100a501ce13581cf0565018600e816c8027073c009404d80ea201a009c06101ae19e411a8241009a005c0448013182a))) (q (q (ReplayFast.packedGroup 5 0x24687809d207639ac36f80b10e2a022c7374001801210440c18033000639a40008dc51d62343a001c0090822060c0018039005e01fc040402f801200cc2088183000600e4017807f1a4500be20880030012060c01e84c30046025c03280e120220bd436686d30da200bc39a86f9081a116c01d8d290cca09ec05e811100a6049c25a40978822000c0048183007201fe5ed903a807b00240c182510046041c67491ff0db63da403f4003802e00cc0018dd4806700cc20881830876028401e823d012d028683680338822060c00483bb1a1d00960128032800b00147e7409d800a03aa049c02502610246012818a8117001408f4087800a09f203cc0050f9d01de012871a80eb00941124073804a1c82009c013043501c601281fc80df009497e4069804a06a2030c00502e1017e002885880bb004c7554053800a05aa025c025063501260098e7e808f004c6f34021800a0ada00fc0050571006e0098e8a8033004c6d8401180262f32007c03d1a1d0026693801f1cda005c0048dd920221b3436c81cf23fd00267438009001e02c4750400f808a349c73681cf1f461b6c7b486df0e16005c75381631bb1002600280871a4e01140048ea70b4a073c08a400980263aa469380451cda43d400b8009181a0ea470681cf198e3d52004c0051a4e007c736804500ee1b7c38a8075002e442c26c805d001e073c159826b009601cc7ac845b01b6001401785b500ea011428b804b0cde0024425801100a609c44829213014a0812008c025005e4e7410280bb05e604a2004c61b273a00249a48204801f349c0228e131cd9002611e814706060cbc199832700be1fc40074005800a0594023800900220f44010804907aa00ac01f81730032006c00a800b00c1006600c801100560024026805100de01a405a406f802200640268051031a077c00281650012012401f808f040e00ac0128125020a052c0e9897f031202ec09d88dd13660daa036c019011601a630281ca809b00ac07381d68093002410f8047002200fc047802b031a00140b280490b6a04fc0728165092e019407c81cd047a401a024c011004a00241e880470a7a062c1198e57043e0084024800b047e394c13f813f105616a441184651ca1012600483d1008e14f472b821f0022008407e804d02760122026c011007e081c015818d00120094002816507a2076c0508247024a3ffc15d40499cae02cc41540218b7614f404d40118012001402283d5002207ac0228e57019a3412008c00502ca011c004804507aa0044034813f00990046022859b0b76395c0108e55047a01d400840219a0206ec07f8d068023011481d86df0db6) (ReplayFast.packedGroup 4 0x240138013039e005c00c8f4300fa1b7c385802d003a3a8c012800b02d100663c08010802739b40018001002200b400b8dd903b601ea005c0010006130c2da844f02ba002a008c01b0002343c693817902ea0162001c081011a008400180950081000e000808d002e004c008801901361e1c0014021811a005c0448001012a02441198082803f049c004401b84d6001a007c005040d0026002808e800f00040c64005800200fa001c047002e0122000c0050002349400780e10061000602280050002002404e8e850006001400486c50036008c00b809d2076095c6eb86df0db61b747aa900901c21c543858f690df2116c26c805b1fda07ac003801f010e0a9c054401f82220964086401b800a0024089809d1c1500160028003002e000468d81bb085206dc3dd81fb01aa06b402f4005808a0014062801e800b011400482570036000c00b80011b9e02c40028dda803f00240008d1b20761b6c7b486df0e16095c6168c2b000615847aa92f71f9a41842f8845d000e00d401b81f509b6457c8e2826d054e0ec41a187250ebe0364320928e800b00242ae85a10852085c28481fb0b7640ec02180d90dbe136431e8715003e00840f5826b01c6071c03783cf0782001435d401b80020024009801b010202c402e85a100f1000e0008e5f02b2)) (q (ReplayFast.packedGroup 3 0x73c008801b004e01f436f870b032e4d94089401782960022009c13d0011002e0b7800980060024000800b02ba061c042804f0135002e009800b002e39b2005c00b0026005c00ac01102b237ec0d58e6a8027004400d800b0026056430781c11cda37ec73581f11fdd004e008800b039e054c804400b80163054004800f000e001400080130016056400c85a9039e00b40498233003a07040ed8015062a05fc0a481df00e601ac03180d1013e02b494387d6802b00140078007000600240008057050a01c402580750b6a00540678051117e28a42bc847e803b000400480f100d205fc02a40199cd6002e00880070002) (q (ReplayFast.packedGroup 2 0x1744308800d005219542da824f0d710016008811100020024002802b1efa066c0048017000a0004005800f002600ac7be8099009a019c02891c700d9004600080111cda305404d80148023004400091c10db61b7439b86f90032006c2de8ef51896026c750401b8026002c00f8e091b5212fc0304019820e) (ReplayFast.packedGroup 0 0xf002e002400380010016000c002802d0132076c03980770b8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28463 : (runProg 6 (evenMask 217) (s28463,get4 s28463 0) p28463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4786 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5453,Z1018,Z1018⟩,⟨Z1656,(R (R Z6510 u46 46) u110 110),Z1656,Z1656⟩,⟨(R u121 Z2980 121),(R (R Z7528 u98 98) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4874 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),(R Z5664 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2235 44),(R Z6726 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3268,(R (R Z7767 u98 98) u118 118),Z3268,Z3268⟩⟩,⟨⟨(R Z642 u5 5),Z5073,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),Z5848,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2621,(R (R Z6982 u70 70) u98 98),Z2621,Z2621⟩,Z3508⟩,⟨⟨Z813,Z5233,Z813,Z813⟩,⟨Z1524,(R (R Z6145 u46 46) u110 110),Z1524,Z1524⟩,⟨Z2824,(R (R (R Z7356 u46 46) u98 98) u110 110),Z2824,Z2824⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4804 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,Z5479,Z1037,Z1037⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6560 u98 98) u118 118),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z3099 u108 108),(R Z7640 u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4895 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1202,Z5734,Z1202,Z1202⟩,⟨Z2401,(R Z6826 u118 118),Z2401,Z2401⟩,⟨Z3284,(R (R (R Z7837 u46 46) u110 110) u118 118),Z3284,Z3284⟩⟩,⟨⟨(R u74 Z703 74),Z5095,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1399 27),(R Z5954 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2654,(R Z7008 u70 70),Z2654,Z2654⟩,Z3579⟩,⟨⟨(R u65 Z872 65),Z5326,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1547,Z6286,Z1547,Z1547⟩,⟨Z2863,Z7399,Z2863,Z2863⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4827 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1100 21),Z5498,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1972 37),(R (R Z6657 u46 46) u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3167,(R Z7679 u118 118),Z3167,Z3167⟩⟩,⟨⟨(R u27 Z515 27),Z4963,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1232,(R Z5767 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2454 44),Z6883,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3317⟩,⟨⟨Z755,Z5137,Z755,Z755⟩,⟨(R u21 Z1456 21),(R Z6038 u70 70),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2686,Z7068,Z2686,Z2686⟩,Z3645⟩,⟨⟨Z929,(R Z5381 u36 36),Z929,Z929⟩,⟨(R u91 Z1585 91),Z6335,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2905 104),(R Z7441 u118 118),(R u104 Z2905 104),(R u104 Z2905 104)⟩,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R Z4857 u8 8) u72 72),Z176,Z176⟩,⟨Z1132,Z5580,Z1132,Z1132⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6689 u118 118),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z3239,(R Z7737 u98 98),Z3239,Z3239⟩⟩,⟨⟨(R u44 Z583 44),Z5037,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5793,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2557,(R Z6947 u70 70),Z2557,Z2557⟩,Z3380⟩,⟨⟨Z775,Z5184,Z775,Z775⟩,⟨Z1506,(R Z6082 u70 70),Z1506,Z1506⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7167 u118 118),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3763⟩,⟨⟨(R u91 Z977 91),Z5412,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,Z6386,Z1636,Z1636⟩,⟨(R u121 Z2943 121),(R Z7480 u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4765 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4791 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z5463,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6524 u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7552 u46 46) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4880 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1182,Z5675,Z1182,Z1182⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6773 u46 46) u110 110),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3272,(R (R Z7785 u46 46) u110 110),Z3272,Z3272⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5079,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5853,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2630,(R (R Z6989 u70 70) u118 118),Z2630,Z2630⟩,Z3521⟩,⟨⟨Z822,Z5305,Z822,Z822⟩,⟨Z1534,Z6150,Z1534,Z1534⟩,⟨Z2830,(R (R Z7364 u46 46) u110 110),Z2830,Z2830⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4808 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,Z5484,Z1041,Z1041⟩,⟨(R u104 Z1850 104),(R Z6568 u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z3103 u108 108),(R (R Z7649 u98 98) u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4901 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1210,Z5741,Z1210,Z1210⟩,⟨Z2414,(R Z6843 u98 98),Z2414,Z2414⟩,⟨Z3299,(R (R (R Z7841 u46 46) u110 110) u118 118),Z3299,Z3299⟩⟩,⟨⟨Z726,Z5100,Z726,Z726⟩,⟨(R u91 Z1422 91),(R Z5989 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2662,(R (R (R Z7025 u46 46) u70 70) u110 110),Z2662,Z2662⟩,Z3596⟩,⟨⟨Z898,Z5354,Z898,Z898⟩,⟨Z1551,(R Z6310 u98 98),Z1551,Z1551⟩,⟨Z2872,(R (R Z7405 u46 46) u110 110),Z2872,Z2872⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1104 21),Z5505,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 (R u102 Z2049 102) 104),(R (R (R Z6662 u46 46) u110 110) u118 118),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨Z3188,(R (R (R Z7691 u46 46) u98 98) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z544 91),(R Z5017 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1240,(R Z5774 u36 36),Z1240,Z1240⟩,⟨(R u104 Z2481 104),(R (R (R Z6926 u46 46) u70 70) u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3341⟩,⟨⟨Z760,(R Z5155 u36 36),Z760,Z760⟩,⟨Z1483,(R Z6048 u70 70),Z1483,Z1483⟩,⟨Z2690,(R Z7108 u98 98),Z2690,Z2690⟩,Z3661⟩,⟨⟨Z933,Z5390,Z933,Z933⟩,⟨(R u91 Z1592 91),Z6342,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2931 121),(R Z7449 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4862 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨(R (R Z1147 u70 70) u118 118),Z5594,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z2211,Z6696,Z2211,Z2211⟩,⟨Z3247,(R (R (R Z7754 u46 46) u98 98) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z596,Z5042,Z596,Z596⟩,⟨Z1307,Z5818,Z1307,Z1307⟩,⟨Z2571,(R (R (R Z6953 u46 46) u70 70) u110 110),Z2571,Z2571⟩,Z3386⟩,⟨⟨Z796,Z5190,Z796,Z796⟩,⟨Z1510,(R (R Z6090 u70 70) u118 118),Z1510,Z1510⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7309,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3786⟩,⟨⟨Z985,Z5428,Z985,Z985⟩,⟨Z1643,Z6394,Z1643,Z1643⟩,⟨(R u57 Z2949 57),(R Z7486 u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4769 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1029,(R Z5468 u36 36),Z1029,Z1029⟩,⟨Z1765,(R Z6536 u98 98),Z1765,Z1765⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7556 u46 46) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4886 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1194,Z5691,Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z6794,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3276,Z7793,Z3276,Z3276⟩⟩,⟨⟨Z671,Z5085,Z671,Z671⟩,⟨(R u91 Z1388 91),Z5861,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2644,(R (R Z6996 u70 70) u98 98),Z2644,Z2644⟩,Z3546⟩,⟨⟨(R Z828 u72 72),(R Z5317 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1538,Z6162,Z1538,Z1538⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7386 u46 46) u110 110),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3840⟩⟩,⟨⟨⟨Z88,(R (R Z4812 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5488,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6582,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z3118 57),Z7656,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4944,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1219,Z5749,Z1219,Z1219⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6850 u46 46) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3305,Z7845,Z3305,Z3305⟩⟩,⟨⟨Z732,Z5127,Z732,Z732⟩,⟨(R u91 Z1426 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2672 u36 36),(R Z7030 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3620⟩,⟨⟨Z911,Z5370,Z911,Z911⟩,⟨(R u27 Z1564 27),Z6316,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u104 Z2891 104),Z7410,(R u104 Z2891 104),(R u104 Z2891 104)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4845 u8 8) u72 72),Z139,Z139⟩,⟨Z1108,Z5536,Z1108,Z1108⟩,⟨(R u57 Z2067 57),(R (R Z6667 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3207 u110 110),Z7701,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u91 Z554 91),Z5021,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),(R Z5780 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2497 57),(R Z6932 u70 70),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3355⟩,⟨⟨Z765,Z5165,Z765,Z765⟩,⟨(R Z1498 u85 85),(R (R Z6062 u70 70) u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2694,(R Z7133 u98 98),Z2694,Z2694⟩,Z3668⟩,⟨⟨(R u27 Z941 27),Z5402,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,Z6357,Z1606,Z1606⟩,⟨(R u121 Z2935 121),Z7457,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R (R Z4866 u8 8) u36 36) u72 72),Z191,Z191⟩,⟨(R u21 Z1151 21),Z5606,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2220 u108 108),(R Z6704 u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3259,(R (R (R Z7758 u46 46) u98 98) u110 110),Z3259,Z3259⟩⟩,⟨⟨Z608,Z5053,Z608,Z608⟩,⟨(R u74 Z1345 74),Z5838,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2590 u98 98) u118 118),(R Z6971 u70 70),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3443⟩,⟨⟨(R Z801 u8 8),Z5211,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,(R Z6098 u70 70),Z1514,Z1514⟩,⟨(R Z2774 u38 38),(R Z7317 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3810⟩,⟨⟨Z1002,Z5440,Z1002,Z1002⟩,⟨Z1648,(R Z6454 u98 98),Z1648,Z1648⟩,⟨(R u57 Z2954 57),(R Z7512 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4776 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4800 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z5473,Z1033,Z1033⟩,⟨(R Z1789 u36 36),(R Z6552 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u44 Z3069 44),Z7563,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4890 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1198 u85 85),Z5705,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2388,(R (R Z6800 u46 46) u110 110),Z2388,Z2388⟩,⟨Z3280,(R (R Z7833 u46 46) u110 110),Z3280,Z3280⟩⟩,⟨⟨Z685,Z5090,Z685,Z685⟩,⟨(R u91 Z1392 91),Z5869,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2648,(R (R Z7000 u70 70) u98 98),Z2648,Z2648⟩,Z3572⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5322,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,(R (R Z6272 u46 46) u110 110),Z1542,Z1542⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z7392 u118 118),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4819 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1096 21),Z5493,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6596,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z3144 121),(R (R (R Z7675 u46 46) u110 110) u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4948,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1227 u8 8),(R Z5761 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6872 u46 46) u110 110),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3312,(R Z7850 u118 118),Z3312,Z3312⟩⟩,⟨⟨Z751,Z5132,Z751,Z751⟩,⟨(R u91 Z1430 91),Z6016,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2680,(R (R Z7034 u70 70) u118 118),Z2680,Z2680⟩,Z3639⟩,⟨⟨Z918,(R Z5377 u36 36),Z918,Z918⟩,⟨(R u27 Z1571 27),(R (R Z6328 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u104 Z2895 104),(R Z7431 u118 118),(R u104 Z2895 104),(R u104 Z2895 104)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1112,Z5572,Z1112,Z1112⟩,⟨(R (R Z2112 u97 97) u109 109),Z6676,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3211,(R (R Z7721 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z560,Z5029,Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5786 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2541,(R Z6942 u70 70),Z2541,Z2541⟩,Z3373⟩,⟨⟨Z771,Z5176,Z771,Z771⟩,⟨Z1502,(R (R (R Z6077 u46 46) u70 70) u110 110),Z1502,Z1502⟩,⟨Z2698,(R (R Z7159 u46 46) u110 110),Z2698,Z2698⟩,Z3752⟩,⟨⟨(R u91 Z967 91),Z5408,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1622,(R Z6363 u98 98),Z1622,Z1622⟩,⟨(R u121 Z2939 121),(R (R (R Z7476 u46 46) u110 110) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4870 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1157,Z5648,Z1157,Z1157⟩,⟨(R u44 Z2227 44),Z6712,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3264,(R Z7762 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z628,Z5061,Z628,Z628⟩,⟨(R u74 Z1353 74),Z5843,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2594,(R Z6977 u70 70),Z2594,Z2594⟩,Z3472⟩,⟨⟨Z806,Z5215,Z806,Z806⟩,⟨Z1518,Z6122,Z1518,Z1518⟩,⟨(R Z2779 u38 38),Z7349,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3817⟩,⟨⟨Z1011,Z5445,Z1011,Z1011⟩,⟨Z1652,Z6478,Z1652,Z1652⟩,⟨(R u121 Z2976 121),(R Z7522 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4787 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,Z5458,Z1019,Z1019⟩,⟨Z1657,(R (R Z6512 u46 46) u110 110),Z1657,Z1657⟩,⟨(R u121 Z2981 121),(R Z7530 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4875 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1167,(R Z5667 u36 36),Z1167,Z1167⟩,⟨(R u44 Z2236 44),(R (R Z6742 u46 46) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3269,(R (R Z7782 u46 46) u110 110),Z3269,Z3269⟩⟩,⟨⟨(R Z643 u5 5),Z5076,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),Z5849,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2623,(R Z6983 u70 70),Z2623,Z2623⟩,Z3509⟩,⟨⟨Z815,(R Z5269 u36 36),Z815,Z815⟩,⟨Z1526,(R (R Z6146 u46 46) u110 110),Z1526,Z1526⟩,⟨Z2827,(R Z7357 u98 98),Z2827,Z2827⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4805 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5480,Z1038,Z1038⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6562 u98 98),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z3100,(R Z7643 u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4898 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1205,Z5735,Z1205,Z1205⟩,⟨Z2404,(R (R Z6833 u46 46) u110 110),Z2404,Z2404⟩,⟨Z3291,(R (R Z7838 u46 46) u110 110),Z3291,Z3291⟩⟩,⟨⟨(R u74 Z709 74),Z5096,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1402 27),Z5958,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2656,(R (R (R Z7022 u46 46) u70 70) u110 110),Z2656,Z2656⟩,Z3589⟩,⟨⟨(R Z878 u85 85),(R Z5330 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1548,Z6288,Z1548,Z1548⟩,⟨Z2864,Z7400,Z2864,Z2864⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1101 21),Z5500,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1973 37),(R (R Z6658 u46 46) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3173,(R Z7682 u118 118),Z3173,Z3173⟩⟩,⟨⟨(R u27 Z518 27),Z5005,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,(R Z5770 u36 36),Z1234,Z1234⟩,⟨(R u104 Z2469 104),(R (R (R Z6895 u46 46) u70 70) u110 110),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3321⟩,⟨⟨Z757,(R Z5149 u36 36),Z757,Z757⟩,⟨(R u21 Z1461 21),(R Z6042 u70 70),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2687,(R (R Z7076 u46 46) u110 110),Z2687,Z2687⟩,Z3647⟩,⟨⟨Z930,Z5382,Z930,Z930⟩,⟨(R u91 Z1586 91),Z6336,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2907 u118 118),(R Z7444 u98 98),(R Z2907 u118 118),(R Z2907 u118 118)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4858 u8 8) u72 72),Z177,Z177⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5587,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z2170,(R Z6690 u118 118),Z2170,Z2170⟩,⟨Z3240,(R (R Z7738 u98 98) u118 118),Z3240,Z3240⟩⟩,⟨⟨(R u44 Z585 44),Z5038,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5799,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2558,(R Z6948 u70 70),Z2558,Z2558⟩,Z3382⟩,⟨⟨Z776,Z5187,Z776,Z776⟩,⟨Z1507,(R Z6084 u70 70),Z1507,Z1507⟩,⟨(R u37 Z2712 37),(R (R Z7301 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3776⟩,⟨⟨(R u91 Z979 91),Z5415,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,Z6388,Z1640,Z1640⟩,⟨(R u121 Z2944 121),(R Z7483 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4792 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1026,(R Z5464 u36 36),Z1026,Z1026⟩,⟨(R (R Z1733 u36 36) u38 38),Z6526,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7553 u46 46) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z343,(R (R Z4882 u8 8) u72 72),Z343,Z343⟩,⟨Z1183,Z5677,Z1183,Z1183⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6779,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3273,(R (R Z7786 u46 46) u110 110),Z3273,Z3273⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5081,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),Z5854,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2639,(R Z6990 u70 70),Z2639,Z2639⟩,Z3524⟩,⟨⟨(R Z824 u72 72),Z5308,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1535,Z6154,Z1535,Z1535⟩,⟨Z2839,(R (R Z7383 u46 46) u110 110),Z2839,Z2839⟩,Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4809 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1044 21),Z5485,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u104 Z1851 104),(R (R Z6577 u46 46) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3106 57),(R Z7650 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4902 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1212,Z5744,Z1212,Z1212⟩,⟨Z2415,(R Z6844 u98 98),Z2415,Z2415⟩,⟨Z3300,(R (R Z7842 u46 46) u110 110),Z3300,Z3300⟩⟩,⟨⟨Z728,Z5101,Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z5990 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2665,(R (R (R Z7026 u46 46) u70 70) u110 110),Z2665,Z2665⟩,Z3602⟩,⟨⟨Z906,Z5361,Z906,Z906⟩,⟨Z1552,(R Z6311 u98 98),Z1552,Z1552⟩,⟨Z2874,Z7407,Z2874,Z2874⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4840 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z5506,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R (R Z6664 u46 46) u110 110) u118 118),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨Z3197,(R Z7693 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z546 91),(R Z5018 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1242,(R Z5775 u36 36),Z1242,Z1242⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6928 u70 70),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3351⟩,⟨⟨Z761,Z5159,Z761,Z761⟩,⟨(R Z1494 u85 85),(R Z6054 u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2691,(R (R Z7112 u46 46) u110 110),Z2691,Z2691⟩,Z3663⟩,⟨⟨Z934,Z5394,Z934,Z934⟩,⟨(R u91 Z1596 91),Z6344,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2932 121),(R (R Z7450 u98 98) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z5596,Z1148,Z1148⟩,⟨Z2214,Z6698,Z2214,Z2214⟩,⟨Z3251,(R (R (R Z7755 u46 46) u98 98) u110 110),Z3251,Z3251⟩⟩,⟨⟨(R u74 Z602 74),Z5043,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1329,Z5820,Z1329,Z1329⟩,⟨Z2582,(R Z6955 u70 70),Z2582,Z2582⟩,Z3388⟩,⟨⟨(R Z798 u8 8),Z5193,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,(R (R Z6092 u70 70) u118 118),Z1511,Z1511⟩,⟨Z2754,(R Z7310 u98 98),Z2754,Z2754⟩,Z3789⟩,⟨⟨Z989,Z5431,Z989,Z989⟩,⟨Z1644,Z6397,Z1644,Z1644⟩,⟨(R u57 Z2950 57),(R Z7502 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4770 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4796 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R Z5469 u36 36),Z1030,Z1030⟩,⟨(R Z1786 u36 36),(R (R (R Z6546 u46 46) u98 98) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7557,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4887 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z5696,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2294 37),Z6795,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3277,(R Z7794 u118 118),Z3277,Z3277⟩⟩,⟨⟨Z673,Z5086,Z673,Z673⟩,⟨(R u91 Z1389 91),Z5862,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2645,(R (R Z6997 u70 70) u98 98),Z2645,Z2645⟩,Z3547⟩,⟨⟨(R Z829 u72 72),Z5318,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1539,Z6166,Z1539,Z1539⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7387 u46 46) u110 110),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4814 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5489,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z6588,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z3124 57),(R Z7657 u118 118),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4945,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1222 u8 8),Z5750,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6869 u46 46) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3308,(R Z7846 u118 118),Z3308,Z3308⟩⟩,⟨⟨Z733,(R Z5128 u36 36),Z733,Z733⟩,⟨(R u91 Z1427 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2673 u36 36),(R (R Z7031 u70 70) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3632⟩,⟨⟨Z913,Z5372,Z913,Z913⟩,⟨(R u27 Z1565 27),(R (R Z6325 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2892,(R Z7424 u98 98),Z2892,Z2892⟩,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4846 u8 8) u72 72),Z141,Z141⟩,⟨Z1109,Z5537,Z1109,Z1109⟩,⟨(R u121 Z2093 121),(R (R Z6668 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7718 u46 46) u110 110),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z555 91),Z5022,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),(R Z5783 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2516 121),(R Z6934 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3357⟩,⟨⟨Z766,Z5171,Z766,Z766⟩,⟨(R Z1499 u85 85),(R (R Z6064 u70 70) u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2695,(R Z7135 u98 98),Z2695,Z2695⟩,Z3670⟩,⟨⟨(R u27 Z945 27),Z5403,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1618,Z6359,Z1618,Z1618⟩,⟨(R u121 Z2936 121),(R Z7458 u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1152 21),(R Z5615 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2221 u108 108),(R Z6706 u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3260,(R Z7759 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R Z616 u108 108),Z5055,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1347 74),Z5839,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2591 u98 98),(R (R Z6972 u70 70) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3446⟩,⟨⟨(R Z802 u8 8),(R Z5212 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1515,(R Z6100 u70 70),Z1515,Z1515⟩,⟨(R Z2776 u38 38),(R (R Z7337 u46 46) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3811⟩,⟨⟨Z1005,Z5441,Z1005,Z1005⟩,⟨Z1649,Z6458,Z1649,Z1649⟩,⟨(R u121 Z2973 121),(R (R Z7516 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4777 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4801 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1034,Z5474,Z1034,Z1034⟩,⟨Z1799,(R Z6554 u98 98),Z1799,Z1799⟩,⟨Z3074,(R Z7565 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4891 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1199,(R Z5713 u36 36),Z1199,Z1199⟩,⟨Z2389,Z6801,Z2389,Z2389⟩,⟨Z3281,(R (R (R Z7834 u46 46) u110 110) u118 118),Z3281,Z3281⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z5091,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u91 Z1393 91),Z5870,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2649,(R (R (R Z7003 u46 46) u70 70) u110 110),Z2649,Z2649⟩,Z3574⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5323,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1543,Z6276,Z1543,Z1543⟩,⟨Z2859,Z7393,Z2859,Z2859⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4822 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1097 21),Z5494,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1969 37),Z6598,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7676 u46 46) u110 110),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u74 Z509 74),Z4957,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1228,(R Z5763 u36 36),Z1228,Z1228⟩,⟨Z2435,(R (R Z6873 u46 46) u110 110),Z2435,Z2435⟩,⟨Z3314,Z7851,Z3314,Z3314⟩⟩,⟨⟨Z752,Z5133,Z752,Z752⟩,⟨Z1446,(R Z6018 u118 118),Z1446,Z1446⟩,⟨Z2681,(R (R Z7035 u70 70) u118 118),Z2681,Z2681⟩,Z3641⟩,⟨⟨Z924,(R Z5378 u36 36),Z924,Z924⟩,⟨(R u27 Z1572 27),Z6332,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u104 Z2902 104),Z7432,(R u104 Z2902 104),(R u104 Z2902 104)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4852 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1113,Z5574,Z1113,Z1113⟩,⟨Z2117,(R Z6678 u118 118),Z2117,Z2117⟩,⟨Z3219,(R (R Z7722 u46 46) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z565,Z5032,Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5787 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2547,(R (R Z6943 u70 70) u118 118),Z2547,Z2547⟩,Z3375⟩,⟨⟨Z772,Z5177,Z772,Z772⟩,⟨Z1503,(R (R (R Z6078 u46 46) u70 70) u110 110),Z1503,Z1503⟩,⟨Z2699,(R (R (R Z7160 u46 46) u110 110) u118 118),Z2699,Z2699⟩,Z3753⟩,⟨⟨(R u91 Z970 91),Z5409,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1626,(R Z6364 u98 98),Z1626,Z1626⟩,⟨(R u121 Z2940 121),(R (R Z7477 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4871 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1158,Z5656,Z1158,Z1158⟩,⟨(R u44 Z2229 44),(R Z6719 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3265,(R (R Z7763 u98 98) u118 118),Z3265,Z3265⟩⟩,⟨⟨Z637,Z5065,Z637,Z637⟩,⟨Z1355,Z5844,Z1355,Z1355⟩,⟨Z2600,(R Z6978 u70 70),Z2600,Z2600⟩,Z3491⟩,⟨⟨Z807,Z5218,Z807,Z807⟩,⟨Z1519,Z6126,Z1519,Z1519⟩,⟨Z2806,(R Z7350 u118 118),Z2806,Z2806⟩,Z3820⟩,⟨⟨Z1013,Z5446,Z1013,Z1013⟩,⟨Z1653,(R Z6482 u118 118),Z1653,Z1653⟩,⟨(R u121 Z2977 121),(R (R (R Z7525 u46 46) u98 98) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4788 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1021,Z5460,Z1021,Z1021⟩,⟨Z1658,Z6518,Z1658,Z1658⟩,⟨(R u121 Z2982 121),(R (R Z7533 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4876 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1180,(R Z5668 u36 36),Z1180,Z1180⟩,⟨(R u44 Z2239 44),(R Z6745 u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3270,(R (R Z7783 u46 46) u110 110),Z3270,Z3270⟩⟩,⟨⟨Z647,Z5077,Z647,Z647⟩,⟨(R u91 Z1381 91),Z5850,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2626,(R (R (R Z6986 u46 46) u70 70) u110 110),Z2626,Z2626⟩,Z3517⟩,⟨⟨Z816,(R Z5271 u36 36),Z816,Z816⟩,⟨Z1527,(R (R Z6147 u46 46) u110 110),Z1527,Z1527⟩,⟨Z2828,(R Z7358 u98 98),Z2828,Z2828⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4806 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,Z5481,Z1039,Z1039⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6564 u98 98),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z3101 u108 108),(R (R (R Z7646 u46 46) u98 98) u110 110),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4899 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1206,Z5736,Z1206,Z1206⟩,⟨Z2406,(R Z6836 u118 118),Z2406,Z2406⟩,⟨Z3294,(R (R Z7839 u46 46) u110 110),Z3294,Z3294⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5097,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u27 Z1403 27),Z5974,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2658,(R (R (R Z7023 u46 46) u70 70) u110 110),Z2658,Z2658⟩,Z3591⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨Z1549,Z6296,Z1549,Z1549⟩,⟨Z2866,(R Z7401 u98 98),Z2866,Z2866⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4834 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1102 21),Z5502,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),(R (R Z6659 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3176,Z7683,Z3176,Z3176⟩⟩,⟨⟨(R u27 Z531 27),(R Z5013 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1236,(R Z5771 u36 36),Z1236,Z1236⟩,⟨(R u104 Z2470 104),(R Z6897 u70 70),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3322⟩,⟨⟨Z758,(R Z5152 u36 36),Z758,Z758⟩,⟨(R u21 Z1467 21),(R Z6044 u70 70),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2688,(R (R Z7089 u46 46) u110 110),Z2688,Z2688⟩,Z3649⟩,⟨⟨Z931,Z5383,Z931,Z931⟩,⟨(R u91 Z1590 91),(R Z6338 u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2929 57),(R (R (R Z7447 u46 46) u98 98) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R (R (R Z4860 u8 8) u36 36) u72 72),Z182,Z182⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z5588 u36 36),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u44 Z2175 44),(R Z6691 u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3245,(R Z7739 u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u74 Z592 74),Z5039,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5807,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2560,(R (R Z6949 u70 70) u98 98),Z2560,Z2560⟩,Z3384⟩,⟨⟨Z777,Z5188,Z777,Z777⟩,⟨Z1508,(R Z6086 u70 70),Z1508,Z1508⟩,⟨(R u37 Z2714 37),Z7303,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3780⟩,⟨⟨(R u91 Z980 91),Z5417,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,(R Z6390 u118 118),Z1641,Z1641⟩,⟨(R u121 Z2945 121),Z7484,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4767 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4793 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1027,(R Z5465 u36 36),Z1027,Z1027⟩,⟨(R (R Z1734 u36 36) u38 38),Z6528,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7554 u46 46) u110 110) u118 118),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4883 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1184,Z5688,Z1184,Z1184⟩,⟨(R u37 Z2287 37),(R Z6783 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3274,(R Z7788 u118 118),Z3274,Z3274⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5083,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z5857,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2641,(R (R Z6992 u70 70) u98 98),Z2641,Z2641⟩,Z3525⟩,⟨⟨(R Z825 u72 72),Z5312,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1536,Z6156,Z1536,Z1536⟩,⟨Z2841,(R (R Z7384 u46 46) u110 110),Z2841,Z2841⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4810 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5486,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1854,(R (R Z6579 u46 46) u110 110),Z1854,Z1854⟩,⟨(R u57 Z3112 57),(R Z7651 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4903 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1214,Z5747,Z1214,Z1214⟩,⟨Z2418,(R (R Z6845 u98 98) u118 118),Z2418,Z2418⟩,⟨Z3302,(R Z7843 u118 118),Z3302,Z3302⟩⟩,⟨⟨Z729,(R Z5105 u36 36),Z729,Z729⟩,⟨(R u91 Z1424 91),(R Z5991 u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2668 u36 36),(R Z7027 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3603⟩,⟨⟨Z908,Z5366,Z908,Z908⟩,⟨Z1553,(R Z6312 u98 98),Z1553,Z1553⟩,⟨Z2877,(R Z7408 u118 118),Z2877,Z2877⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4842 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1106,Z5507,Z1106,Z1106⟩,⟨(R u104 Z2054 104),(R (R Z6665 u46 46) u110 110),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7694 u98 98) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5019 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,(R Z5776 u36 36),Z1245,Z1245⟩,⟨Z2488,(R (R Z6929 u70 70) u118 118),Z2488,Z2488⟩,Z3352⟩,⟨⟨Z763,Z5160,Z763,Z763⟩,⟨(R Z1495 u85 85),(R Z6058 u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2692,(R (R Z7122 u46 46) u110 110),Z2692,Z2692⟩,Z3665⟩,⟨⟨Z935,Z5400,Z935,Z935⟩,⟨(R u91 Z1597 91),Z6348,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2933 121),(R Z7451 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1149 21),Z5601,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2217 u108 108),Z6700,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3257,(R (R (R (R Z7756 u46 46) u98 98) u110 110) u118 118),Z3257,Z3257⟩⟩,⟨⟨(R u74 Z603 74),Z5047,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1330 u10 10),Z5822,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z6956 u70 70) u118 118),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3390⟩,⟨⟨(R Z799 u8 8),Z5199,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,(R Z6094 u70 70),Z1512,Z1512⟩,⟨Z2764,(R (R Z7314 u46 46) u110 110),Z2764,Z2764⟩,Z3792⟩,⟨⟨Z995,Z5432,Z995,Z995⟩,⟨Z1646,Z6398,Z1646,Z1646⟩,⟨(R u57 Z2951 57),(R (R Z7506 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4797 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R Z5470 u36 36),Z1031,Z1031⟩,⟨(R Z1787 u36 36),(R (R (R Z6548 u46 46) u98 98) u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7561 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4888 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1196 u85 85),Z5700,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2299 u46 46),(R Z6796 u98 98),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3278,(R Z7795 u118 118),Z3278,Z3278⟩⟩,⟨⟨Z674,Z5088,Z674,Z674⟩,⟨(R u91 Z1390 91),Z5863,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2646,(R (R (R Z6998 u70 70) u98 98) u118 118),Z2646,Z2646⟩,Z3550⟩,⟨⟨Z830,Z5320,Z830,Z830⟩,⟨Z1540,(R Z6256 u98 98),Z1540,Z1540⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7389 u118 118),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4815 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5490,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R Z6590 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z3132 121),(R (R Z7673 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4946,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1224 u8 8),Z5751,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z6870 u46 46) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3310,Z7848,Z3310,Z3310⟩⟩,⟨⟨Z739,Z5129,Z739,Z739⟩,⟨(R u91 Z1428 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2676,(R Z7032 u70 70),Z2676,Z2676⟩,Z3633⟩,⟨⟨Z914,(R Z5373 u36 36),Z914,Z914⟩,⟨(R u27 Z1566 27),(R (R Z6326 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2893 104),(R (R Z7428 u46 46) u110 110),(R u104 Z2893 104),(R u104 Z2893 104)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4847 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1110,(R Z5544 u36 36),Z1110,Z1110⟩,⟨(R u121 Z2100 121),(R (R Z6672 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z7719 u46 46) u110 110),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z557 91),Z5026,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),(R Z5784 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2523 121),(R (R Z6936 u70 70) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3359⟩,⟨⟨Z768,Z5173,Z768,Z768⟩,⟨Z1500,(R Z6066 u70 70),Z1500,Z1500⟩,⟨Z2696,(R (R Z7139 u46 46) u110 110),Z2696,Z2696⟩,Z3729⟩,⟨⟨(R u27 Z954 27),Z5404,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,(R Z6361 u98 98),Z1620,Z1620⟩,⟨(R u121 Z2937 121),(R (R Z7474 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4868 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1154,Z5635,Z1154,Z1154⟩,⟨(R u44 Z2224 44),(R Z6708 u118 118),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3262,(R (R Z7760 u98 98) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z618,Z5056,Z618,Z618⟩,⟨(R u74 Z1350 74),Z5840,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6973 u70 70),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3458⟩,⟨⟨(R Z803 u8 8),Z5213,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,Z6112,Z1516,Z1516⟩,⟨(R Z2777 u38 38),Z7339,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3813⟩,⟨⟨Z1006,Z5442,Z1006,Z1006⟩,⟨Z1650,(R (R Z6470 u46 46) u110 110),Z1650,Z1650⟩,⟨(R u121 Z2974 121),Z7518,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4780 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4802 u8 8) u72 72),Z35,Z35⟩,⟨Z1035,Z5476,Z1035,Z1035⟩,⟨Z1801,(R Z6556 u98 98),Z1801,Z1801⟩,⟨Z3093,Z7566,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4893 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1200 u85 85),(R Z5716 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2392,(R Z6819 u98 98),Z2392,Z2392⟩,⟨Z3282,(R (R Z7835 u46 46) u110 110),Z3282,Z3282⟩⟩,⟨⟨(R u74 Z698 74),(R Z5092 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),Z5871,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2651,(R Z7004 u70 70),Z2651,Z2651⟩,Z3575⟩,⟨⟨(R u65 Z859 65),Z5324,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,Z6280,Z1544,Z1544⟩,⟨Z2860,Z7394,Z2860,Z2860⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4823 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1098 21),Z5496,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1970 37),(R (R Z6654 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3158,(R (R Z7677 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z510 74),Z4959,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1229,(R Z5764 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2441 44),(R Z6875 u118 118),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3315⟩,⟨⟨Z753,Z5134,Z753,Z753⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨Z2683,(R Z7036 u70 70),Z2683,Z2683⟩,Z3642⟩,⟨⟨Z925,(R Z5379 u36 36),Z925,Z925⟩,⟨(R u91 Z1580 91),Z6333,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2903,(R (R Z7438 u46 46) u110 110),Z2903,Z2903⟩,(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4855 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1114,Z5576,Z1114,Z1114⟩,⟨(R u44 Z2119 44),(R Z6680 u118 118),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z3233,Z7728,Z3233,Z3233⟩⟩,⟨⟨Z570,Z5033,Z570,Z570⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5788 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2553,(R Z6944 u70 70),Z2553,Z2553⟩,Z3376⟩,⟨⟨Z773,Z5181,Z773,Z773⟩,⟨Z1504,(R (R (R Z6079 u46 46) u70 70) u110 110),Z1504,Z1504⟩,⟨(R u37 Z2703 37),(R (R Z7161 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3754⟩,⟨⟨(R u91 Z971 91),Z5410,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R (R Z6378 u46 46) u110 110),Z1634,Z1634⟩,⟨(R u121 Z2941 121),(R (R Z7478 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4872 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1160 21),Z5659,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2230 44),(R Z6720 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3266,(R Z7764 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R Z639 u5 5),Z5066,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),Z5845,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2616,(R (R Z6979 u70 70) u118 118),Z2616,Z2616⟩,Z3495⟩,⟨⟨Z809,Z5219,Z809,Z809⟩,⟨Z1520,(R Z6130 u98 98),Z1520,Z1520⟩,⟨Z2811,Z7351,Z2811,Z2811⟩,Z3821⟩,⟨⟨Z1014,Z5451,Z1014,Z1014⟩,⟨Z1654,Z6486,Z1654,Z1654⟩,⟨(R u121 Z2978 121),(R Z7526 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1022,Z5462,Z1022,Z1022⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6520,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2998,Z7535,Z2998,Z2998⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4879 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1181,(R Z5670 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2242 44),(R Z6769 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3271,(R (R (R Z7784 u46 46) u110 110) u118 118),Z3271,Z3271⟩⟩,⟨⟨(R Z665 u69 69),(R Z5078 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),Z5851,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2627,(R Z6988 u70 70),Z2627,Z2627⟩,Z3519⟩,⟨⟨Z819,Z5282,Z819,Z819⟩,⟨Z1529,(R (R Z6148 u46 46) u110 110),Z1529,Z1529⟩,⟨Z2829,(R Z7360 u98 98),Z2829,Z2829⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4807 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1040,Z5482,Z1040,Z1040⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6566 u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z3102 u108 108),(R Z7648 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4900 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1208,Z5737,Z1208,Z1208⟩,⟨Z2408,(R (R (R Z6842 u46 46) u98 98) u110 110),Z2408,Z2408⟩,⟨Z3297,(R (R (R Z7840 u46 46) u110 110) u118 118),Z3297,Z3297⟩⟩,⟨⟨Z724,Z5099,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5982,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2660,(R (R (R (R Z7024 u46 46) u70 70) u110 110) u118 118),Z2660,Z2660⟩,Z3593⟩,⟨⟨Z896,(R Z5353 u36 36),Z896,Z896⟩,⟨Z1550,(R Z6309 u98 98),Z1550,Z1550⟩,⟨Z2870,Z7402,Z2870,Z2870⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4838 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1103 21),Z5503,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6660 u46 46) u110 110),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R Z3181 u46 46),(R Z7686 u118 118),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R u91 Z541 91),(R Z5014 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,(R Z5772 u36 36),Z1238,Z1238⟩,⟨Z2471,(R (R Z6922 u70 70) u98 98),Z2471,Z2471⟩,Z3326⟩,⟨⟨Z759,(R Z5154 u36 36),Z759,Z759⟩,⟨Z1470,(R Z6046 u70 70),Z1470,Z1470⟩,⟨Z2689,Z7091,Z2689,Z2689⟩,Z3651⟩,⟨⟨Z932,Z5387,Z932,Z932⟩,⟨(R u91 Z1591 91),(R Z6340 u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2930 121),(R Z7448 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R (R (R Z4861 u8 8) u36 36) u72 72),Z183,Z183⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5591,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z2207,Z6694,Z2207,Z2207⟩,⟨Z3246,(R Z7740 u98 98),Z3246,Z3246⟩⟩,⟨⟨(R u74 Z593 74),Z5041,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5809,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2563,(R Z6950 u70 70),Z2563,Z2563⟩,Z3385⟩,⟨⟨Z783,Z5189,Z783,Z783⟩,⟨Z1509,(R Z6088 u70 70),Z1509,Z1509⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7304 u118 118),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3784⟩,⟨⟨(R u91 Z982 91),Z5425,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,(R Z6392 u118 118),Z1642,Z1642⟩,⟨(R u57 Z2947 57),Z7485,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4768 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4794 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,(R Z5467 u36 36),Z1028,Z1028⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6534 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7555 u46 46) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4885 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1193,Z5690,Z1193,Z1193⟩,⟨(R u37 Z2290 37),(R (R Z6787 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3275,Z7792,Z3275,Z3275⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5084,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z5860,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2642,(R (R (R (R Z6995 u46 46) u70 70) u98 98) u110 110),Z2642,Z2642⟩,Z3545⟩,⟨⟨(R Z827 u72 72),Z5315,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1537,(R Z6158 u118 118),Z1537,Z1537⟩,⟨Z2850,(R (R (R Z7385 u46 46) u110 110) u118 118),Z2850,Z2850⟩,Z3839⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4811 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5487,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u104 Z1863 104),(R (R Z6580 u46 46) u110 110),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z3117 57),(R (R Z7654 u46 46) u110 110),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4943,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1216,Z5748,Z1216,Z1216⟩,⟨Z2427,(R Z6846 u98 98),Z2427,Z2427⟩,⟨Z3303,Z7844,Z3303,Z3303⟩⟩,⟨⟨Z731,(R Z5117 u36 36),Z731,Z731⟩,⟨(R u91 Z1425 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2670 u36 36),(R (R Z7028 u70 70) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3613⟩,⟨⟨Z910,Z5367,Z910,Z910⟩,⟨(R u27 Z1554 27),Z6314,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2890,Z7409,Z2890,Z2890⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4843 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z5508,Z1107,Z1107⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R (R Z6666 u46 46) u110 110),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,⟨(R Z3206 u118 118),(R (R Z7699 u46 46) u110 110),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u91 Z550 91),(R Z5020 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),(R Z5779 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2490 57),(R Z6931 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨Z764,Z5162,Z764,Z764⟩,⟨Z1496,(R Z6060 u70 70),Z1496,Z1496⟩,⟨Z2693,(R (R (R Z7131 u46 46) u98 98) u110 110),Z2693,Z2693⟩,Z3666⟩,⟨⟨Z936,Z5401,Z936,Z936⟩,⟨(R u91 Z1598 91),Z6354,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2934 121),(R (R Z7455 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1150 21),Z5604,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2219 u108 108),(R Z6702 u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3258,(R (R (R Z7757 u46 46) u98 98) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u74 Z605 74),Z5051,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1344,Z5834,Z1344,Z1344⟩,⟨(R Z2589 u118 118),(R Z6957 u70 70),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3441⟩,⟨⟨Z800,Z5208,Z800,Z800⟩,⟨Z1513,(R Z6096 u70 70),Z1513,Z1513⟩,⟨Z2771,Z7316,Z2771,Z2771⟩,Z3799⟩,⟨⟨Z1001,Z5436,Z1001,Z1001⟩,⟨Z1647,Z6399,Z1647,Z1647⟩,⟨(R u57 Z2952 57),(R Z7509 u118 118),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4775 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4799 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5472 u36 36),Z1032,Z1032⟩,⟨(R Z1788 u36 36),(R Z6550 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7562,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4889 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1197 u85 85),Z5703,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2382,Z6797,Z2382,Z2382⟩,⟨Z3279,Z7796,Z3279,Z3279⟩⟩,⟨⟨Z679,Z5089,Z679,Z679⟩,⟨(R u91 Z1391 91),Z5865,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2647,(R (R Z6999 u70 70) u98 98),Z2647,Z2647⟩,Z3564⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5321,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1541,(R (R Z6270 u46 46) u110 110),Z1541,Z1541⟩,⟨(R Z2857 u103 103),Z7390,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5491,Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R Z6592 u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z3138 121),(R (R Z7674 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z507 74),Z4947,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1225 u8 8),(R Z5758 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2433 u103 103),(R (R (R Z6871 u46 46) u110 110) u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3311,(R Z7849 u118 118),Z3311,Z3311⟩⟩,⟨⟨Z744,Z5131,Z744,Z744⟩,⟨(R u91 Z1429 91),Z6014,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2677,(R Z7033 u70 70),Z2677,Z2677⟩,Z3635⟩,⟨⟨Z916,(R Z5376 u36 36),Z916,Z916⟩,⟨(R u27 Z1570 27),(R (R Z6327 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2894,Z7430,Z2894,Z2894⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4848 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1111,(R Z5548 u36 36),Z1111,Z1111⟩,⟨(R u121 Z2106 121),Z6674,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R (R Z7720 u46 46) u110 110) u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z558 91),Z5028,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),(R Z5785 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2529 121),(R (R (R Z6940 u46 46) u70 70) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z770,Z5174,Z770,Z770⟩,⟨Z1501,(R Z6068 u70 70),Z1501,Z1501⟩,⟨Z2697,(R (R Z7158 u46 46) u110 110),Z2697,Z2697⟩,Z3739⟩,⟨⟨(R u91 Z964 91),Z5405,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1621,(R Z6362 u98 98),Z1621,Z1621⟩,⟨(R u121 Z2938 121),(R (R Z7475 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4869 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1155,Z5636,Z1155,Z1155⟩,⟨(R u44 Z2226 44),Z6710,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3263,(R Z7761 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z621,Z5058,Z621,Z621⟩,⟨(R u74 Z1352 74),Z5841,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R (R Z6976 u46 46) u70 70) u110 110),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3470⟩,⟨⟨Z804,Z5214,Z804,Z804⟩,⟨Z1517,Z6114,Z1517,Z1517⟩,⟨(R Z2778 u38 38),(R (R Z7347 u46 46) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3816⟩,⟨⟨Z1008,Z5443,Z1008,Z1008⟩,⟨Z1651,(R (R Z6472 u46 46) u110 110),Z1651,Z1651⟩,⟨(R u121 Z2975 121),(R Z7519 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4781 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z5478,Z1036,Z1036⟩,⟨Z1811,(R (R Z6558 u98 98) u118 118),Z1811,Z1811⟩,⟨Z3096,(R (R Z7637 u46 46) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4894 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1201,Z5732,Z1201,Z1201⟩,⟨Z2398,(R (R Z6823 u46 46) u110 110),Z2398,Z2398⟩,⟨Z3283,(R (R Z7836 u46 46) u110 110),Z3283,Z3283⟩⟩,⟨⟨Z700,Z5093,Z700,Z700⟩,⟨(R u27 Z1398 27),Z5872,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2652,(R (R Z7006 u70 70) u118 118),Z2652,Z2652⟩,Z3577⟩,⟨⟨(R u65 Z866 65),Z5325,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,(R Z6282 u118 118),Z1546,Z1546⟩,⟨Z2861,(R Z7396 u118 118),Z2861,Z2861⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4824 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1099 21),Z5497,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1971 37),(R (R Z6656 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3160,Z7678,Z3160,Z3160⟩⟩,⟨⟨(R u74 Z511 74),Z4962,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1231,(R Z5765 u36 36),Z1231,Z1231⟩,⟨(R u44 Z2442 44),(R Z6878 u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3316⟩,⟨⟨Z754,Z5135,Z754,Z754⟩,⟨(R u21 Z1455 21),(R Z6030 u70 70),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2685,(R (R Z7062 u46 46) u110 110),Z2685,Z2685⟩,Z3644⟩,⟨⟨Z927,(R Z5380 u36 36),Z927,Z927⟩,⟨(R u91 Z1584 91),Z6334,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2904 104),Z7440,(R u104 Z2904 104),(R u104 Z2904 104)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4856 u8 8) u72 72),Z175,Z175⟩,⟨Z1115,Z5578,Z1115,Z1115⟩,⟨(R u44 Z2131 44),Z6688,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z3234,(R (R (R Z7735 u46 46) u98 98) u110 110),Z3234,Z3234⟩⟩,⟨⟨(R u44 Z574 44),Z5035,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5789,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2554,(R Z6945 u70 70),Z2554,Z2554⟩,Z3378⟩,⟨⟨Z774,Z5183,Z774,Z774⟩,⟨Z1505,(R (R (R Z6080 u46 46) u70 70) u110 110),Z1505,Z1505⟩,⟨(R u37 Z2708 37),(R (R Z7162 u46 46) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3756⟩,⟨⟨(R u91 Z973 91),Z5411,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R (R Z6380 u46 46) u110 110),Z1635,Z1635⟩,⟨(R u121 Z2942 121),Z7479,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R (R Z4873 u8 8) u72 72),Z300,Z300⟩,⟨(R u21 Z1162 21),Z5661,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2233 44),(R (R (R Z6725 u46 46) u70 70) u110 110),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3267,(R Z7765 u98 98),Z3267,Z3267⟩⟩,⟨⟨(R Z640 u5 5),Z5072,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),Z5847,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2618,(R Z6980 u70 70),Z2618,Z2618⟩,Z3496⟩,⟨⟨Z810,Z5221,Z810,Z810⟩,⟨Z1521,Z6134,Z1521,Z1521⟩,⟨Z2815,(R Z7353 u98 98),Z2815,Z2815⟩,Z3822⟩,⟨⟨Z1016,Z5452,Z1016,Z1016⟩,⟨Z1655,(R Z6496 u98 98),Z1655,Z1655⟩,⟨(R u121 Z2979 121),(R Z7527 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28463 ok28463)
