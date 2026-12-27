import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s20478 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9371927861033094037534) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 1022424880303865918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 51133264076869) (lf 1085498367650955440)) (node (node (lf 12013707411) (lf 9371873829932193398836) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 6936696430122569564182) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 3260675)) (node (node (lf 12684845205) (lf 8412679170193105797178) (lf 12684845205) (lf 12684845205)) (node (lf 97322144410151951708749891) (lf 7674728330355460833316) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 6241853473) (lf 3178821)) (node (node (lf 12013838499) (lf 9372081014206750490710) (lf 12013838499) (lf 12013838499)) (lf 51132727140421) (lf 1941731) (lf 3449251))) (node (node (node (lf 204807) (lf 1080958476085542956) (lf 204807) (lf 204807)) (node (lf 1369155862660481040) (lf 7674566187574735667212) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 990909030104334484) (lf 8389566565)) (node (node (lf 116560313360530) (lf 918836583665713206) (lf 116560313360530) (lf 116560313360530)) (node (lf 1548349) (lf 8191210135125922136086) (lf 1548349) (lf 1548349)) (lf 139103053717709) (lf 3244303)) (node (node (lf 990895282853200020) (lf 8412643151291691417676) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15369609413) (lf 7231979464182001549372) (lf 15369609413) (lf 15369609413)) (lf 1876069) (lf 3375445)) (node (node (lf 1368103) (lf 9372081028500401651824) (lf 1368103) (lf 1368103)) (lf 8707854107422429315212) (lf 7584194637) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 9371909854331165917228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 7010438366023221690382) (lf 1482805) (lf 1482805)) (lf 122610110881943) (lf 15571026104)) (node (node (lf 2214797333) (lf 1080981565829988406) (lf 2214797333) (lf 2214797333)) (node (lf 1548461) (lf 6936714450018637217824) (lf 1548461) (lf 1548461)) (lf 69825364451415) (lf 3359011)) (node (node (lf 52228882882575) (lf 9298194953222417596492) (lf 52228882882575) (lf 52228882882575)) (node (lf 127007486173379) (lf 8191327260602071187536) (lf 127007486173379) (lf 127007486173379)) (lf 108203214782563847118798918) (lf 3539291)) (node (node (lf 3959791659) (lf 1022424878290599968) (lf 3959791659) (lf 3959791659)) (lf 8781587041621250719886) (lf 16980484269) (lf 7822194193255813709854))) (node (node (node (lf 1140973581) (lf 1080962874132054068) (lf 1140973581) (lf 1140973581)) (node (lf 846776247694688404) (lf 6051252713483388846100) (lf 846776247694688404) (lf 846776247694688404)) (lf 52233044189211) (lf 139105000063164)) (node (node (lf 10671579283) (lf 8412634134196832010298) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 7969930276531855818784) (lf 17114325179) (lf 17114325179)) (lf 140202699514015) (lf 3408183)) (node (node (lf 122606218076303) (lf 8855419056655101018196) (lf 122606218076303) (lf 122606218076303)) (lf 6107537483) (lf 16175145189) (lf 3228009)) (node (node (lf 33538393350157) (lf 1022424879364341808) (lf 33538393350157) (lf 33538393350157)) (lf 6107619411) (lf 1958119) (lf 8043618172535514284062)))) (node (node (node (node (lf 1597579) (lf 9371981904228622581790) (lf 1597579) (lf 1597579)) (node (lf 12819243175) (lf 1022438074846249028) (lf 12819243175) (lf 12819243175)) (lf 102762974726248130400632852) (lf 974931)) (node (node (lf 14161207443) (lf 9371900851529957670964) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 6936714444521079078934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68725718605909) (lf 3383707)) (node (node (lf 14832607387) (lf 8486484160886587736122) (lf 14832607387) (lf 14832607387)) (node (lf 8338874188302428700867) (lf 8117396146029278461990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 5973352481) (lf 3211591)) (node (node (lf 29140078338083) (lf 9371981937213971415130) (lf 29140078338083) (lf 29140078338083)) (lf 100344827939109294114947140) (lf 1958115) (lf 3391869))) (node (node (node (lf 9740061028098951397380) (lf 7822257251347178405932) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 16174686381) (lf 7010555458514021908492) (lf 16174686381) (lf 16174686381)) (lf 65427317923927) (lf 7852564533)) (node (node (lf 84023517438318590189256710) (lf 1080966172666970166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570810925) (lf 6936696432321592819738) (lf 68723570810925) (lf 68723570810925)) (lf 1135028616763703500) (lf 3277077)) (node (node (lf 18144022454295) (lf 8855392030659290234956) (lf 18144022454295) (lf 18144022454295)) (node (lf 1630279) (lf 7674737350748855124028) (lf 1630279) (lf 1630279)) (lf 107598678076773038304280612) (lf 3490133)) (node (node (lf 15503515811) (lf 1022424876948422668) (lf 15503515811) (lf 15503515811)) (lf 44535523106831) (lf 7315693613) (lf 1144016568389681159))) (node (node (node (lf 11610988683) (lf 8855464070661142249516) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 7010483402019495477262) (lf 31339638464533) (lf 31339638464533)) (lf 999917878962176150) (lf 1007707)) (node (node (lf 5972959257) (lf 1144034160575987766) (lf 5972959257) (lf 5972959257)) (node (lf 1564735) (lf 8191093047033168429088) (lf 1564735) (lf 1564735)) (lf 69825364451359) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 9372081008709192351820) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1630405) (lf 1071984270166999206) (lf 3490145)) (node (node (lf 11611234467) (lf 1022435873407041568) (lf 11611234467) (lf 11611234467)) (lf 1712209) (lf 7584211047) (lf 7527082316872943042590))) (node (node (node (lf 3288473613) (lf 8043618184630142189620) (lf 3288473613) (lf 3288473613)) (node (lf 65425170178103) (lf 8191183112428646236180) (lf 65425170178103) (lf 65425170178103)) (lf 104576584825608357357961242) (lf 8523604031)) (node (node (lf 12550627475) (lf 9371864826031473524794) (lf 12550627475) (lf 12550627475)) (node (lf 12819308721) (lf 8191327234213792120864) (lf 12819308721) (lf 12819308721)) (lf 1144036915530023070) (lf 3522871)) (node (node (lf 7010483411371519295630) (lf 8855473099850629562452) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 13893214411) (lf 893003) (lf 3506539)) (node (node (lf 90673421238057828838834188) (lf 882808887701962812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6107586579) (lf 1974385) (lf 8855355976573503766558)))) (node (node (node (node (lf 106501) (lf 7527082324569524437036) (lf 106501) (lf 106501)) (node (lf 855780697633505422) (lf 1022435876628267088) (lf 855780697633505422) (lf 855780697633505422)) (lf 121510330785989) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 8855419039062914973748) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 8560081966206000955414) (lf 103916399648923) (lf 103916399648923)) (lf 8389369933) (lf 3260681)) (node (node (lf 12684894349) (lf 8855464078357723643962) (lf 12684894349) (lf 12684894349)) (node (lf 55531042086981) (lf 7674692308155511570480) (lf 55531042086981) (lf 55531042086981)) (lf 827491) (lf 3440973)) (node (node (lf 55528894341157) (lf 8855473108646722584676) (lf 55528894341157) (lf 55528894341157)) (lf 121510062301387) (lf 1859787) (lf 3506557))) (node (node (node (lf 1812062219) (lf 8855355984270085161004) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 8191201122429109239820) (lf 3557187619) (lf 3557187619)) (lf 52232641372183) (lf 8523800631)) (node (node (lf 117658348609682) (lf 1144026463994478646) (lf 117658348609682) (lf 117658348609682)) (node (lf 16980091067) (lf 7674638252865355120666) (lf 16980091067) (lf 16980091067)) (lf 8523604059) (lf 3326231)) (node (node (lf 34636831121431) (lf 9371909871923351961676) (lf 34636831121431) (lf 34636831121431)) (node (lf 12027736550504384708614) (lf 8191345264005464424508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1062977070778040484) (lf 3473751)) (node (node (lf 7046766631) (lf 1022424877485293588) (lf 7046766631) (lf 7046766631)) (lf 100949364644899552838074382) (lf 16175177957) (lf 1144027563506122759))) (node (node (node (lf 1171471) (lf 9371981911925203976236) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 6936804512115580141582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1777753) (lf 2056411)) (node (node (lf 50029859659795) (lf 1135033558256894006) (lf 50029859659795) (lf 50029859659795)) (node (lf 69823216672799) (lf 6936804522011184791584) (lf 69823216672799) (lf 69823216672799)) (lf 140202699612375) (lf 3440941)) (node (node (lf 88521357582479) (lf 9371927887421373104206) (lf 88521357582479) (lf 88521357582479)) (lf 1712325) (lf 62129454243941) (lf 3457381)) (node (node (lf 1532075) (lf 1022431475628900388) (lf 1532075) (lf 1532075)) (lf 7583965261) (lf 7449927759) (lf 8855247890182446678046))) (node (node (node (lf 5436219409) (lf 7600977391653600460852) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 8191210134026410508308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 122610379350171) (lf 140204511576254)) (node (node (lf 14698373275) (lf 8855364999165921312826) (lf 14698373275) (lf 14698373275)) (node (lf 12416589985) (lf 8191183121224739258404) (lf 12416589985) (lf 12416589985)) (lf 6376103969) (lf 3440955)) (node (node (lf 1318945) (lf 9372026969911710318676) (lf 1318945) (lf 1318945)) (lf 13893198019) (lf 909387) (lf 3482023)) (node (node (lf 97318390243469) (lf 1022431477239513148) (lf 97318390243469) (lf 97318390243469)) (lf 14295916691) (lf 7584161873) (lf 8043735266125826129950)))) (node (node (node (node (lf 122887) (lf 9371756731943835041836) (lf 122887) (lf 122887)) (node (lf 1071961176731336846) (lf 1130525567025397852) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 119311307415701) (lf 1859795)) (node (node (lf 10182981044251920580612) (lf 9298194940028278063156) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 7674692293861860409366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14832853205) (lf 3244301)) (node (node (lf 14832607381) (lf 9371981919621785370682) (lf 14832607381) (lf 14832607381)) (node (lf 13758931139) (lf 8191291214212866113584) (lf 13758931139) (lf 13758931139)) (lf 1876195) (lf 3408207)) (node (node (lf 125355869642914) (lf 9372081021903331885156) (lf 125355869642914) (lf 125355869642914)) (lf 8707854109071898132676) (lf 9224444023323630321834) (lf 3408255))) (node (node (node (lf 11476770955) (lf 8043735273822407524396) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 8191345237617185357836) (lf 12148170899) (lf 12148170899)) (lf 103367511432038389123694614) (lf 15638143161)) (node (node (lf 1677910037) (lf 1026937269984591926) (lf 1677910037) (lf 1677910037)) (node (lf 139100906021037) (lf 7969930273233320935450) (lf 139100906021037) (lf 139100906021037)) (lf 6376054815) (lf 3490079)) (node (node (lf 52231030448159) (lf 8486529206778466173004) (lf 52231030448159) (lf 52231030448159)) (node (lf 14430101703) (lf 8191291225207982391364) (lf 14430101703) (lf 14430101703)) (lf 61029942616103) (lf 3391835)) (node (node (lf 7046832169) (lf 846761398985261082) (lf 7046832169) (lf 7046832169)) (lf 122609439662223) (lf 16980484325) (lf 1135039055815114759))) (node (node (node (lf 10671480971) (lf 918833285130797108) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 6936651393026784149524) (lf 101716973740181) (lf 101716973740181)) (lf 1777879) (lf 8389369917)) (node (node (lf 50031738707987) (lf 1144052852273938486) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564831) (lf 8191201133424225517600) (lf 1564831) (lf 1564831)) (lf 140202699612319) (lf 3244337)) (node (node (lf 122608365609119) (lf 9372026966613175435342) (lf 122608365609119) (lf 122608365609119)) (lf 1908945) (lf 132506789404901) (lf 3424615)) (node (node (lf 1417261) (lf 846767996055027750) (lf 1417261) (lf 1417261)) (lf 131955422773452) (lf 16175194319) (lf 1080950779504148510))) (node (node (node (lf 5570207763) (lf 8412634130898297126964) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 8560289130689348747284) (lf 31339772813353) (lf 31339772813353)) (lf 9224371956933029609626) (lf 1024113)) (node (node (lf 10805797005) (lf 8486457139288823463994) (lf 10805797005) (lf 10805797005)) (node (lf 104466222547104) (lf 8191201135623248773156) (lf 104466222547104) (lf 104466222547104)) (lf 778321) (lf 3309887)) (node (node (lf 2617548835) (lf 9298194958719975735382) (lf 2617548835) (lf 2617548835)) (lf 14698504331) (lf 1007691) (lf 3473779)) (node (node (lf 130303739076749) (lf 1022438074309378108) (lf 130303739076749) (lf 130303739076749)) (lf 14698569923) (lf 1085498367919587536) (lf 8043744273325080887326))))) (node (node (node (node (node (lf 548883) (lf 8855464062964560855070) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 1022425980218163268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 48933972254741) (lf 1085497268139327664)) (node (node (lf 14161191059) (lf 8043735278220454035508) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 7010483406417541988374) (lf 34638710399003) (lf 34638710399003)) (lf 6241869901) (lf 3293443)) (node (node (lf 14832328853) (lf 8486466146488078221370) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 7969930278730879074340) (lf 13356277955) (lf 13356277955)) (lf 761937) (lf 3195205)) (node (node (lf 12013854883) (lf 8855464095949909688410) (lf 12013854883) (lf 12013854883)) (lf 44535388872717) (lf 2056429) (lf 3187075))) (node (node (node (lf 204805) (lf 1135001672419295276) (lf 204805) (lf 204805)) (node (lf 1450157) (lf 7010501415318493364236) (lf 1450157) (lf 1450157)) (lf 990910679573102740) (lf 8389566549)) (node (node (lf 1237015) (lf 954865381221548086) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 8560145016600784257046) (lf 33539064504365) (lf 33539064504365)) (lf 14832804045) (lf 3326223)) (node (node (lf 990895282853200012) (lf 8855365009061525962828) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15369674949) (lf 7674701321951836094524) (lf 15369674949) (lf 15369674949)) (lf 59930430971941) (lf 3391829)) (node (node (lf 56628540137507) (lf 138001326563388) (lf 56628540137507) (lf 56628540137507)) (lf 8707854109071898083468) (lf 7584194605) (lf 1144013269854748677))) (node (node (node (lf 1155085) (lf 8855419034664868462636) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 8191029986742780477454) (lf 33538930286629) (lf 33538930286629)) (lf 119311441649815) (lf 15571026104)) (node (node (lf 3825410069) (lf 1135024762163740726) (lf 3825410069) (lf 3825410069)) (node (lf 2072765) (lf 7010501426313609642016) (lf 2072765) (lf 2072765)) (lf 52232909938719) (lf 3424547)) (node (node (lf 52231030431767) (lf 9371981929517390020684) (lf 52231030431767) (lf 52231030431767)) (node (lf 127008023044291) (lf 8191345275000580702288) (lf 127008023044291) (lf 127008023044291)) (lf 108203214782563297027211302) (lf 3318163)) (node (node (lf 3959775267) (lf 1022425977802244128) (lf 3959775267) (lf 3959775267)) (lf 8781650092566125297806) (lf 15906480301) (lf 8043555122140730982430))) (node (node (node (lf 2214731791) (lf 1144013269854765108) (lf 2214731791) (lf 2214731791)) (node (lf 846777897163456660) (lf 6789122476433113088020) (lf 846777897163456660) (lf 846777897163456660)) (lf 52232909905947) (lf 139104999932092)) (node (node (lf 10671579275) (lf 8486421110491804434490) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 8117504229121800667168) (lf 17114325151) (lf 17114325151)) (lf 1144036915530088654) (lf 3424567)) (node (node (lf 122608365592731) (lf 9298140914424935563348) (lf 122608365592731) (lf 122608365592731)) (lf 6107553867) (lf 1908965) (lf 3359083)) (node (node (lf 33538124849165) (lf 1022438073504071728) (lf 33538124849165) (lf 33538124849165)) (lf 5839151171) (lf 17114718415) (lf 8412553054010376405022)))) (node (node (node (node (lf 1335443) (lf 9298239963929923944478) (lf 1335443) (lf 1335443)) (node (lf 11879637135) (lf 1022439174357893188) (lf 11879637135) (lf 11879637135)) (lf 102762974726246480931749908) (lf 974899)) (node (node (lf 12013756563) (lf 8043744285419708792884) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 7010501420816051503126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68725718605901) (lf 3178761)) (node (node (lf 10805747853) (lf 8855419042361449857082) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 8117423167627042734118) (lf 1613893) (lf 1613893)) (lf 729121) (lf 3227975)) (node (node (lf 55528357404707) (lf 9298239996915272777818) (lf 55528357404707) (lf 55528357404707)) (lf 100344827885064449117683724) (lf 2056431) (lf 3416479))) (node (node (node (lf 1006739467) (lf 8855274919476792344620) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 8191147079233580695564) (lf 1466419) (lf 1466419)) (lf 52232775720983) (lf 7852433461)) (node (node (lf 84023517546404981246148614) (lf 1135009369000722486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107381) (lf 7674566195271317061658) (lf 12685107381) (lf 12685107381)) (lf 1826911) (lf 3326229)) (node (node (lf 18144022454287) (lf 9298113888429124780108) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630687948871) (lf 7969930291925018607676) (lf 56630687948871) (lf 56630687948871)) (lf 107598678076771388835266596) (lf 3359063)) (node (node (lf 15436406946) (lf 846754801915494414) (lf 15436406946) (lf 15436406946)) (lf 52232104501263) (lf 8389501005) (lf 1144026463994478597))) (node (node (node (lf 13758472331) (lf 9298185928430976794668) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 7674566188674247294990) (lf 33538661720085) (lf 33538661720085)) (lf 972895731106496662) (lf 1007675)) (node (node (lf 5973155865) (lf 1080989262411497526) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148511) (lf 6789149504627947126816) (lf 34638576148511) (lf 34638576148511)) (lf 69825364418639) (lf 3211559)) (node (node (lf 88521357615255) (lf 8043744299713359953998) (lf 88521357615255) (lf 88521357615255)) (lf 1712327) (lf 1044962122311188646) (lf 3514795)) (node (node (lf 12550774955) (lf 1044959918857977888) (lf 12550774955) (lf 12550774955)) (lf 5436465229) (lf 8523751535) (lf 7822230222052832739358))) (node (node (node (lf 5435957261) (lf 8412553066105004310580) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 8191201126827155750932) (lf 31339772698647) (lf 31339772698647)) (lf 104576584825608357357895706) (lf 115457101795695841518534718)) (node (node (lf 14698111123) (lf 8043708259921224646714) (lf 14698111123) (lf 14698111123)) (node (lf 12819308705) (lf 8191345248612301635616) (lf 12819308705) (lf 12819308705)) (lf 1144036915261587614) (lf 3277113)) (node (node (lf 8191210140627843104918) (lf 9298194957620464107604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13758980291) (lf 892971) (lf 3539307)) (node (node (lf 103915728511147) (lf 1022424880169648188) (lf 103915728511147) (lf 103915728511147)) (lf 14430150867) (lf 7584211049) (lf 9371864810638310735902)))) (node (node (node (node (lf 172037) (lf 7822230229749414133804) (lf 172037) (lf 172037)) (node (lf 1071961176731369638) (lf 1022438075651555408) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 121510330785941) (lf 2056419)) (node (node (lf 46732801122323) (lf 9371927873127721943092) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276699) (lf 6936804516513626652694) (lf 105015911276699) (lf 105015911276699)) (lf 68725718556749) (lf 3326217)) (node (node (lf 14832377997) (lf 9371972912422530613306) (lf 14832377997) (lf 14832377997)) (node (lf 11953868503918561476612) (lf 8191201142220318539824) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 843875) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 9298194966416557129828) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 112713566560397) (lf 1859755) (lf 3539325))) (node (node (node (lf 2885902347) (lf 9371864818334892130348) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 8191210129628363997196) (lf 3959873587) (lf 3959873587)) (lf 103367511432038939215151174) (lf 7986798679)) (node (node (lf 14362534034) (lf 1080977167783411766) (lf 14362534034) (lf 14362534034)) (node (lf 103916399665325) (lf 6936804518712649908250) (lf 103916399665325) (lf 103916399665325)) (lf 6376087583) (lf 3162395)) (node (node (lf 52229017165847) (lf 8855419052257054507084) (lf 52229017165847) (lf 52229017165847)) (node (lf 12027736550504854511622) (lf 7969930293024530235454) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1044961022799544484) (lf 3490135)) (node (node (lf 3288670245) (lf 846759199962005526) (lf 3288670245) (lf 3288670245)) (lf 114912858300559) (lf 16980517101) (lf 1144030862041055237))) (node (node (node (lf 43432789811215) (lf 9298239971626505338924) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568007182266614972436) (lf 7674692289463813898254) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5973401685) (lf 2056379)) (node (node (lf 32437673615371) (lf 1144040757645852726) (lf 32437673615371) (lf 32437673615371)) (node (lf 1432213954964668446) (lf 7010591498306157215776) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 122610245099679) (lf 3457325)) (node (node (lf 105014166282391) (lf 9298194954321929224270) (lf 105014166282391) (lf 105014166282391)) (lf 1777861) (lf 62129454227497) (lf 3506533)) (node (node (lf 1400971) (lf 1022435873675477028) (lf 1400971) (lf 1400971)) (lf 14027448525) (lf 8523735119) (lf 9371756724247253647390))) (node (node (node (lf 1204243) (lf 7822338320538517733428) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8191237155624174780436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 122610245001371) (lf 1148555359906676926)) (node (node (lf 120409073901723) (lf 9371873833230728282170) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295642878112) (lf 7010609514903689986084) (lf 855787295642878112) (lf 855787295642878112)) (lf 6376071249) (lf 3473723)) (node (node (lf 2214846481) (lf 9372081013107238862932) (lf 2214846481) (lf 2214846481)) (lf 14698537163) (lf 909355) (lf 3359091)) (node (node (lf 103915728511117) (lf 972880880249536572) (lf 103915728511117) (lf 103915728511117)) (lf 14698602707) (lf 7584161841) (lf 8412670147600688250910)))) (node (node (node (node (lf 188423) (lf 918828887084285996) (lf 188423) (lf 188423)) (node (lf 1071961176328683662) (lf 1044959922884509788) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 990910679573217476) (lf 1859763)) (node (node (lf 12147925139) (lf 9298239976024551850036) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150619963546) (lf 8191201127926667378710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 139103053766861) (lf 3293453)) (node (node (lf 14832607373) (lf 9298239979323086733370) (lf 14832607373) (lf 14832607373)) (node (lf 14295802051) (lf 8560289146082511536176) (lf 14295802051) (lf 14295802051)) (lf 1892579) (lf 3440975)) (node (node (lf 125356406513826) (lf 9298240003512342544486) (lf 125356406513826) (lf 125356406513826)) (lf 8117504253868195217548) (lf 1941613) (lf 3441023))) (node (node (node (lf 13624254603) (lf 8855392013067104190508) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 6936642382528994508814) (lf 12550824099) (lf 12550824099)) (lf 122610110882003) (lf 1900760)) (node (node (lf 2214797335) (lf 1080980466318344246) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 8191291202118238208026) (lf 16980091067) (lf 16980091067)) (lf 8523604047) (lf 3522847)) (node (node (lf 17044242358287) (lf 8855464088253328293964) (lf 17044242358287) (lf 17044242358287)) (node (lf 15503843527) (lf 8191345268403510935620) (lf 15503843527) (lf 15503843527)) (lf 65427989127239) (lf 3440987)) (node (node (lf 7046897705) (lf 1022424877887946778) (lf 7046897705) (lf 7046897705)) (lf 131406606491791) (lf 15906676941) (lf 1144046255204073477))) (node (node (node (lf 113810124955787) (lf 954862082686631988) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 7010438369321756573716) (lf 99517816152213) (lf 99517816152213)) (lf 1777877) (lf 114852565098911132447113276)) (node (node (lf 50031738707979) (lf 7600977394952135344186) (lf 50031738707979) (lf 50031738707979)) (node (lf 2089151) (lf 7674701306558673305632) (lf 2089151) (lf 2089151)) (lf 140202699579599) (lf 3375413)) (node (node (lf 87421577519247) (lf 9372081009808703979598) (lf 87421577519247) (lf 87421577519247)) (lf 1908953) (lf 15638257893) (lf 3457383)) (node (node (lf 33538124898317) (lf 1022424878693253158) (lf 33538124898317) (lf 33538124898317)) (lf 1728595) (lf 1974511) (lf 1144001175226859550))) (node (node (node (lf 1812127763) (lf 8855355988668131672116) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813337) (lf 6936669408524805292054) (lf 31339772813337) (lf 31339772813337)) (lf 9224362949183415074970) (lf 3162371)) (node (node (lf 12684894363) (lf 8855392020763685584954) (lf 12684894363) (lf 12684894363)) (node (lf 104465954111648) (lf 7231979450987862016036) (lf 104465954111648) (lf 104465954111648)) (lf 778273) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 9371981935014948159574) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1679437) (lf 614443) (lf 3506547)) (node (node (lf 130304812884109) (lf 999902478013808700) (lf 130304812884109) (lf 130304812884109)) (lf 14698569875) (lf 1085498367919587504) (lf 9371909846634584522782))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371972897029367824414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1022431477776384068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 51132995510293) (lf 958547)) (node (node (lf 10403111059) (lf 8412670159695316156468) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 8191075027137100775446) (lf 33539064422427) (lf 33539064422427)) (lf 8389369947) (lf 3416479)) (node (node (lf 12684845197) (lf 9371909862027747311674) (lf 12684845197) (lf 12684845197)) (node (lf 14161584323) (lf 8117504231320823922724) (lf 14161584323) (lf 14161584323)) (lf 761889) (lf 3342661)) (node (node (lf 12013887651) (lf 9371972930014716657754) (lf 12013887651) (lf 12013887651)) (lf 51132727140365) (lf 1941707) (lf 3219847))) (node (node (node (lf 204817) (lf 1144008871808253996) (lf 204817) (lf 204817)) (node (lf 16174686381) (lf 7674584201973245181964) (lf 16174686381) (lf 16174686381)) (lf 1761367) (lf 8389566517)) (node (node (lf 47832447049751) (lf 981886979388424246) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723570860085) (lf 8560226081394077073430) (lf 68723570860085) (lf 68723570860085)) (lf 16980353237) (lf 3178773)) (node (node (lf 990895282853150860) (lf 9371873843126332932172) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125908377247941) (lf 8117423179721670639676) (lf 125908377247941) (lf 125908377247941)) (lf 57731139018789) (lf 3424597)) (node (node (lf 10847144904496058220550) (lf 1022407284762116108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1695823) (lf 8389501029) (lf 1144013269854748679))) (node (node (node (lf 9887652990688889487364) (lf 9298140892434703007788) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 6936669404126758780942) (lf 33538930286613) (lf 33538930286613)) (lf 122609976533143) (lf 1024123)) (node (node (lf 5972893717) (lf 1144031961552699446) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 7674584212968361459744) (lf 16980091061) (lf 16980091061)) (lf 69825364451407) (lf 3457315)) (node (node (lf 52231030431759) (lf 9298239989218691383372) (lf 52231030431759) (lf 52231030431759)) (node (lf 127008023109831) (lf 8560289163674697580624) (lf 127008023109831) (lf 127008023109831)) (lf 128108608413863) (lf 3440993)) (node (node (lf 3959775243) (lf 936836690067718176) (lf 3959775243) (lf 3959775243)) (lf 8781650092566125265038) (lf 9298240007367613317292) (lf 8855211861385427648542))) (node (node (node (lf 5435957263) (lf 7527109350565335220276) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 6936696429023057936404) (lf 34638441930791) (lf 34638441930791)) (lf 52232909840411) (lf 1139548160517701820)) (node (node (lf 12550660251) (lf 8855355991966666555450) (lf 12550660251) (lf 12550660251)) (node (lf 12819341497) (lf 8191291205416773091360) (lf 12819341497) (lf 12819341497)) (lf 1004422578034032798) (lf 3473719)) (node (node (lf 122606218043535) (lf 8855464092651374805076) (lf 122606218043535) (lf 122606218043535)) (lf 6107521091) (lf 1974505) (lf 3391851)) (node (node (lf 90673421238059478307651620) (lf 846777891659677752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5839151123) (lf 2089199) (lf 8486340030305348829214)))) (node (node (node (node (lf 1597587) (lf 9372026940224896368670) (lf 1597587) (lf 1597587)) (node (lf 12819243151) (lf 1044959921273897028) (lf 12819243151) (lf 12819243151)) (lf 121510599237843) (lf 811091)) (node (node (lf 14161240211) (lf 9371909858729212428340) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 8117315072439892623382) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6241820749) (lf 3211529)) (node (node (lf 12684894357) (lf 9371927876426256826426) (lf 12684894357) (lf 12684894357)) (node (lf 55530505150531) (lf 7010609521500759752752) (lf 55530505150531) (lf 55530505150531)) (lf 663585) (lf 3342663)) (node (node (lf 55528894275619) (lf 9372026973210245202010) (lf 55528894275619) (lf 55528894275619)) (lf 100344827939109294114947084) (lf 1958091) (lf 3441021))) (node (node (node (lf 1812045835) (lf 9371783753541599313964) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 7010609501709550452748) (lf 3691421747) (lf 3691421747)) (lf 48934106488855) (lf 8523800679)) (node (node (lf 118208171532435) (lf 1144016568389681206) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685107373) (lf 7969714100451206758426) (lf 12685107373) (lf 12685107373)) (lf 6376087639) (lf 3162391)) (node (node (lf 52229017165851) (lf 9371900864724097204300) (lf 52229017165851) (lf 52229017165851)) (node (lf 12027664488512300269574) (lf 8191291220809935880252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 128108474179749) (lf 3408215)) (node (node (lf 2751782949) (lf 1022424877082640398) (lf 2751782949) (lf 2751782949)) (lf 100949364644900102929465414) (lf 8389500973) (lf 1144026463994478599))) (node (node (node (lf 13758734477) (lf 9371972904725949218860) (lf 13758734477) (lf 13758734477)) (node (lf 64325524299797) (lf 8191075022739054264334) (lf 64325524299797) (lf 64325524299797)) (lf 999917878962077846) (lf 2072827)) (node (node (lf 1269787) (lf 1144039658134208566) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 6936723457217891975200) (lf 69823216705591) (lf 69823216705591)) (lf 69825364418591) (lf 3227943)) (node (node (lf 88521357615247) (lf 9371909873022863589454) (lf 88521357615247) (lf 88521357615247)) (lf 1777863) (lf 1071983720075411622) (lf 3375461)) (node (node (lf 11611234443) (lf 1022420480512458788) (lf 11611234443) (lf 11611234443)) (lf 62127843434573) (lf 7584211023) (lf 8043591150937750011934))) (node (node (node (lf 3288604689) (lf 8855274923874838855732) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 7231979442191768993812) (lf 34638307581975) (lf 34638307581975)) (lf 104576584816600607743361050) (lf 140204511707358)) (node (node (lf 12550627467) (lf 8412643141396086767674) (lf 12550627467) (lf 12550627467)) (node (lf 12685090993) (lf 7010555471708161441828) (lf 12685090993) (lf 12685090993)) (lf 6376104025) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 9371981933915436531796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14698520779) (lf 909411) (lf 3285391)) (node (node (lf 95119232770189) (lf 891816086956720188) (lf 95119232770189) (lf 95119232770189)) (lf 14698586323) (lf 62129856913489) (lf 8043708244528061857822)))) (node (node (node (node (lf 303109) (lf 8043591158634331406380) (lf 303109) (lf 303109)) (node (lf 1071953479747289230) (lf 1044959922079203408) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 121510599237829) (lf 2056403)) (node (node (lf 46732801155093) (lf 8855464075059188760628) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 8117396137233185439766) (lf 102816351084699) (lf 102816351084699)) (lf 121510733455565) (lf 3178765)) (node (node (lf 14832607393) (lf 8855473085556978401338) (lf 14832607393) (lf 14832607393)) (node (lf 11953940561512599404548) (lf 8560136023695180660784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 811075) (lf 3490125)) (node (node (lf 125905692565667) (lf 9298240002412830916708) (lf 125905692565667) (lf 125905692565667)) (lf 130306960629957) (lf 2056363) (lf 3359103))) (node (node (node (lf 9597722763) (lf 9371873825534146887724) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 8191237151226128269324) (lf 12550840499) (lf 12550840499)) (lf 103367511432038939215151126) (lf 7986798647)) (node (node (lf 14362591383) (lf 1135020364117164086) (lf 14362591383) (lf 14362591383)) (node (lf 12685107381) (lf 8191201130125690634266) (lf 12685107381) (lf 12685107381)) (lf 6376054863) (lf 3277083)) (node (node (lf 34636831121423) (lf 9298140910026889052236) (lf 34636831121423) (lf 34636831121423)) (node (lf 13893165251) (lf 8117504245614475083838) (lf 13893165251) (lf 13893165251)) (lf 1062975421309026468) (lf 3539287)) (node (node (lf 7046766629) (lf 1022424877619511318) (lf 7046766629) (lf 7046766629)) (lf 122609573945487) (lf 16175177933) (lf 1144030862041055239))) (node (node (node (lf 9961376916589078724614) (lf 9372026947921477763116) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025196665124454420) (lf 8191201123528620867598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 5973385241) (lf 8389566557)) (node (node (lf 50029859659787) (lf 1135039055815114806) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564859) (lf 7674692299359418548256) (lf 1564859) (lf 1564859)) (lf 140202699612367) (lf 3522861)) (node (node (lf 122606352326807) (lf 9371981930616901648462) (lf 122606352326807) (lf 122606352326807)) (lf 1908933) (lf 1621353597059760168) (lf 3539301)) (node (node (lf 12550758563) (lf 1022438072698765348) (lf 12550758563) (lf 12550758563)) (lf 132505178595533) (lf 16175194343) (lf 954849988058726430))) (node (node (node (lf 1543675923) (lf 7896125296833490157620) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 7969930269934786052116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9224371956933029675210) (lf 1040509)) (node (node (lf 8043618172539877081226) (lf 8043735281518988918842) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466222612656) (lf 7674692301558441803812) (lf 104466222612656) (lf 104466222612656)) (lf 778329) (lf 3506491)) (node (node (lf 1297054836638023696) (lf 8855419057754612645974) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 13893197963) (lf 811083) (lf 3391859)) (node (node (lf 130304812916909) (lf 1022435875286089788) (lf 130304812916909) (lf 130304812916909)) (lf 14430134467) (lf 7583965233) (lf 8855392005370522796062)))) (node (node (node (node (lf 319495) (lf 954857684640120876) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 8191020978444014092300) (lf 1450033) (lf 1450033)) (lf 990910679573217428) (lf 1728691)) (node (node (lf 14295408787) (lf 9372026952319524274228) (lf 14295408787) (lf 14295408787)) (node (lf 9224218816401005428890) (lf 7231979443291280621590) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14832853197) (lf 3326221)) (node (node (lf 846764701211852940) (lf 9372026955618059157562) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 117111747289283) (lf 8191201146618365050936) (lf 117111747289283) (lf 117111747289283)) (lf 1859779) (lf 3457359)) (node (node (lf 1026919682631049378) (lf 9372026979807314968678) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8707800064226900869260) (lf 7584194661) (lf 3473791))) (node (node (node (lf 10403045515) (lf 9298113870836938735660) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 5903633721598635327502) (lf 12550824083) (lf 12550824083)) (lf 119311441748167) (lf 1900728)) (node (node (lf 3825410071) (lf 1135023662652096566) (lf 3825410071) (lf 3825410071)) (node (lf 1548469) (lf 8191345245313766752282) (lf 1548469) (lf 1548469)) (lf 6375989279) (lf 3211553)) (node (node (lf 34636696870927) (lf 9371972922318135263308) (lf 34636696870927) (lf 34636696870927)) (node (lf 15503909063) (lf 8191291226307494019142) (lf 15503909063) (lf 15503909063)) (lf 65427989127207) (lf 3473755)) (node (node (lf 1400875) (lf 1022408385615937568) (lf 1400875) (lf 1400875)) (lf 8781650092566125297862) (lf 15906676909) (lf 1144046255204073479))) (node (node (node (lf 13892837519) (lf 981883680853508148) (lf 13892837519) (lf 13892837519)) (node (lf 101716973625493) (lf 8191029990041315360788) (lf 101716973625493) (lf 101716973625493)) (lf 1794139) (lf 139104127525053)) (node (node (lf 10404224882845061103626) (lf 7896125300132025040954) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114325151) (lf 7969849211738563002400) (lf 17114325151) (lf 17114325151)) (lf 122609976598687) (lf 3424565)) (node (node (lf 105014032031895) (lf 9371909876321398472788) (lf 105014032031895) (lf 105014032031895)) (lf 1663051) (lf 16175145191) (lf 3506535)) (node (node (lf 33538393350181) (lf 1022431475763118118) (lf 33538393350181) (lf 33538393350181)) (lf 5839167571) (lf 17114718439) (lf 7527109338470707314718))) (node (node (node (lf 10134659219) (lf 9371864822732938641460) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445192728) (lf 6125039690877872898070) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 9224371956382669815962) (lf 3195139)) (node (node (lf 14832378011) (lf 9371900854828492554298) (lf 14832378011) (lf 14832378011)) (node (lf 103366442483872) (lf 8117423166527531106340) (lf 103366442483872) (lf 103366442483872)) (lf 6241853521) (lf 3547567)) (node (node (lf 11208532131) (lf 9298239994716249522262) (lf 11208532131) (lf 11208532131)) (lf 51132458688581) (lf 109412288176133264657432618) (lf 3539315)) (node (node (lf 6936768500368374268044) (lf 1044938474623098940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8043744303020015894674) (lf 8892402629997261095088) (lf 8412697169198452523038))))) (node (node (node (node (node (lf 1335435) (lf 9298194927933650157598) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1022435875822960708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 102762974726248130400632900) (lf 958515)) (node (node (lf 12013723795) (lf 8855392017465150701620) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 6789140491931134230550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51133398294605) (lf 3514795)) (node (node (lf 14832328845) (lf 8412697184591615311930) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 8191291207615796346916) (lf 14161600707) (lf 14161600707)) (lf 729169) (lf 3162439)) (node (node (lf 1351717) (lf 8855473103149164445786) (lf 1351717) (lf 1351717)) (lf 51132458639373) (lf 1941675) (lf 3375485))) (node (node (node (lf 335897) (lf 7527109346167288709164) (lf 335897) (lf 335897)) (node (lf 1974449) (lf 8191093036038052151308) (lf 1974449) (lf 1974449)) (lf 52232775721043) (lf 7852564565)) (node (node (lf 84022336846697872777953286) (lf 1026922976333217846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723570860077) (lf 8191345243114743496726) (lf 68723570860077) (lf 68723570860077)) (lf 16980353229) (lf 3195157)) (node (node (lf 1302559) (lf 8043735291414593568844) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839618) (lf 8191210156016643063868) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 107598678076773038304280644) (lf 3473749)) (node (node (lf 10847144912192706764806) (lf 846753702403866636) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 52232238784583) (lf 7315693645) (lf 1144016568389681157))) (node (node (node (lf 9887797105876965343236) (lf 9371927868729675431980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 6936696425724523053070) (lf 64325524332597) (lf 64325524332597)) (lf 999917878962176198) (lf 1040507)) (node (node (lf 3825475609) (lf 1080983764853276726) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 7969732118148251156512) (lf 16980091053) (lf 16980091053)) (lf 52232909873183) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 9372026965513663807564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865442498) (lf 8191345279398627213400) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1071984270166999238) (lf 3473761)) (node (node (lf 1417387) (lf 1022431475360464928) (lf 1417387) (lf 1417387)) (lf 8781650092016033906830) (lf 1957999) (lf 9371720695450234617886))) (node (node (node (lf 2214731789) (lf 7822257255745224917044) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930775) (lf 8191093040436098662420) (lf 34638441930775) (lf 34638441930775)) (lf 104576584825608357357961290) (lf 2089087)) (node (node (lf 14698143899) (lf 9298077849736501100602) (lf 14698143899) (lf 14698143899)) (node (lf 12819341489) (lf 8117540257918819696672) (lf 12819341489) (lf 12819341489)) (lf 1144036915530088606) (lf 3506487)) (node (node (lf 122608365592719) (lf 9371972926716181774420) (lf 122608365592719) (lf 122608365592719)) (lf 6107521035) (lf 893027) (lf 3457387)) (node (node (lf 90673421238059478307651596) (lf 855787289937690684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6107586627) (lf 1958095) (lf 8855274911780210950174)))) (node (node (node (node (lf 106663500726410) (lf 9372080983420424912926) (lf 106663500726410) (lf 106663500726410)) (node (lf 16040583345) (lf 1022431477910601798) (lf 16040583345) (lf 16040583345)) (lf 119311307530389) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 8412697181293080428596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 7674638250666331865110) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389369941) (lf 3227913)) (node (node (lf 14832378005) (lf 8486529196882861523002) (lf 14832378005) (lf 14832378005)) (node (lf 55531042021443) (lf 7231970450385677025328) (lf 55531042021443) (lf 55531042021443)) (lf 12986931216839938277408) (lf 3375437)) (node (node (lf 55528894308389) (lf 9372081016405773746266) (lf 55528894308389) (lf 55528894308389)) (lf 100344827939107644646129676) (lf 1958059) (lf 3473789))) (node (node (node (lf 2885787659) (lf 8043699245025388494892) (lf 2885787659) (lf 2885787659)) (node (lf 3959857203) (lf 7674692288364302270476) (lf 3959857203) (lf 3959857203)) (lf 65427317907527) (lf 8523800663)) (node (node (lf 10604437650) (lf 1080976068271767606) (lf 10604437650) (lf 10604437650)) (node (lf 1548475) (lf 6936714446720102334490) (lf 1548475) (lf 1548475)) (lf 6376087631) (lf 3211543)) (node (node (lf 18144022421519) (lf 9298122895628379537484) (lf 18144022421519) (lf 18144022421519)) (node (lf 12027736546106338197510) (lf 8560226102284798001212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1062977070778040516) (lf 3424599)) (node (node (lf 3288670247) (lf 846758100450377748) (lf 3288670247) (lf 3288670247)) (lf 100949364644900102929465358) (lf 7315497005) (lf 1144027563506122757))) (node (node (node (lf 112161729912970) (lf 9298194935630231552044) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 6936714440123032567822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 999917328870719638) (lf 2089211)) (node (node (lf 32437673615379) (lf 1080990361923141686) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823216705567) (lf 7010510433512864399392) (lf 69823216705567) (lf 69823216705567)) (lf 122610245099727) (lf 3375405)) (node (node (lf 122606352326811) (lf 8855419053356566134862) (lf 122606352326811) (lf 122606352326811)) (lf 1908935) (lf 1908841) (lf 3424613)) (node (node (lf 1400995) (lf 1022424878559035428) (lf 1400995) (lf 1400995)) (lf 7583965263) (lf 8523735143) (lf 8412526032412612132894))) (node (node (node (lf 5436088337) (lf 9371783757939645825076) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 8117423157731438084116) (lf 65425170161703) (lf 65425170161703)) (lf 104576584825607806998102042) (lf 140204511707326)) (node (node (lf 14698111115) (lf 8486430117691059191866) (lf 14698111115) (lf 14698111115)) (node (lf 12685090977) (lf 8191147092427720228900) (lf 12685090977) (lf 12685090977)) (lf 778333) (lf 3391803)) (node (node (lf 8191210140627843072142) (lf 9298239993616737894484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13758980235) (lf 1007727) (lf 3457393)) (node (node (lf 103915460059277) (lf 936852083230507068) (lf 103915460059277) (lf 103915460059277)) (lf 14295916739) (lf 62129856913457) (lf 9371873817837565493278)))) (node (node (node (node (lf 565253) (lf 8855247897879028072492) (lf 565253) (lf 565253)) (node (lf 1071961176731369614) (lf 1022438076188426328) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 121510599237781) (lf 2056371)) (node (node (lf 10182836929063844724740) (lf 9371972909123995729972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 7010609507207108591638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 139103053766869) (lf 3195149)) (node (node (lf 14832279693) (lf 9298194943326812946490) (lf 14832279693) (lf 14832279693)) (node (lf 11953940565910645915652) (lf 7674728336952530599984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 811043) (lf 3359055)) (node (node (lf 98967590576290) (lf 9372026978707803340900) (lf 98967590576290) (lf 98967590576290)) (lf 130305886822541) (lf 1663147) (lf 3383707))) (node (node (node (lf 10403029131) (lf 7896161321232462676012) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 8191291194421656813580) (lf 12148170915) (lf 12148170915)) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 117658348609682) (lf 1144027563506122806) (lf 117658348609682) (lf 117658348609682)) (node (lf 12685107373) (lf 7674737332057157451802) (lf 12685107373) (lf 12685107373)) (lf 8523604055) (lf 3408159)) (node (node (lf 52229017165839) (lf 9371927886321861476428) (lf 52229017165839) (lf 52229017165839)) (node (lf 14430036163) (lf 8191291221909447508030) (lf 14430036163) (lf 14430036163)) (lf 65428391796839) (lf 3359067)) (node (node (lf 3825606697) (lf 999881587292880918) (lf 3825606697) (lf 3825606697)) (lf 122609439694991) (lf 16175177901) (lf 1135039055815114757))) (node (node (node (lf 81605370651179753903570950) (lf 9372080991117006307372) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740197) (lf 8191210130727875624974) (lf 101716973740197) (lf 101716973740197)) (lf 14564384981) (lf 8389566525)) (node (node (lf 50031738740763) (lf 1144046255204073526) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 7969840204539308245024) (lf 12819325087) (lf 12819325087)) (lf 122610245034143) (lf 3211569)) (node (node (lf 122606352326799) (lf 9298239990318203011150) (lf 122606352326799) (lf 122606352326799)) (lf 1777873) (lf 1621357445551800360) (lf 3408231)) (node (node (lf 12550758539) (lf 1044959919126413348) (lf 12550758539) (lf 12550758539)) (lf 16174948557) (lf 17114734831) (lf 981871586225602590))) (node (node (node (lf 1812111379) (lf 8043699249423435006004) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 8191291198819703324692) (lf 1515577) (lf 1515577)) (lf 9224371956933029675162) (lf 1040497)) (node (node (lf 10805797013) (lf 8412670162993851039802) (lf 10805797013) (lf 10805797013)) (node (lf 104466222612640) (lf 8117414159328276348964) (lf 104466222612640) (lf 104466222612640)) (lf 6376071201) (lf 3522875)) (node (node (lf 1319071) (lf 9371927891819419615318) (lf 1319071) (lf 1319071)) (lf 14698504387) (lf 811051) (lf 3424627)) (node (node (lf 103915460010125) (lf 990895278759051324) (lf 103915460010125) (lf 103915460010125)) (lf 14430134419) (lf 111225344864161882050265136) (lf 9371900839435329765406)))) (node (node (node (node (lf 581639) (lf 981879282806997036) (lf 581639) (lf 581639)) (node (lf 1369121227708629008) (lf 6936696424625011425292) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 972894631594852500) (lf 137454121795762)) (node (node (lf 14295670933) (lf 9372080995515052818484) (lf 14295670933) (lf 14295670933)) (node (lf 9224227823600260169882) (lf 8117423158830949711894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980353243) (lf 3211535)) (node (node (lf 990879889287708812) (lf 9372080998813587701818) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125908377182403) (lf 8117423177522647384120) (lf 125908377182403) (lf 125908377182403)) (lf 1859747) (lf 3490127)) (node (node (lf 125356406571173) (lf 9372081023002843512934) (lf 125356406571173) (lf 125356406571173)) (lf 8707854109071898132620) (lf 8389533805) (lf 3506559))) (node (node (node (lf 13624270987) (lf 9371900847131911159852) (lf 13624270987) (lf 13624270987)) (node (lf 837768498751226002) (lf 6936651389728249266190) (lf 837768498751226002) (lf 837768498751226002)) (lf 119311441748119) (lf 1769656)) (node (node (lf 5972893719) (lf 1144030862041055286) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 6789140497428692369440) (lf 16980091061) (lf 16980091061)) (lf 8523603999) (lf 3277089)) (node (node (lf 34636696838159) (lf 8855473095452583051340) (lf 34636696838159) (lf 34636696838159)) (node (lf 118211393151171) (lf 8117540284307098763344) (lf 118211393151171) (lf 118211393151171)) (lf 57731273252903) (lf 3490139)) (node (node (lf 3020251171) (lf 846764697520144416) (lf 3020251171) (lf 3020251171)) (lf 8191291231262545068174) (lf 16980484301) (lf 1144052852273938439))) (node (node (node (lf 113260302033034) (lf 1026919677798301748) (lf 113260302033034) (lf 113260302033034)) (node (lf 846777897163571348) (lf 6936669407425293664276) (lf 846777897163571348) (lf 846777897163571348)) (lf 52233044189267) (lf 139105000063196)) (node (node (lf 10404368998033136959498) (lf 8043699252721969889338) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819325087) (lf 8191210140623480274976) (lf 12819325087) (lf 12819325087)) (lf 140202699579551) (lf 3473717)) (node (node (lf 122606218076311) (lf 8412697198885266473044) (lf 122606218076311) (lf 122606218076311)) (lf 5302231115) (lf 1908967) (lf 3178857)) (node (node (lf 26941055082509) (lf 846773493613166640) (lf 26941055082509) (lf 26941055082509)) (lf 6107603027) (lf 16040911055) (lf 7822257243650597011486))) (node (node (node (lf 10403094675) (lf 9298086853637220974644) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 6789122477532624715798) (lf 1515701) (lf 1515701)) (lf 1810525) (lf 3227907)) (node (node (lf 10403094669) (lf 8043744288718243676218) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 8191210142822503530532) (lf 4765294659) (lf 4765294659)) (lf 761945) (lf 3359043)) (node (node (lf 11476967587) (lf 9372026971011221946454) (lf 11476967587) (lf 11476967587)) (lf 42336231399437) (lf 1958125) (lf 3252619)) (node (node (lf 8707709976289488486564) (lf 1044959920737026108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1744981) (lf 1085498367919390896) (lf 8855419026968287068190))))))
set_option maxRecDepth 524288 in
private def p20478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175e32785d698470f546114c1f8b6a307a5e6c5c317992d963298b6497d7194c5f54bbb8c9a2eea331c64d0cc52ece3288bb29733194c5cc46718c9e19c2337c64f0cdd19b6327866c8ce7193c33944798ca211e223bc65108ed0a7e329829e88fb194423e44758ca211d223dc65108f51d96328876486131474184454d8a361532298c5190a6114ce28c85328a97146c2a545498a3615222a3c51b0a8d0a5e32982968533194c14c429b8ca60a6a14ec653053914d628c85348ccb193433246618c9a198232fc64d0cbd309e3228c26892b194424a4c058b6230125eec65117b92d6615380d70dda2d6233dc67b000930d633a88d69867164c0eb81d50c3e30c61fa83f7001d2b5e6188ad50a0e2b5a618c50d0a162caa617c5930b2201045da4c2d824a04841d9c037009d00fe1d9803f00bd30ae2b0863a985316a40c881e4984f1924323898e875f0d7c1e583ae8a5f2de42974c2588ae18fa1bac3eb083d016e1ba805b0081308e2ec8369078530861f6861e983f17641ea85fe983b116c31d4c1b8452081a13ec0c304f93066288874d0db614a4127854f182f09dc31e4c158c42169428886450e9a1b6c3c3852b04aa101432d46e38c6e02943c086e304e5304e36f86d38ee21b4a608c36316b507ae0f58598981f15742ea85fa8e3b1dc438e4c0d847e187a605c24f0ea31d443b886de9813079456ec74f0f021b4256dcadb0a0e2b725c6cb8d0c21175e2eb866e980f2e841c44bf38bb62fca602c51918091d663ac87810e3530162b0852e9807115c2234c018ee21d425ffc5cf0a811a3e3bf868f0051258e3a787810f191ab63c186ac8eeb1e2c3ba86108d4f1e14353494d90320a94416494b895a12bc258894c926b24d44bb84b512a124d625b84bb12951af635e8481090624aa35ec935091a258a34bc1750d7a1a5a5fec62d0c6a23625fdc7810dc52fe631487778f021ddc3084bab8c5a173c225844909560ca43358bab0a812ea63198433175215025fbc7850d2d2fd602e84e697e717e45f8c3570c751abe34b87850d5d2fbe2ed821697db0c1c181841a97d703945b2c2b716c92ede11e823b176d1d8e32785e50ec52f6e324823301ae2ddc23486f78dee1bf43a04b4b8c6e2f6a24bc651092d1cbe3c0872e8ecb0fb45a543cd8b9a0f342be876507591c7e3a5871e97d31bf437b475b8ee21d6a5d3c64b059a2e9a5f3c64b04660b2c1434be5970e1e1a5f1c3e1095a119a5f0c64b01ae12cc2354bdf855e03c45e847178f2e1c5a2a1c5130a852f762c8861908f52f6e052827497b30cac2a04bd7863a003a5ddc5b30cc12d4e1b48398892b0db41f6849508f52d3e3298b4f053a2d4c11d823d17751ace3c186b28d7f1afc348c69100512d3e329859703aa075c5a747658eca1e2c38c4bd587c210d25e9c5b50bf12ee62ed85fe8ecf1d9c2be47898ca6187411d823d177211f2342c6850f112f4632981d105aa0a6a5e7c1d10b312f0e5e1872e85c3194c17085e50ce51d262e18748979b072c15b8749809a080a39bc7970e6d198e25286628d0f1a1c3a44bcb810a02da5e4c45308692f1e1f783f1001d2f162ec859897871e043cd4bc186ea0dc4007476385c219ba344c6890ec615f25aac22705f11cfe39f8b55171d2efe343873e977b1e2c39c4bbb86f22ee61bb800e976f0dbc1b5800e970b2e1439c4bab97561e6a5dac51d0a3e003a5d9c3f309a611f2389c7710e252e5e2e18b9697630f7c2438466975f14642dc8530975b14642de8b9697571e043ac45438656150a5d4c75b0ee21cc25d3c233050d2e961ee8432892f125c32f4ba388ce0e345d0c7370f2e1c3a58dc5f50be22c6a5cfc7370f2e1e1a5cec5e103551bae03e80a084fb09f401486eb0d231db43484b9b82fa066a35ec7850d79020e04180810c3d2e6611a8296887710ec30f4b978ca6072c2cc4b9388e61662363c7850d8d1c1e0be81aa8ddf1e0c38346b78c9e2e4a0a4c28f02921bbc3c586b6972b1914376846b05121cdc30386890f0e196a376c6450dda1bd434486870f0e1cfc234846b0c0a15a432d4b938bca0b6c3374b918c9a16e43304b8f8c8e18c4168866a8acf159c32d87870d121bb43b982870aee18422b3c5670ad618441438b8d8eee1e043784b8b87ba114c2194b898bce0f1a5c3c7970dd92e16342879897030f2c1af838c969b2d3423e4b67867e003a591cb21145a0e0c5914b638a2218a42d48b66858f19342e082c70cc126465b186891702266c32682c313212e0e28c852e970319d44ce4b7f8ca20db423d4b6d813e04825b1c99d16da0b0c4ce873716c62dd25bec64d0b7e19925bac64d0cc52d8e323849f130e12c45b149918cc216e44c885bf127e166c5ba866296f709fc12f4b758e421c3c23f84a5093e25a44c3862707be0c441b083890a0e101a5b1c4a516c62dd25bcc3530c752dde06b828e96eb11fc24f84a7130e24fc1b0846696e702940a34b718ca20fcc267837308e92dbe32883f3099e0dcc23e4b6d8cea266a5b5c79916d31e2c3774b67832214aa5b2c1cb05352d8e1ef896896c308cc1464b5f847606aa5aec2d902d92d6e32483df0912119a5acc64901ae0a2a3cac7970f292d5e13f809f04bd2d56343879e96a711ec30e829c96a312342034b4f88f62d361fc83fb001d2d2e24b8474969312d41af832b0759) (ReplayFast.packedGroup 6 0x2304625874117d2313433144978cea23545a483df0902308445783610a821cf43a0871317d231345c8866118d2232c2cd850706220e221fbc5dd11ae19d446a88b30ba60fdc463849b0b721d942c284968b7322bc5a488bb190214be46585b90ab614ba1fbc8b30bba235c33a88d516920fdc45d84a1115e0f641e58483094a2d0a1fbc5d30cea23545a4848118422f8c457874119020fda2eec5dd0cd9325616a8c5c992718ac3bb4bc3978610d2648c2af17a1323e31d854708a20ca42194c8d8a9e18ea645c007047d2f6628d834507d6115c5ec472b8622169c31383dd080e1c9c3908c010e56149c219854f19130ca42a34c878ab631aa642cbbf08d1320e1f6841a9903169c1e5835f091a189c18883890e221c3c38287170a4e0eb42a7832918d717842a34c5181e2311e1578b4e8a97156c31d845108660ca42a3854b0afe2e740be853097af027c11b8bd7084130f62d384530c4e0f742468b3d8622101c1c487130e4d233e39986fe8ef70fac20d43f797d2232c6268b908763157c2a3431798e20c5c5a688d7076219d463a88d48763231c32483170fb22d2463888cf0a262d3446b85cf0c5a19d446a87850b0e166c2dc85bf0b82232c457882106c20b0c1d888c107c2314439e873b177e1d3c3cf81c10cd622a41648c5d173208ac5fc88608763116419c83f6862f0c5c46388cf11661f645a48c711902230419583b111ae19d446a849b187a22bc1ec858507961d9459e88bb069a114c5a043b198e2311218bc8cf11663204460831711ae19d446a878518a216fc39e88af0e3a1db218bc8cf116617443ec8b4919022304195863307620c5c2a78c710ce21dec6238c1d11aa31ac45d4c8198e231fe22c8c7b07ed31f61a68c7b869e18ea63bc5630a5d319622c83eb183a0d3c1aa8c64864316ec1908b8298e331c435b88d70fb219d446a8c770cea2354633827f10c212ac22c84cf0c76231c2a785630f0a232c2cd85bf0b8218a4457882109060d8416181910a521d3439b8be108d622a463cc0cd17a131de2738c758586127c5ba4c718d6e31c2639c7750f3131c646b84eb09d219d422c865107e6235461e863b0b020d3c5ec4c6f83a2086a636cbbf0dfd31ae1f0845305ca31a65c88661119616fc31388af17630c445d84c678c7a1e5e1ad863e8ef7233c459832b0ba2319c45d845307ba1e5c3bd4c6788b618fa632c41f18c7112c630c07d015d1d760e5829c8eaf0ad414e43b186c60f843ab875d177a1c7c399846f076204ec21c4c5f842e08640e781aa98bb074414b4c5b98aa11aa62cc1910f05315e1f583250946106a5b0c5a716c12ec62438bb10a81313615082b1189931565cf865a98a716b432d4b518622114c1ee862716a1314633a88d518961e142df88ae989f1adc2754c4d8e7222a23b4c03d00bd1d6e319879d0f361d6c39787690866153c22886429897120c1b087609893120c5ff4c478cea1adc46b4c458bca19b2621c2c316e931062938c3f880e1ca43a94c3d893e197a61dc2c3172130e62dd83251705126e2df849b0cbd1db61e5876c969312ac25f84bd169112862df84a10cbd2df62538b7c984316fc60dc4a70cbd30661f0848b17ff0d842334bd98c3e2f642254be387be2f6e1b1846697b3021c0574bb1880e1c9439d4bab87e611f430f844f011602ba5d4c085015d2e8e1b0846a87ef113422383f7015d2dde1f9847496c30c442934b598b4a196a5a4cb4911ad2d362f1866c8e371c6c3978432877f16341df4b498cda178c45947978a9e18f23c5c67b0d011e1616186608a830d842a047838c5230623c0c64717550f361af83cc8eff19245d141498c9605222b3c6450acd1df60e08b588ef7144c5d4477985962f6a3b9c651169914be28c852e8ee318cc5ec476f8c962dda3b6c5d116911dae3288c208ed3144c5ff47678b6e306a3b0c64917c515063248bb08517192c14545278a22149a04bc013012d0c5e2898540832700540c94315802e0c52189c0170625011600b83168023004402240478022011a055c01b015502a600d80a8814f006c05340558032015202bc01900ad069600e81a4834f00740d34099802602623a5c64b16c10cbe00f832e8663007c198432d803e0cb2199c01f06651c8e3c587228d871e5c36143018f2e0c02346c7970d191cae3cb872a800b1db4002467f8efe19fa385c77f0ec11b363bf86cc8dfb1dfc38546e98dfa1ba236ac6fd0da91aee37e86ba8e671d2c39947298e961ca238ac74b0e291ae63a586b88e9f1dc43b3417b8ee205ea3a1c7710edd1a4e3c086928dbb1e0436e47258f021c92382c7810e9d1bee37d87048e1b1bec38646f98e861be233ec7850cf91c0e3c287028cf71e0c33d46c98f061b22308c77d0c211bfe3bd86108d8b1de430846c38ee618422bec76b0af91b063b4857c86031bfc180417b8d8a05ea349c6c302f51a36360817a80531a4c014468b8d1a00a2340c68b0051001634080048d071a0c002467f8cfe001233ec67d000930de18885a70c4e0e3c0218205030e14aa39cc4c9059e035c144860f0c8e0a2c2bd860b0ae619ac3cc878b0e7211ba143c64b050d0a3e325828e8513192c144428d8c960a3232dc6450cb519ae323866a88d71924235446f8c9211ba233c64908cd11a6324846888db192423645298a2214a2295c5110a55)) (q (ReplayFast.packedGroup 6 0x2fc61ac8bf099af335c04c467385c619ca66cc4a3083932de2e18cb699af1bec355408b8116187a66ac0750131334e0c0819a999f025c00080109997110c0594cbf80ee026265ac6a701311ace5fb869e81bf00b400880df0d661a52656c03500bd31ce1b984d708f92d9e6188193088e02b45b34b97806a013a561c3f30891261e0188056832730c4224417982f2064a15cc1f1033108c615c847119210626118818904a90afe1ee840885730afc3b1898d08fe049c1578b97094a129c5c884e709d225844998983062e169c18882d1195a1d343a987950e2a31cc5c7857f0ae2173c1c4898705aa125c5e8850d068a153415c80fd17362b0a656c4a7126612944b082af1722260c18885a70c4e14ac15cc2af1722260c65682b9112206444214b97824e2e5c4c54c9d8dba094263cc22d195d31ce158866098e3188c65f4c538c46314a2dcc5a70b7124ee1b0838e8573170415c866091e323c41e588e48e73141c1c442e188a2323215fc6b705c2129449d847f057e129c39c88fb16ae24a239cc3df0a82327423442bf824e1174273893b08fe1cf460084a705862e4463c82bf0e822fa433085c118e223ec443883b05461ce2638c12718e20c5a4b4c62b12d131c61ef86490e7e31cc43642bf9722193409382bf0b0232d447d8c71062d32d665a843b197132d61ef8649024e08ac18b8cb50e7e189c4884c79928e265c2d38cca92d3333c443493b92d21294093831705622e4423f8cd30c62129c66a8b8f0f321984158858712760f7c494836118f124ee324846908ce03342ba8361053a24a449d822b0c4e1dd266ac57118f331e42354cd392e215042538946999b177c1a2854692d3049c18b84a505622e4439e8c01024e117427484e70cc215fc2c3859b0b7e17046658bbf0f3e2e3c2e7856d0e7a300439d847f12d20f7c666496992ca20ec4b48cad068a151c443854f19a306443148528999b18c43248c73199a08ac11a8777199f189c44a4ccd85aa0a5a665c971128e265c1ef862717620c442288c8d0a4d33262bd828e85c3049c22e82e08e570ab439542bf857e1982663c56b0cb532ee0e38216996f071c2cc4cb381ae0a3264ec0d711c92f560c8824e973316ac6594b6b87be11a22dcc3110a550ad615a82350b71105e11a8c3317310b8623f8317082e202c4c582e112360b2c11980d717aa2684638846b0af615c43b78b6b171d31c611982cb19752d5e1b08be085c3105c64e898b055e0c5c17089a10c621924405847f092e226c1168c7312de128c5ab894512fa312c1f0873b177e32d4397879f0c522e3c4ca85cf0a96266a20bc417196e2f5664e8c4497572f042cc4b97882e32741708cb696af194c1f58457089202bc042823d18660a723bec2af046a2d5a20bc675193a105c622880c882f11fc18b86b7082e2474165823301ae1df442a8b9712e22eac15082a5113a128c4a3836117c21d0435d822304fe309417e897f02e22dca5cbc2cb01ae191431183df18e21de431b856b0af625fc5ca82a5113a267622c8cb8882f2e5c35b8417113a189418b822d0c8a128c4a38c6512fe18dc1f08c190e761cbc4ce87770a9614444cb4b978d6e25c420b889d0c4a0c5c116864508fe12a45ea897f172e25645f18bbf0f2232c4459885497ab0f7c052863708a62f543968bbd0eea33162ba8466996318942d68cb0882f08d4155827f04be1adc18b8cc5082e32e2662c235055609fc12f809108fe25c431183df195a25fc052863708a62f5420487238e461cb2661c5cf195e1e6c5c7449785aa125a660c22305f1267644e899d045a18946574cbf8b56196a65ec5ab18a932e613f863e993b1adc64e880b0cea203264ec6b7184e139c64e898b062e268465c8c6512dd32ee3a08bbf17d21e7c3b78573171d32e623f83df18e6226c656891b0e7f035c3bc84690ae61cfa639c3df0c6208b43158cb518e6119a64ec6b7193a32de33a898c972f2e5c18b4c738ae215d46398b8e996b18c439d8bbf0eee1e7c2b68b8e996716b44184c9d8d6e139c2748c27062e327463284a8993b19d45cbc4a308fe25c41ef8b97123a0b2c3be877910aa06f41608c9c972f128c4b883df08fe0abc5cb8c7908d132c6154865a993b01342e18c9c972f1cf4600873b094625c43118cad113a08b46578b97133932be28986350eed2e5e1b4851b0bbe0d145cb8547190e21542a789970b5a06442944cad855e194c13f82351866097c081829c99570b2c48e4ca9813e107a653c1d7053532962b983ae892f074424b4ca383820a9c5f34c7181ae08cc6384ca1809a170c64fc1c7193b088c10146bf816e2f2c043829882eb1afc0ba4c9b84662d2a64cc8cf0869325e2ad85489903029431b8bc987ba2f22638c77908d215dc6364c698b2e080a626c0a50c6e114c5ea4bd9814a18dc5ea4bcd84660a225d5c6ed05112d262f2866e9183027c20e431d863a106a3aec2b70eb922ce1118bcc8fb30704117828c8ecb179c2cc472b83960a5a2eec36d093a11ea2dcc1d1053914be1578c788943072c5cc449b83ae2f1a24bc2ab17310fde2ad8c38862f1f645a4831718e2177446b867511aa19341fb85df092e231c1b9849b0eca22bc45d848d0942230431784530e5614ba250c3730a360d145d54497862e31c42ee88d70cea235432687d9092e22ec2508bd9115e) (q (ReplayFast.packedGroup 6 0x33341a28359077d1a165b48685198e0a1a6eec5d90bfd345668a828e9bb708f414c4dd98576039414d4b8d8af615d45c6876e8aef0b2c11980d70aed375e1138c1e9bab08a460f4add95ba30a26e9c21d04ee0bea6e8c19119a2373e3a88254942308bc0e08191051a284412a4bb9844e2ee2162c2c50cc937363bb873b08cd372e5c3874c9b930b0411482f89b8f2dc407e8b6e8b1f163c1014cff893a33fa6e2c5b1170508062db82009b17144c6c54dad855e36b26e1c59d0e9d37065c38cb29b7f36cc0738dbb8b1a36ea6dec5b30cbd36ee1f984d108f936e65df8540984701746114db786a6111a5c2cb8517b536d62ed8bce889b0d3c22644d589aa2d326d9c4d10cd936c607384789b5f1bdc5b54dab87aa19ce1b4839c844b08940e387488243024406681208bcb12046d544df8bca137c3394dad81ca0a626d5c4af17c536a62a78ccc97630f7c5d84da781e20ad26d2c09104a130ce2498489126d1d5e11a8c330ead368e6a4861e9b43188c3228d9f87ba360a6cec67b0d29366e08e804303cd10a621487769b3312245b54d73891235ca3abc2350ead365e16f829a86830d042a34d9188a236426cac4c717c535ee1ef8d7a9b27004c00b840a9b07144c6c145ed8622189c2888361090e168460087130e9e2d842f683889b230244204439f809a0e7c3a44d8f880e1ca437f4d8d87e6187a6c5c5d10d1124ee243893a9b1315ec1454d878af60a326abcd571afd3616378846d0aea1dda6c1c6330eed360603f80a08aef192c39d87410eee2fa42bb828e9aff121c6bf4d7b86c611b2006c00d01e929562438d7a8ee7291c540814115b112862508a9b026e28fa250c133025e2952159c2b309410e5e0e8829a83af075c3b9829c87270e4c1cb85989af7189c1888d7b1aff0f7c6bf4c3798021c4c61b4d7f86c211b26bec6c30e9935ee677852a9af3156c64383490a650d0e1a1800e9aef15444cf4d75842608442f387689ae70f7c2364d7180be086a227c0af089d35be32483df0ee935b602e816c9ad7074416f829e9ad308a42db85fe9acf22fc16587f6816301f40584d658b4a18842944d6387f20ddc23a4d618b6e072c0ff4c5b86c2122c62d4d5f91060d844394ce7845e0a8c6734b6789ba2d9a3c0c5130f01330e3238cc29867194c61943cd8b420f323bfc3610efd04f6032813c8d77133435d473f89921cfa5d8c627176135661198d589a1f01946874d25817e34920bcc1ad02f13576060809892d30ffc4b44231895608c2180c51506011a4e28b869282f7145c0bd468d8a2e1a32693c3731a4d08162c082048ee317443b84b998b3e2e62650c2c11941356e2f3805d043535660e082cd050d352611c8d4888f30db424e84789aaf1bdc1464d5585862eea6a9c5e7195935465c18198876b0ed40b087689a9f14b40cd4d4d825634826a5c57f0b1e07fa6a4c237001d351e2ec83690b6a16626a2c5ab06c2122c1c44d438bca3506171866e9a7f03b40748bb49a7b0d7c1c442198586198a108c2190b1e08425b9c47908f60fcc27546bb8d762dca69dc23505562dea35dc6bb0f422e3a5f7c22717dd2dde2698b76865b0bfc1d3832c99ab02e466a4d398d1e1a8402a4d298056018402341ed83da1662687c0311a5104f609e8d28840f059468741fd8bd20f62046c1fd0b0e081a045c08d011534de1988927008915162a281aa9a6b00b40234d33893234c61f6847a8ac30ed462744318ac216c42fd432d88620cb2697c07d016534b61f684769a57007c3474ccf830208fa189cbf7199d000e0018001070e0c4c0234cbf870e011a12bc2570335096605082590c3d00ee0608cbe807300e401d85989a530ea402b469d80261a72493c7030e11136e2f383bc864f136c5a64305860a0c9a35ecd290d7a123c24889269a53121435e4d2789ae11d2692c42d0151348e1f58457083d348601880549a3f00f45da42058b26344c1024179849605e268ec6a90131346e0338d19805a004268bc1570435333e3538cce84bb09746894a11970e1b6a4e3ca11138d34562bd846c9a27146428f819a9883169c1888c409a2327244e04d0f876a32b24e4c50d1409271e4e3850713912846285850d142134365cd82129a1718a4292824e9a1308942fd4d078e822fa41444d0581de03ac0074d03830608fa5a7c5bd17052c4e1b983c282fb05f40cb41d58476075414b4a3194622be40ef8b128f1303c424e8b4e81e703cc3b980f303ae0a7a3b9c61d0f11075e2cb81d503ae1dca680c31119d933fe1b6847499fb175465ec55d0bf130660b184e88c0730642458cbc8c03180c2bf86008ee3144c3b84cfb845a18dc3614cf9814a2a123c4c47d06f21e2267bc345088d33d61af83ac99e7029454b4cf18e9e1b12677cc010e7933b6293838919d71c543a94b7986aa2de2674c4510c7d339e0e082868937187465a849b05392dce1688b7299cb09fc321409b8472026c12f4ce38b76158c5c14ce187da12644604cdf87e6177220bc653082d337604480ae907b337441c848510793376240848f1089022604480870c3d32de1b485e7196d1c3619686a38e1a1a8a66dc1cf0352178410943a380160544057439b874616141cd4cb58476075414e46b1832a14c62de85308d3b32d4345439f8b0e165c1cf43c58e1a1ac21dfc3bf07890c4e18986fb0d39) (ReplayFast.packedGroup 6 0x18e47004e358c7a0d641ad8a051c03141c5034de5822227aa69fc5910b0238d45cb425d84ba344c4d88241142b030404b4a0f9c96076400849ff81c62ed24eec67911b1275e33c88d68bf717ec63349d38a3e147401e807f001d167e2cf85a5132d27460e08de4939b2e1c3c149cb929a247c700889e8bf727442c9861b0a32160417286610bf627fc4e582e9052e09fc68989d7044638f24e5c27f13a217ec17289ff0b0219842c9861b0a32344c4eb81ff192a38f22fdca0f0bf609fc30d82e50b260ba414b821d0b02198413b85191a26274c4e58997123a227411182a51c5e21524e5c58113a22fca2fdca0f0b020b943308e3113a216242c985190a3e17ec4ee827f1396066c44e891d03fe0a944fa89cc941f160417286610cf234fa172ce3105c9277669f89a085cb16242c982ed05ca084a4e5c5890b26186c64a82d505da084a4e1c9cb141d26f64de89c29397285429f89dc937b26f429f89ca9c63146c28f81aa9a7f146428d8d7691f3189c47c49f5932e38c444e49f18b26186c69f49d38a32227c48f82231c7d274631c89d105d60d644e349d186b209fc68986390b26186c28c8581138e0bbc1788661052e07fc4f88e3d13a2141c4e949f193ea141c4f84e4d8daa07a26e5ccd11b96339a725c5190a3e06624d2c9d1134a0e0c4e74e4993520e145024e3d929a38f444f494d929a0aa4153886e91f3169447c4d3f9a7e0a72723c5890b0217fa722c48f092224b2721c10b01ee30ba720c483131d35de6bb89989c7f38f442b82a3139938f64cc8e3b8322215a71cc485092224da712c5910b023892719c51f0a3a38ca71bc22f054a093a71ac113073138ce6828bdc9c63064442a4e2f845e18a40e081911852304c1274d1f93aa14945044b3f810a347a571cae30a1a142c59f4ae395ce141c5714c9d993a196a716c4570c751dc63b687590ee1306e2da8c1a9c0f0d341ab83bc9b1315742a349758cee243214cc4b7096225d211ac23505311e261578788966b141c59a4cc9891a381a0a4c2330291326e0ae8ba8972b36245ca47a18596326a260c4c107c21e84664828f0f3238ae2b9866a9c5308bc3128de48a8718cc2a14da38ca216441bc8da28c5b18b43354e2785b23302649c3df1925370e2888dc29c4b012c1d04e238f1e30046684e1d8a9a0d3c2a44a518256294252cca59025e28ea70cca51025e2a4a3cac31f0841174639b879508d611a42b886090cd5150e2e885429c2b03946484beb85ae2faa6c6c6511b19183e06b8cb30c1e11a2237c3e101ae11ba64cc5a716c2123464c4e0d8a9e2f4a0a6c14d0ed1254625e89509a8b07a403481e49a830b647064c9999d637ea15fc453057d31de0e0874a96ef0db424e8b76989b131c60841219b3204842044c119822122462a49198c6219aa48ac3dd1229245e1ef8311090e102a48ac453080d243e2ce848106220d842a083d1180d24262598c4c92070f74229864b0466029431b8c98829302940a448f989262d844b1865a91df0c445b085f11a891fce06b87f285330aac14c45b38b6a36d224fc9151886129c24f85b291c70f2c1af8c3c8b67238c23f85b3122e23e448487391876243a39cc5410e7a1c4c1b083110b4e1ce45d847e58a8233bc2dc45b38b661f9425e84b9097e23bc70a89028e930b041148748922f1adc48c86750432245a2d8c5b118ed245648b86750d6e24623c2c373171116ce3c28e190afe16cc48a86771a8224623c2c7851c3113862708b4c9c33245c70e8e189c430fb4639c0e718e5387e07384949c3b245c33c891505ba175a70dc21d0bfd386633a89189c2f08b431587749c2b0c9c48c444987d6115c2244bf5877a2fd41e0405580560152636c3eb08ae106a14fc23d053d1ad63248c4b07c231b206ec0050d6a03726cbc1d101ca365a6b5c5b51ad6186c5db8db49bbf32c415481911bbe1e32709c0f116dd1d960e887649a4f0fb46934e1186160244210474f86c21d3a5d7cbaf02fa15226dac6531b6915860ab8560827b00c409e44cb8c5e132a2dcc6270b7136b616b8dac9b5716d46d54b618c4e2d82668c5a919a1095e0c082569c1f0b0411182fc9c0b05dc7024ded844637b2706c17705e5382e1b084830719302e2d48cd10322302a704c5b50bf5381e2d38dfa99830b046604e0585b22d52701c1c11031378e2d68de29c030a8c42b4dff977a1d826fec2cb051d37ee1888dfa971301745c44dfb879634f26fcc48d129137de0d082749beb1cdc2f24d158596345268bc4b1131533265b48bbd199105660ac8d169a1316dc2ed8d089be705dc16c84dd1ad937c61e7894499eb0f2c67a482f890a12444174bab8bb22eaa6f7c4991a593326664846e970b192c0e085a30e9d13166f484c5170937b60e381fe9977017416c82230bce32ea3d0cbe90f421bd45df83e1098219ac2b8846e97a717645e94deb8b662fca6f4c5d3098a19aa265c5d3099619aa6ddc5850b1a17ea6c7c5e10a9105b628883111b1d0386071805902d902b607080ad02d516562ca82169b6736ec6d94d8584660a3a68ac2330c92035c2bb8d851a29379e2db85fa9bcb2f941434de3854e328c5f2cbe50cb537862c682149a9f07246a74ddf8dba093a663c33f0611327664e878c877f137402e83be998b1e343c387770e6e33125e9c3d517a5022604480b6877f)))) (q (q (ReplayFast.packedGroup 6 0x6622eac5b50baa0f5c65e457d8bc619ba2b0cce703222732001c0030d3914fe3148bd485c30b84203451d99922e842f2437d86fa0e1c726857c89e317546c44475845a087a230c27f0c791086658896316c50c4e16a82c5855e0be215cc55b0a650a5e2ae8dea8513085c5ce821084bb342c5b1421f8a222fe2103c3e1119e2f62102c1e115dd07ce5f0857b0c1d06d62d58c5a83672afc1258ad08363187421041af8c3a107a0d6c4b919f105e606b81759a0e11a20a5c3fd181901561958ba4805716b44e8401d8056018400e8054825b039c5d9411b8c4e3102088c5a703222952082ccd105462b7206fc22f0c56124c2d580de81f70c445b140df854a2f9414440978b4e3402047c3590c7902161ac863a80ff18c411984c080e301dc34e40698c523742000cb790001019e22b841c80af02140a580ae806b0a9c32d401d8d660042000c001136200d4503801d021e142c4e0401d800226c400e807d006a1864504841b1c6601c200ec9b5006a281c00e8a09000226c402b8619083601fc04b4035811e27040338035088226d400e8068811f019c01a8441136a007450480011362164430c80f708f6115c03fc5910b0201fa038c581176a028471282c50d79019e04780011362019c05889b5003a2824503807117ba03dc04bc5011381023e00089b100ce02c44da801d1c6600044d88067016226d400e8a09011e16442c083570732197c35e408f800226c404e80011362019c05889b5003a282401a85050a06270450285611c8501c600089b100ce02c44da801d1412164430c8581083601c44e0807f821604341d086650d7901c600089b100ce02c44da801d00fe281a00ec0011362040c00e4057800226c428f851d1c66341400ec10f1376270402b801c80cf00044d88d2f136a01c403389ba80ff14045044071800226c403f89fe80cf01c401a8001136216442c080cd00ce043c085810d02ae28241d086650d7a027461740679382049c034801d817600044d88119022e27ac4d48067003a1a5c68d4071824e00044d8845d01ce26ec5ee807b0232043c08b89eb138226a4033801d01bd015e00089b1025204bc4dd89d3135900de0b2844a806b282c01a8a09000226c42c08057006e199202bc5910b0200d403883a11352282c50480571376118430c8475000226c428c851f0d7a027c047819d139e13c44e0810d13d6078c4178844811f00d400089b1013e28240388a0b040a00de086803680e3282c01a8a09000226c4085803680af00044d880351412282c07b803789e2270201aca0b000226c408784fb138100760ec81e31c96273a000ce35035e2fdc353801d006a278401b89c100ae00044d4810700d314145044057806a278401b89c10182004c36c806d0a16281c31c834d141a280c0dc8d2a800301b402b8011000209744e781b3043d00de01a89e1003a00dc0d78bf70122164430c858101f603e407e89eb13520e8450484210cca07840348011005626b41da84750d7900d601a85890b2638c4032c2e9043500d601a801d035e1a9c01e82f11382030404b8073176900d61208d13139e092c4e4401d806a27040d78bf7137600744d4806505e22782032c06900ae346201ac9bb003a26a40d78bf70182346c082805700e227aa00ec9bb00ee007401b81af0d4e023c4e080c1012e090468989cf006a06d41ac8a0c803b0074032408f811e3794082c077035e1a9c04b82410496344c4e7408f806e03141ab8a06806b26ec03b81af0d4e270406080970482344c4e7824b13d600d4038c2ed13c100d64e080c11376004c036868f0d4200d46a689ac80cb38c44ed403580262704060806d137600dc04886190c36147c28e8035001e023c1038a0b025a05d201bcd11006e38c42c4859305d6084a02bc5190a3e07640ef8199139d00de0d786c71c62276c0328bf700e226b401b89a90056015c4e0801103b2392c29f89ce80af01c44d68037135200ac0d786c71c62276c032801d140a2fdc00980c1141e273c69481ad0d1e1a8402b81350361015e1e58056806f01c44d681af0d8e38c44ed8065003a004c28c851f0572273c0d68037020a26ec0188111138203040958d38806f147c28c82b9139e38c44ed81af0d8e1a9c4f5824b02f2076408d8037137601dc04b80c1052d046e2c88581009e0e6408381131376270403b8a1480e306bc3638e3113b601943538313139e01c44e080c10d9600d45da8073023627ac1258096823716442c081f302360e645cb46cb9c62276c0d786c700ca0c4c4e789a90d96272617689ea862706bc5fb85190a3e344c0cc82b9048207644d483131a3202e44dd8b3f136901c60d786c71c62276c4e78071135214fe29f89eb0d97078c0bc453f935206bc3638e3113b601945fb80fb022a26ec5048e491a6901c60888d3f0a7e27aa032ca050a32147c038806500d601bc4f089ad1352270408882b91a7e27ac4e7853f83b205e20d7ce31035d0a5e17889c083630ba450041af836228040d782e913c106be0d88a01052e276c0d7801d002614fc4e080c10d1514fe0d882eb14010a5e03682eb138106c60d885890b260b2410941b1859216240d8866f0bf506c616489db0d96164c30d851b05e20bb44e08297036227241ac834b141a280c29f81a7059a127a0d8c1b1141a0d647004e3d803a06c43454e01940a) (ReplayFast.packedGroup 6 0xa5c6aa82250dea0b1c10c883b1ab222ea14bc2250cee0c0c14b84330cea13142ae88bd1c5a230a262c67511a910ce14b830308fe12c43cf86770c5e0f8433585710cea1d8439d872f0866235214bc303044a11fc258879f0cee0a3c22e86310cd637a42b885c7052e0f843b0873b0e5e157c647443389e21574194863b08a210ca14bc67506260a5c4b743138626255c4be855f19990c4e2ae8c1c86070894258879f0cee0a3c37a866713220c0c318866b0cea15cc4b5831307c225e42b28e2c8627089c23f84c50626127c3bc8ba70b67201c1508e04898b11fc08a817701fa201c5e8873f093d0c0e33a84b10f3e0a3c46842978952175443f4225860619d414b822507fe12c43cf828f08ba131425485b301ae175470288068b6712c43cf828f052e0c0c262845d07fe12a411280cd17a2175424f44c586060a5c5dd43038cea0a5c11280cd07be11fc258879f0cee1bd432383030b6619ac2b8856d0cc217042338b910b7e1cec2628bd10722035c1ef8ce7046627843bb827f0c4e200c2e8c2d902ee0bda2d9c79f044a0a5c33a83030c6212c433b8b910cc216fc262430388fe12c433b828f0cce26440668bd11236035c405817706060f7c25885710ba6119c4ab873b077e017416c872f12fa05a431780a317910a5e33a8297055e12c41ff845d058619dc37a85b3057a0b0444d8ce710a50a5e33a83ff09621e7c14786f508ba0abc16182bd058212a42d985d5109e339c44c4225896211741128297055e0ffc33a82c30b671e7c147849f095219dc30344c5915e1ce446543038cd618c446a4297844a174433b867507be0ffc23f845d052e131431883030c5a12a42ea88d4860719d42d988aa852f1e7c11284b10ba219dc33a847f16d61cec1ff845d052e18c4335856d060616cc25486078baa246a2d9cbbb07232e4433b84b10cc224442df873911c90c0e31886770e5e12c41818b9116fa2eec64a84970456259c4f043038cee19d41ff845d0952365c1c8895710162f4464a82d5121208c407680e90c3a0c0c4be43918a3616d42d9839119f90a5e33b86750a360ffc14b862d0c0e12a2316c6771776365c18b429791560a5c45446078ca6074445a8d4711a91746258879f051e089424f865307fe117433385d10b96174c4c88bbb095219d44a981d113e2351a2e8c4b1051e199c33586750c6219dc4c88bbb11a10a3e2e7862c844b12c423f85d10e420f7c1ff879f0dea117433389db054208942b985cb0b9e174c1478607045608bc33a882313222eec43fc4a91bae254a411c3df07fe11fc22e89eb095227fc2ae882317a621fa4ffc823113527ae1ef84b117222eec33085bf1046278644a873910f5208e65c8d9116f5089623f83df09621e7c37a89db05420ffc22e866b0cea182c3188677051e07041128bbb0b832e4433b84b10cc217042df88490e7220c2112c4a911aa089441149db82ea0a2c3058e2a860b0d241828db693a719e41638980807300e4027405b81c6016a1dec35907791d3e324874e86d70dac18449638b4a258c4d449d1847a2f024e6c4cd014a2f0c4e649cf810602824e6c4cd171d01a611780689393373c5b149c1802a005c314852a937733ac5b149b587be364a4d8c255182607a24b1c963002a005c310852a82a7054c66e49ad83c2077451249a98c422d623bac5110c5208b43ba46158c321854044414985960522481c4b91205259e3248c9292bb0a9471444c18c5e1302227c61d089d245e3118c4c919f18946ef473989021ce245fc623182101a62d480688ecb194c3b2410583820412422c2a31c5d20be3128e36806b16b401a47858b1a38723aac627122d1ace15186b28e63169c52a46d989ae1e121fac3f5198d1b5611482ad1ac105b6313816c8d97192466246c78c52302a359c629142117b632485ec8d53088c6a046a78e3a1cc2033c3eb00cd04d609a813114851a762a08cef16c11a465e983d50bb20da41a783bc87770eec1db85988cbb110405a44fd8ba612ec1f08363098a10cc27e83ac8c2312ec2578800887b0f7c31885cb059a35bc3088cf10f322fa43358465051d02a609480a887af197456b430383aa1a740078303089d0b7e1f58c0280e301742f382df18dd000e4b381910c5216a43da822f03820a8c0018cd1020a3744605874d0eaa030c0db8b870daa0a346a28070800710f415181c1045e259c0c886290b521ed44b986a719620f5c71b82550d2206ec061828d0de630043698b631a8a000c0f443d78b521ed43538cb10a9e0a8c0e081910dbe30043698b6303ca07a410e85f3070e25c449683d70c011a462d489730f6a0a8c0e0822f032218a43d98e3704aa06ec061807701321aa435986f30da6351434846b384ee25cc67382c91ace05dc17d82270cf225c2353c2a3038208bc0c886290b521e3c3c687870da61b745c381e51a8a38dc12a828d036e030c038443d8c9a153c1518967032216a445f86a7045e192c31485110bf61e0c31d861f07b61b0c31a863712da25742f0843d0a8d1a9e2a789670d6637ac35389708d671acc496896712e6153c314822b0c7a09dc2488dde8d67259c2a786b312e216d45f946b38a9e1a9e2a8896d0bc2151c1a6863a8c2f185c5db8bce8d3b075462e823d17821874663800e8d2f0744109465f8c46122462a8d728c1f098c2f1c25f0302)) (q (ReplayFast.packedGroup 6 0x19dc47244d5858e17ac163881b059a1702120c2c704821e645b484d519ce174226acd5509aa087c47244d58cee19aa120c241058e17543038615043e168c2ef862d0dfe23a44708b4d09c2135419385110c5212ac3ee88df11ba19241f08559114218dc10386c508a230046468cd08dff0b1c12085df0c5a08bc1518ce7170e1c7c35b893c8b471854335822f0baa35541518ce7170e1bfc49f85a318b230ec49c46ff8c2a355437f86b7128d1bfe2ea86150d6e1bfc2a88dca8e3f16a462c461598ea355433b8933115e0c0c39f46079aaa1754303822f0546339c5c386151246168c62c8c3b124118562ea8d550c0e185467386f5177e355438f875b18ea24ca3adcd550bca1cfe10c89288e3f339c5c382a3045e168c62c86b70dff30ec49e462d8ab62eba303c6070c5a19ae10f86b711d118b66aa86158ba612ec33b866b0c6222ba303c21f11b517ae10f88268bab0b1c2e8cd55106219dc2e0c6b7106509761178dcb19ce153c37986f10c86300436e827704b916fe4a589348b6718a411785a716c20c443a68ced170e15ec143456795b6142c2868b328abb12ec25884bf0fd91566450822d10c914d6434822d11491296456822d10dd126e1b0848308d5107e35b884d083e19dc424441f8d6e21346aa867510950dde1bb8da28827187c20d830b000110462a88cd082df224c3e98889112e22740b7887c881b2cb453b824b160d0c6e42a83d110650a6e18d845b083d076e1b081910a2211fc14d80cd08d61cf439b8c010e261e0c668838d03b617ac3a743f18cc2161c126c2d71bb1087e15886610b0a0b5464a8bd103aa187411e8b7901da003c63e8308832b215441987c702df12cc487405b87be0d8418885b90fca016c3a984f30e2a0e2202dc311187e16e2024c049039a016a038c16f093610342d98071082618741ed84a3093211fc0ca8937116223a4256821f055621f210fc2330c4a0a9468a86cb0ace1fac65882c902ee3304419419582de126c20685b300e212642528c2708220f6c0ca824d121a22b4625822d0e7619e410f891d180a244a126c49900e210340b781950c4a16ac2d984a5184e10441ed847f045e0a9432d878d0f0e087c6c18737189626144c485590cf226320cac16f093610342d9807109321044209861d032a0aac0388679113906561558c051126218c43788970466144431086b482df01c4209861d094a05bc155889e82df01c425283db0b66103424c898f09462524625873b184e126c48f822f043e2664120874117d21cf438e84ad08220fac1f8841308fe23641268177032a0b64059816f09c6017465d816910ae033463b416f82d605bc066805100ba1d2c652895a832b0a844e585bd0a6a06545e3804901c60472126c8d9131e12b41ed880f09ce185468a82cb01ae02945e6824d14b9126e30e82af1929103603883eb118a126403883eb12ee128c49884a51302309c206841308fe126c446861d0555126e1b085ab07d60f6c312822d0aba25ec657873b0f1a11b432d80cd05420a9424d89048b6701c420683eb094a16cc4c088c50c6a25ec2aec6790c7615744bf45b38c6e01c425288d900e2103431d86330c6e234c2ae89d680e319d403842ab857a2dea038c677081a129424c863b0aca262c15580708ae3159431d455f845e087a155c2ab11a915662ac8dc489fb018468c429d853a32d430d823d175513c6289832b079911062b8856d1b9910ae14b84b119090f4e14b84b11b7102c6220815501610c4e03d842b01510aae16882cd1016385448d407191aa0a5c5df84b10cce0aac4c8828f0f322da4038896f09020f7c1818467113615ec13f849712361de45d3880b05421742038c071113609fc24b8c25123625f411984c101ae202c15e85d080e312c43338991051e1e6c5fd8631045a0c4c4be827112ae179c03843138c62115c61283eb1c5a09dc2a7827301461e02138c2970e661c7c19584fc80e312c43338991051e1e645b4879b17f618c414b8bbf08ba01c4612897d07c2312c3ad894506520da41e98bf480e308b413b827304e206841898cbb00e2214c673891a8627202c63280a512f90aae155827f11360c0c2af896e860718c414b8bbf0962191c24083df08ce15c42ba866b1c2e1e62155c631052e1ca45df84b10c8e10c44ca85110abe25bc24083df0c4e119c2b8866b0f361e643bb8e17045608cc44d89ff0556246a14bc4b10cce191c37a86e70f3e0a3c33b8675052e2644181866b1bd215cc2b685c709e2255c2d9891b092e226c46a822d0b7e10c44ca86290dfe0f7c1f0831312dd16fe13b8271034238722d9c5b305422354119876f101632ec2e8885304fe339c44d45b3974e2352278c225188510c62ad863c860718c433b8675052e089462188d4852f10cc1818297044a12c43cf828f0ea6127c0e885db05aa089c24b8213086222645cd89930daa213c66881910a9e2bf4704848312810c0e1818433844e13c42ae834b0c010c0e14b84b10f3e0a3c37a88d10c6208cc33585730ede16cc14342979b7a089614b8225096219dc1638d5506060b0c219455f8abe3072262ca3303c62bfa219cb91043220ec47d8965192a125c16a8d970476221c3fa819d032208c457f43038cee0a5c6aa82c7044a1bd41618303043220ec0e082a3110e09fc2e887f50ede08cc45d43038cee) (q (ReplayFast.packedGroup 6 0x2e442df831a878703845be82c716ea041c31f815d09560ef41c88241172235541e1894f1086260c664831113750f0e5ba8b7d01fa19846aa83d907ae0384083863f02ba12ac1de839104822e4433b82c7043e0f0c15186eb8d6e211a1e1c8eb120e323464c43919722178c163819f0cc215fc5be8d55102a21dc42e888f1122220c1e883110cee0e44375866f07b22de417483c3162d1bae5c885e3111e189c2888d55112219842bf8b7d043e0e44434866f05ba0c9c3e6890311150ef60ae84ab019a178c5c88d55058e0ef4375841f0bee19ac409890f102d19ae5ba847f0bee0d842358bbf058e2e4420f80e10c520a5c5ba847f0bee0d8423582c71722107c330857f043e0c6c33782dd064e1ce433587c1103a20dc41486370aed1bae1de815d095603346468b7508fe1bac1b0846b177e038414b8b7508fe1bac1b0846b0e822fa439d872f0e7a30042f180e10cc215fc5c8821f0dfe334467388f7114e244c33782dd064e1f8c48489008dff1bfc36288670e7221aa37fc85f0d3a216a375c5e301c22dd423f8b7d048221644398b6b0e82087c5f488650d8b07046c243bd96ea2df40ae84ab019a178c07083bd0d8a0d841b1824110e11b1623f846b044b2efc11246b58cee20ea1dec6b7077917de2f180e116fa0b1c1208810878726b41e143bd843e2dd45be80fd02ba12ac06685e301c219842cd847f17223554163800318320c6c5b582f90e7a1d0410e863b18021d0c5f4854f078e0e441de8cd119ce173447643c7889a251c4cb89f500b50ef61c885f719ce0f1a0aec15d0cc215fc2c283bc86370b1c5c8841f0bc619842cd8b7508fe2df46aa821f00060c6c4198847062235fc1b08c068cd70f841ef88368bd719dc42143bd8c760d3c1de45bf930a097448644c5912612b4446444d8c4e18ac44b4205840a0ba42628b26840b28c410281dd03c628aa102c205144d05765ba80fd1aaa2df41ec866b0bd635545be83d90cc215fc33680e10c7611340ae84fb15b5113622685be8bd719842bf866d0b02193466e86b50bd616fa35acb7d1aaa0f64335c6690cd50976151825c8cd70f64572850715d119a6286850b168101962c3857f00ca0852316cd5f08d6220a2f1c27f0c7a0d6c65c45d58cee260a2e0c6270a51168e31b86b489ab14fc3a88b62879f078c292841e878f23c41e883cf11b50f0e57a81df145d0ac61e1834b078d076e2f98b1881c30b245c88b75058e03840cf827f05ee043c2f140e198ea198c330857f059219bc2c38b9116fa35540ed824d056203842d188ac81c30ac41638d5516fa2e44330857f059219bc5ba86630b82319c13b80e10b0e076c126817705f208742ea8c750c5a135442e8859121e217a26ac2c71aaa2e445ba82c90b82319c13b81db02ee0be410e82b10c5a2df4330857f0cde198c0708587049a175463a84d50cee233226ac2c7108a1354487881e8c5b232c430884510410ac61638d55172219842bf82c90cde2dd433185c118ce09dc070858703b609340bb82f9043a175415882cd0c5a265c42a8845113918b61648b750b8203840ed82c71aaa2df45c886610b3615fc337866318ce09dc2c3824d02ee0be410e85d5056208cc1668c7508fe0e4431686610afe0b243378b9116fa1354422893c8c5b18ac1e8862d083e26140e082a307be15046ab877f0e76033402186dd1b4a0472316c90f108a211a1c8c8971126243c43e42b18cc2161c1268c7516ea166c23f8b9116fa35541638607056221ac432890f10d10ac63308587049a31d42bf866f17222df46aa82b10c5a0e42158c2b111d10e464838391122518b648789748c0f24444858969105621b4472819100b517562ea8003059a19dc47d4003911220fc00188fc8bab228c45c881d108a216a0edc0e105922dd463a86630cc215fc337859b0b0e2e445be8d55058e076c30385d50cee087c6b388fc8c0f0c5c16882cb043e24722eac6070baa0b1c6aa8b7516fa2e4433085870b3615fc164866f0cc631d407081db121e19dc10f88e90c2b0b2c4584607858e35545ba8b7d172219842c3859b0afe0b24337866318ea03840ed8607043e244c16588cc8bab0b1c6aa8b7516fa2e4433085870b3615fc164866f0cc631d407081db0baa181e16885d08bab087c46482cb1219076e0ed87ff0cee20020edc1db100619dc40241db83b61fac33b87e883b70b242e085d50fea1fdc3ea87c10f960f4411682cd03b61f7a2eac90f0fca1f140c887d081c32fc4070415b82b612fc25c84b312ed056e3168801095a1fea070cc670cc20b245ba85c118ea198c2bf866f0b0e16142c08b9116fa3554163864d02b603842ea820b05f2043c30a84f90c0d18b625b84b10ff1185625585850afe116470385be8c0f19a427a816f16562c0c1258a748bab12ac2bf866f0b0a0f0c63f85be81c319341638b7516fa19842bf85810b0a161c3318c750592319c0ad84ab024e05dc07082f9009e082c27d84f914962b545628a2103c600720adc2c90b8219bc10d8213172e0bc42ea8cdd0dd6056c08e45d58956175422c85eb889a18ea2eac4ab0b7e2fd47038c7a8ba319dc18b45c184fe0bdc08782628b47228445288a91146229c258890e8ab3156459684fb15a9156627c850d15b10ac61208d5505620b3433b88ae856335542d182b10ab1168e6aa83f10ab3) (ReplayFast.packedGroup 6 0x7d40f542438b0a31a20fcc57f0b1d07b65e38795001d06ce0fc81ec801b06cc5308a6304862992005c00700150026004800c87a7099c1368b0881eb099c1368aca8017002c07a43cf84ca29f21e3c1dd083d09161e38a8704962a4a0d9c1b3048a092456043c7848a092454443c387c234521dec4fb0cd10e762c381cf038e35421c8c35b0c790e3613f82fc863717c454840398b8a00e2055c07501550c1e22280b685bb12cc4a842c38c221fba158c64f0ca2139a149c5810b220e72027c1f1009d09361a6835b18d5090631789cc844b0f7c215421985aa32543b281d513a1041611782a3020a374c3634205948e2aa409d8a8081c31204070419589062d5a03fc0d700fd060e0e385190b7a16620c0c61b0c2d05fe2448d99173e314a0b7c17f032d04f61d4813d0d460cba0b5c5e1192d05a6288822f0c9618cc6be8410815b179c0564163830606aa0b0c22f0466218a0aec16902d60174271414b95721434556411190b208cc43240fb89ce15f4272406585860192070c4b301ae36bc65940ad80ba317a032cc7500ca2e4405680e10d6e2612070cb9100ca02b46aa85d4815b02b4032815d0222178c0708d55058e18a40c886630296087c07d414b83220a8c0e08ce71b961bcc60086d30b7230a42f9896081f719842cd8b7508fe2e445be816111ea0c442dc87530e2a1ca4664891511d623fc1938974815b0b1c6aa8065108619dc375406580ca2f445c8814b01f602b435b8912815b02b4070815d19ce1bd45df86f30e2603ec0a5811106c201942f186610b3616042bf8b7508fe2e446aa864d0cc6058c4cb8be107a220141c681770086273c08e416386c219bc33682dd095615043f9846a81f7052c2f18b91058e058c33186b701f5058e056815d032218a408886610b362dd423f805a829702b42f186610b362dd45c88b7d1aaa0b1c0a582190cee058623f860711f5052e10c80e102ba0444330859b1722355411783d30cee052c4b240ad81c2044405684b1058e355410c8b75044a150435a40ad858e2e4420f81110cc215fc056882d0cda12ac39c8219105102b610c82c71722107c35b8b7d1aaa20fc0ca82c702ba08bc5c8841f0c52144408885e305b220940cf80ad0b462102056c111058e2e4420f883f062205742f180e116f21ce45908afb0956092c0bb80ad014229b20aec1110bc60b1c0ae881502c21adc40c41618bc60b1c070821907a6204a0aec1610bc605746aa8677112105862f1816102bb01945e882190222178c07086610b3615fc5ba847f17222df46aa82c702ba221c44a83d3078e19b4255873882bb086408885e301c219842bf8b9102ba21ac43383d3121e21bc255866c82bb19dc0e082190bc619842bf8b7508fe2e440ae8897110a19bc33682dd07be217c25587790f9d057610c8b7d0222178c33085851722355416386b702de03ec28e890f110212ac2628339171104462f180e116fa044412085f710b2057410c887282bb178c5c88b7d10f214446aa887b0c9219842cd857f16ea11fc1ef8627043e21940e08233087a21f4337866d05ba12ac3bc87c88223178c0708b7d048221da032c16300ca057406685e301c22dd423f8b7d022212c414b842b177e0f841ef846b0c5a0d8422b8874822301942f18b7d1aaa087c088889d030221f2088c15d0bc619842c0857f0c9a08640884181843e058c032815d0bc619842c0857f17220b1c3268219019a044444b800310de35fc39e8e030bd9058e03285e31aaa224433b81618d6e224a07dc21f0005022e0c0819c80cb019433080fb0962022c0708b910bc6166c2c38d55058e09340b085d502c619dc4854163829617aa0b0c22f0a69022e07d86670c8e03845be824102ba1144330858116ea11fc5c8864d011605841498065096212fc0ad87fd0fae115c11686310c3e1fc41ed816c80cb0b1c5c885e300c9058607d85e301c219842cd8b91058e0584032c19f00c9058625884bf0f861f843fe822f02970a8c2b0406596ea03f4331806501f6040c1638b7d020e03340708d5502962be453582490cee15640b08b1c82972dd407e866300ca03ec0ae810317222df41a982c7020e03340708d550296299c56482450cee1434578840d02c308141ec866b1085052e121824b14d228745398639079e29e2045c06501f603845be824116ea05740818b9106a60b1c08385e30cc216142c0857f0c9a052c0cf808b01ea00f41ab82b1164615740b08a708297019407d866701c22dd408185e317220b1c0ea819d0296056c5388b2702c3092c57f414b88b20572032c0fb0cce057403283f108b2139a032c21901f6199c0ae86610b0a16042bf864d0116019421d861f09ce138c1fe8161060e2fc41e0406596ea03f42f186610296058c0b0823f05ee060c032414b991603d207dc15d019a178c33085810afe193410f866301f60446337866d0296022c16e84e501ea322c21d40fb843e03845be82410bc62e4416380030636044415181c119ce1bcc600822f1aae03ec4c2411192260444486415d84320574255863f058e2dd408380e117220ef41c883c31072257c12e821f11e90f0e07082c716ea041c31f815d09560ef41c880cd0bc619842c0857f1722355432683c3043e052c1eb863b0a9e19dc42189831b96242a0a5c66f05ba0c9c04580f50012001c0a543d781c2))))) (q (q (q (ReplayFast.packedGroup 6 0x36c218ec49909b216f20bac3df06c22cf2005c0d707c208cc165800b0cae05d2025c0d7032a1bdc36240418096010212cc4a3063902ce03e8259016510fe386898683f302340fc82430c99096621f8258894b08f4074875c893b12646284493892631c21e1c5ff09861faa136c5ab0b8a196a053c07b04da029a005c63707850006000800a88f311e424e84a48b7f033411242bb85762eea01fc5bf177200fc28c45ff80ca24bc33a86b7126108d607282348bf7070411782a301c1173e39684388b7b039c69645938b9a1a222c7c2c103f116262de8c9e8b03035c311822f054a196c32f87870af63702000c0010da9020e000808283df00040f74089800202222b7c0010b1d07ae00081ea8073000401c4219800208620a9c00102a5147e00089ce872700041c943bb80020eea28dc0011b1914660008db489b7000465b425980020962220c0010ed510f6000861e8877181432d44138002194c66e8448878f172c2e7899a873308c440542e586e6136a0ffc5b7039607fa14ec09108750a4e3f587f7100a23e440742718002337202dc48100b50666251819884c308cc6fe425f89723202103c637040d05a63148168847319dc4e941ff8ca60a720fac56f0881016e313805a833308e421e40858c6609c2015c2a7005500060008357010a00060cc835b0c7a0f1c17881990722097c7198001061607d417285810cca066431c827f1a26116c35e81fe84bf0b940cc825f06b618f417883c684bf0f1c087811304c2147c2c985810406146430d825f033a0a4c2c486610bfe0e6435b85fa84c3164c2c0820305260f1c2c4861b0c72391c37f866104c1066631f8001061606640fa82e50b02199430984131c661af450b8507142506661e382f10c760f1c2b282e50b0219842c485930c36146428f810f0226080c149819904c30984175866f0a350b9637582e50c791bae1ad82e50c7d0f1e1e387428a370e642fd43c78e560d5c3958581069a18e42c485f90d6e38c42fd851b0cee1bac4c841ff8b2616040ff8001061614644fc89e31436275468f83c68e8718f41ad872a8733000418585190cea19dc4a2885311360e644ca473f82ca3182395cbf1138d1c7e22280b48dff000418585810a3e3542375c9c30a1a26f220ecbc708391b563288b92894b13a425284ea833707e40468243175a066a317c6d515a5052e317814a8dab09ac56746419c322b422ccca7b025e2912296c5b71bb9111e0468d4f04050ff61fe8b2f0be62c4216fce2d069e0b7a1e9c4590c7d099e1e98267152907ee1f5844a83df07bc0fd8598806f00dc22343cf8ab62e0a0c2c3cf14fd020e0418184885314b43204427884e10a2365c1910b5207a202ac63300a91b1e0e0864b1b1504160828dca8d6b0f2c6f84347869a0d1a354c6770d4719d44be466d8cea226a190c563064103ce16b80f28647158c1918b4e876318dc23a434797da0d1a082c2c902090cee2ef833b076119ae2ad866b190d0ab62d4819117a6307c2a7821d181233420dac6250369095e16b86d504520ab439582f51856095a335c349169d08d616b82348cd318dc11987768cc7176c6b44619864a338a272c6250d9632c2271c2291bcd0a4e000830b05250ef61de848f09c9104e30d861908250ef6271896e83a70ef40e9462f8a1618ba326c183038e34321dec3bd0c99074e1de8ae909f22b82020c1d3008113fe27f8b3484b702342de825a8c9b141c27a8ae48c5f141c555404f809e07c400381968c5b04ac0948a3e863b2f1c18e800e8c43295c550812f15bd185e0f8842a8c2305f40b78d5a8be308a42db8767040607240cd4185830a187a2f5c5eb0be1183e1b6837307b1181e2f381828bef0fb420e45f5810a140a2f8c317195620322f5c317059a17aa2f6c627120517ae16887e68bab39146fc89728b8b188c3108625110916fe0e882d517dd16be1a8834b0611107e2d6841e8b370b3c16888aa8abf192c2af447788f611dc1b984ea8a07140c57144ef89de16bc27a84fb15cd0e161f6838508ed140e281850509fe2b82277c4ef0b3516be5a3850b15d5166e27f850515d116466258bbf052d04fe526813f1509163e2db8bc48923163c24784911251163e4a2848d12dd161e4a383cb12b115f65b18e1104a915861ad83570c010e6e1a9839a8abb0bb463344b1897e12c229ac55b169d107e2d2841e896312c43ff451d80ca246c16688d489cb12044c544e3890a2582198c2ff066113165e084da87af0194254431b86360f5a054c07b015112961f98b7e894319dc33c894888d712843b942258902089203fc2cd00fd0fbe0b084a485370fbc14d431381920c4a1fac2c10d5102a605d80a8815702e4055437186e20fd21bec5af06f910f630e8bd683e712cc0f9443b8c4a32721c3c679123d0b7633b89dc85870b0c2ae82dc85871574161426784ce099454641db9636076c5a2438589ce13ac1b98d3084fb09f45a18a3907062cea13ec27d146a0e0451b427d870a0e1c59c423f8afe161c1094185999e08fc0c281fe8027004c13e442b8c1e067a1cdc35707351036529812f1531096e12d8cd287af0f5c54743fd8be217d458a43f18b86080a18dc5f506350f5e2f98aa4873306444d2417987c205e21b7c471095101061b7804083eb16042c883988367097c131861b036500266b1800883d7) (ReplayFast.packedGroup 6 0x142928175031e148c00a822f012e0764314852106c20a4c0ce848712761d5435e838900d6092c03c868b17ee3464008802f1aad01e616387be80b70124002852502ea06342918015012e0764290873700b60d8403c87b50132067424582a5052606d45ff878f01b2036c1f381a6813301e43da81750092025c002805b170e14940c68523002a08bc0ec86290a421444324817b01321b0c1f383e908c6117c0ce8361045e0a94149828d0f1e07140d3c7130cfe0e241c7869900d6004204cc7b506c21cdc304819d09160a4c236878f01b2036c3898389071e01ac04c8d1882f701e43da81750092025c002805b06c21cdc292818d0a46005411781d90c521484288864907c20674361848b052610bc236878f0602036406d87130cfe0e241c7869900d6346204cc6990dfa19fc18083a70a760cca03cc1750092001404b805b0c52121c090405b858e08bc3148511125a0f7c5c385250a46148422e894918660a942c0865b0fd61e34392840700b615ec1b1828d124a119448a892d129230cc49884dd060a12a459d405b845e19241ef845d18660a9432d878d0e6e153c5ad8427126219244588c79128633342578924800b05d411780970c52117404c856b000a24b4163894918660a942c0865b0fd61e3436e824f04ee0fd2002c2870e6e02640e181c50af615ac0ba822f0c52148402d87b50f66067424582a505261e3c3c68c010dba14ac12a824f061a030c002807900ee11b2002c0051a3902660ba852102f60f7c18f80990f0e0aea04cc17b07be0c7c2d383610f661ed41f483e702ea08bc02486290a2219245c38689033a122c152895d0cb60a343c680db0dba20bc12a81bb0186026435286c90cf61a3429c8265034d05ee0ba822f0c521444324828702f61b0a143c09702ea14843a68787050e16e415dc19d0527122c152826c850f24b412b826f858e252212bc22f054a30520bdc175045e025c314845d170e05ec49682c712920a942d28c33050e196c458878d04d21b74417417b8092144432483610b4e1a2429b817b00b60676032897282f7169c324851106c21a242e381750e6e08bc024854f0c52148424582a504da11b44b1878f0f1a036406d8c010dba16e42958255049e1ed44b6830d018602642a486a5034205ec33d417f837608bc34586810cfa1b2412b868c812f01240ba86290a421444324809700060f7c0bf87ad0f5620cc47485a9032208bc15181c1052630a46a281e9037208040ce8047012a1a6412a86b30d9a1b7c36d80d918022e1c361852b19ce0c3c33f868d04de095a149c2a3045e06442a786290da21b7460b824e84030704151822f032216a41ef86290d1e1a0434c86c90402024c10f81e90da21b3c38286dd0abe2e1c127828d19ce036c13482570a561a4c187867a84af14f40d3421f833a011a100c1c1054608bc0c885a90c521acc4d880db008d0676151802d06ce19920bfc521012e000c0ba8629040205fa04bc1750c52148422e8097043e0abc24184a902fe0644100897305522bdc0ce808b196a36b4066864d036908060c885a700b505fe241883f024318bc27c8738812f05d4290892d1066064410f894905521224157821f08ba12a457b819d011632d46d680cd0c9a05fa024c097009205d4090874d19a220cc0ffc2c70941048604b8175009204841b18925125a0f7c31485110c9222c411686c30c6a0cec4a14121925a048447481eb0e6e14bc6b94121925a167429080651292122427a82a50b0220cc31e82928237130c237411589021d8204bc04902ea18a41b08115090e0f4404b4115809201a6032867912e501260ba804912e20c7c0328973091613d441f85b700d20a9447e8beb007d01a624584f5107e0b042db85a70c52196c3c78c011aca061c6f640498236251c0ba81150242114422989310092100c03481eb80ca2522034c4810c52169427a852710661d3438287370f1a0b046cc85e50cb6033449282a503fe23a2024c175022a1204314845d09c601a44a484a909ea20cc02482a504ae23a2024c5a50cb622fc3c78787124a300439b85d909ba01242e08b5b166228645b3818706ba07ac0f781c9040101a61638bbb057620cc150806911d1138e03287eb02ea12044a485a509ea160441988e90b6e00fa090c11b128e045424081750c5211740328949095213d4419848107be08a416084e3030e35943a687530a5a1cdc39481710241138e16082291a96138a296c4810e9a1d4c39b86870bca143c49283c90a5913d67118cb0822b05d4256893109ea1a7416388330322148427d82c7022a11640cf8ac68d3b12ac25987eb095a24c422e84a902ee1164277411b87be05d43148361090e1a7408d84f3012d1af61ef848706221d54062840682eb222435e887d0a4211342438bb109f205d235ec4f511121ce443e466587be070411786b3051a1bcc37a8c01177e2d8c202846c8cc31d643b6464d89661fdc3f58731100918f60bb8e268c5f1ce427a817489c7138c1ac8d6885330a644c684ad12fd0c7e032892b0cea1adc4964185863e003a07ac18501ea18ba0c2c185150518ce0998a488c3f128c46041159b7a04545dd461b9b7a04245dd41758b4e05d21cfc2c1073d184e2578bda8c0b048c6c081248bff0d6c66645f79236226c15188528b8b18ac6cf45bd8bea03dc2fb44d989ae)) (q (ReplayFast.packedGroup 6 0x148422680470b4a196c150803f009a17c201fc94d01ca00fa023c003002612041ef8521000a192444f86130e761d0436e8be9002a236423a8049113e08b442b89cb123e14fc1348ce6802b013400a403387be1e1c39b80330c26256a019c033008e328441a40479bea1e1a019c3df0f0e1cdc02382a90065011e309888080671e1c39b85e50b4a1484226878d0e4a26d43c38b870e6e1b743c786d307be22043d8819109ea10841878033008e024c02488f30abe07046738097105e1b2c6a28269005a05fa023c6dd04aa08b445b4033812a1154204402f800612041ef8521089a00141bd845d058600bc019807911021ec43f787af12b6035c06a80d10b4a23cc4598835055232c40c884f508421e3c3c68787061e1b4c36e873708ce15ec3658c291a8a011c0dc86990d1e19fc04a818880f300cc0018013090200bc066845d058600145f180790b4a22fc650803e80f32efc3c8808b113d00fe648894c805f004c001800500f2186c290844d08ba0b0c5b58bbf0f2216d4017889f0b4a196c01f80d8805f11741618b6b177e1e44290844d0116169432d802f01b332844e5408b88ba13a416185b501160a8406c85db0302325206ccca10131022e407808b0132247c3a4822f037a0382045c52111660abc06d8af90116325203cc0130006001403c845d058613a455e84a701b1036e71d889e81b311741618b6b177e1e4427480d9156a0abc04c40d985422f444e54099939626a444f891f101e17ec42b4079838e1d22019cc210009004e0028c2100f2004c0018005013224740198ca1123e12242ce83df0c9220b44e58cb109ea197c3c6854f0aa20d8c24f88f3199a22b41d889048067247c244891d0b3a1ea43d383df0a4211342888649194220b44e58191196213d4210878d0f0e153c2a8830f0dba127c2f08547115a0fbc1d88255120a024c1a288f3122e05ec01981bf01b9026600288b301b6036403c80031922026406684890b4a07441ef85210c9206441548cb10cbe1e3c3c6857b06c630043698c2912b2104410e89550bc20b5445b819f042e08b423a814d119e09dc13482f302122bf206dc0d900f226844ad88d900060f7c00280db133e22cc42b85e50bc2192439e873b18020ec466889810a9e0cf42a340db91b208b41ef8521089a14443248bfd0aa21b0c3a68cd11166215a06cc65300f2000c1ef8521089a0014288864909b603644d0885711b208b406d899f08222ff46be40db8ca6136c42b83df0a22192406d873b02c2153c668874d19f626041df880f090212cc2978b6a82c3179c1ef85110c9233342a38981065218dc70b872d095a2e2a06dc705076233446d4898081b319242908003089a0f7c03c800501b21224658878d0f1e300406d841118f2235a06dc003091232c427a854f0f1a0f7c32480db1c2a1f6c40483b1199a1fea06dc48919621e1c39b84b30a5e366206cc65309b6026633c885480f3227433c805b80ca227a009c003000a016c009889d184220642ce828107be148422685110c92272c44f84890cb61e3403c81610eed01e6288859d0382148422684890cb61e1c0bd888107be1e3c60086d302ea062c5c387a30f4a182c0158cb300f20b243e980cd01b2036c0bb818d06ca1a0c37c87d31be60264169418d8e6e119c2558d6c82f719241b1859282eb07042ce8d650be6079204cc6371119004e02d800307be148422685110c9208bc04c885513ea1ef42d482a3038201944d084890cb613d4467802b04ae1e3c3c681bb0d861b4c36e82691a8a004c12a409980b60a040018521089a00141bd80651396026433c88568133120411783df0a2219242fd80990e6e2e1c36185e519ce05d436886d30dba1e3c29f8c5304d223620bac099170e339c1ef8511045e192436181c1032216743658d45043e1a6c37c82d304d233ec31a88cf1302267c40783bf12b502660e081910b3a08bc3a686cf0db630544e08cd11a8a09543df8553012a080204bc48900f235ec117888080f3361c32f406b89121602034c80d0cf2203a00ac2c10be1000e29080150006016e6508004802b005470a87f6809303946b54015800a049c00a802f8b6a00fa00ac06912e1001600280970092153c00a8d0912e10056034800582ea18a400a848707be0c440248097000a0b8415b81cb058e121c18885a706c20f7c0ec854f0c52144432487270e4230043898c370e6e16e449d83890afe16dc6bf8187031e010c016806b019a0234008875d16ca1a64115870b0d8608242a4802f0aa218d446b402f933e23bc2ab4005812e0b1c00a83110b4e001448f82c1005e1c9c60087130b7224ec0c3804311de1d9c48e402f802a05d41ef8487012e0b1c002891f00b6150418886290a42102c20380790e221c4c382878f005e16e203cc4870622169c1b084f30711016e18886290a421cf439d8bbf18021c943c885b9081600be125826c802b001404b804902ea23a41ef86290c92005439d88b1045a32bc4a181ff128e16dc1148c0e802b00540e586530a9e18a42888beb11621fac1168d95124a00bc4a18551128e08a46dd856e805f00bc6b7872d0fd60f7c2ef8ccd12620f0c0528c89087100be31a8637128633344984015891209ba002c097009205d4314845d000a148c02d8787002a24b4163894918660a9432d401580b61e1c390870f0092) (q (ReplayFast.packedGroup 6 0xb040918025073e090c1a883a080e3027c65480710845029e11982cb07c22e3408d83e10aed02661a483550a8d025e16882cf114102563698c010a2207041518b6319a230a436585ef06fe2e12049c2a3002a2e12045c6270241021e2c5859480fb040c2fa407b872e07446ba407987ba1db419584530e3501de0ea819a80eb08446a9821280e70cec0d5406f838e080c2c181f880db1a8c4bf40699c7239044a44063891a37ea030c64b0cd1012e165804a80af17fc67b404985ea009417b40478c92081a022c1ef036500fe5688a8104d62b3201dc11d06de0492019c66d113900c616e8316805f0cdc225402d80ca089c011c02300d100a64e586750cee17da013c02300ca1adc034402585e2319a011c6750cee0086032880a803f19dc1c3401b810e340a00cc2671616099c54f826b163d005e2dd83251872128c1ac8b52802b00544f48351002a27a4023850713dd005628a8511002a006c4f9802f062a26bc00f801b13e6144428a8015008a10044fb802f135e00644d98513020626e403d810f137e005c0108d25078a008a010c34b13d9006e00d8024802f006400b89b28037006c4d780150a2a14440228315080a0e0c4fb89a7022614344df401b8a2a144400a83150036009200fc9ef00370e0c1c089a7022e27da00bc129025e04cc4dc89ab076a27ea00ac01f137e00844f98027002e1bec01089f3003226cc00d8015005200c401689de8063005400b802113e61c0c1ab89ef006626ac1ad89fd1c7a00c2019c02113e61c043778033069a27b2019c5150a260ea4197403184162762016c1b70372279431c89fc8043007c4df86fb0d5600644d98021135e01d42018d5c804710b41984021802e1c0437d801f137e00844dc801f137e040c28089f680431ab400c89b30036005428b8515015204a403d8313085a19ec4fd89ed006200b44d589a7077232b40b389e7014e2764105834f13be27f403681b90051007e38080170046007c4f98403004226ba00fc35713de1c043778017003226cc28a8513069a27b41968331065e27ec21283a5003e313a011c6fb0d5600644d9802319aa26ba011c701002e008600c89b30036145c28a810b01ee269c4dc802d00f619ea00fc0191366006c28b8515029e055c4dc89ab00f6012200cc03b00c627ec00c89af00fa007c4f68ccb13e613b408789f6803f00ec00c89af18c205444d58d2f084a049c03189fb00ae26e428a802100c200ca00cc03b00ae26e401f89e9002e145c28a8077003e049c0a889ab003200c433d867d0e021a7c01789f306ae0d344f78d0f13d9007e01d8057137201dc01f89e9002a144c05a8425003e1c2419889ed088627cc2018cd7005d007e01d8057137201dc01f89e9002e145c28a8703005e27cc221802313da101400f89f70cfa00b408989a680c700ec01f89e90a26055438f8c61016a19744f689af084a27cc1988927005d00ee01f89e9002e145c28a89bf0076049c03989af00de27ec0b2815f135626e400c8063006201dc33e869f1a4101ce01d8127137e00fc4f485131a5e109403789fb02ca057c22289ab137227b403183310dfa1a84690406f89f626fa01dc9bf18c226bc01f89e90a2601bc4f984f7080600bc4fd87010df61bbc355803b1aba26e40398bcb060e109419889ec80df197427d89fa809300c433d403f86a200fa023c35313e500fe4f789a30a2a144c1a4835313da00fc4df805702a626e44f38271027a05444d5403f93e614244f7402f8a2a14442018044804f01bc012c35713dd008e28a85110089005600a89bf017626cc06089af00fa031c4f280c913e6268c28a85130a2234bc0598ccb084a0ffc20c89ed1a6e27a200ac01500ae26cc05c80f7135d00560128515137200544f280cb018602f44f989af136602c46308d2f13f6049c0a88425088626ac4f68021875610fa00ac9b9007e26bc05c89b3018a27cc03b80230042009c28b8515008e1d7c364867b006226ac00a802f13b1011e31c89fd004e144c2888554807f009401180210a2e1454087810b13ee269c016803f136602fc03d89f30cf61a5465f835313d100fe0bb8c608067042c4d3402f8a2e144c0d2401587460d6c1a681ab173a151a009c0fb08f616341b9866f09d500162e585cd12b5000e00280130b6a00bc2ec83d50006013416082290ce6111c2fe4003800a004c0178015007e306c0018481139602643c7878718021b4c39b803309561a42019c3df08d2119c2bd8047061636ac021803301ae1f4c36587c6806700cc437404787be119c2b48521089a38342934015800a004c0178015007f16d41b48518802b0014009802f183600fc00a84dd184500fe6ea89ca802b0014009802f0a42000c2408c1b07aa17642da844d002a227c44685a50cb61e3c3c687870da61c9439b8915022a0c2c2bd8dab0086013440c8e1b03cd00560028013005e148400184811836113400a891f120a169432d878f0f1a1e1c36987250e6e245408a830b0af636ac021804d00671b2c4164015800a004c01785210006306c226803f002a00ca01fc22f1baa1694240865b0f1a0f542ec85b50c9233f42fc854f09ea21042e288508067215c0e082ac805f004c0028c1b005e000c00984810a4211340028033007e22044ad8cb10b4a196c41a82a5116623ca01fc0050006004c240802f0066) (ReplayFast.packedGroup 6 0x38c08a82cd060605dc0ab817b04fe007c1c64017822a12dc07182cd1c3e037404780db031e021403f8121002e048a047c3f70246038c16680ab00ff038c25183e10c961e6c3cc83b102f6038c166864b00da18dc0bb8e1f01ba0f842608775019a2db40ab404f8ab6321c64b866b069205f429940458072350c0104039807200fe35b8114807300fc1688133099a199c093803901920114071804f0f3624642b6827f0bda0422027c72f009d011601c80c9007e0b446d382b50b7e037201cc07f007e199c093800984fe125c1f6865119c2126404f82bd00ea11dc1558125013603bc07a8d49046e0ddc0f6800909d6179c0228038807f0b4409984cd0cce0294093863702c203640ab822d011e032405a80db034e0a3c3cd879917f61cbc5b48273169609ec13c81a300fe0fb45ef80e3007e071c066845104c21aec12081c502e60f8c1f2878a816b04cc0ab822d05a2133405286370bc2040c2a6832901fe09cc13b80b50e5e33a421b40b585a202d207fc2d101fd040e0ab822d05a206845a580ff97f602d63cd80ab89960cec090408f845a0b442668647014a18dc1ee862b1986036c2f0808f03422d2c3708bfb1c2e1e6c2b68918811f18dc0b5854d02460ca43ba85ce80fb01f4091407f8266037403f80e305a2133433380a5024e0b5415786bf09ce2a8203ec329190e036a027c021062e032412f8132807f04cc010825f03760322016c17515ad007e024800180020ba43cb400188c20b64000400d835a007a000c02500020b9c006811d175200041738025001a0474106812502aa00b416d82e908d611c42738425184a082401d837b011e00fc286840c807f299450f8a47150200fc69486af015500360aa802d05ce0094630800d00020b9c17480250206013c321845b0c09013e012835b00f9003610681be8003055401682e7004a083400080ff18c206fa000c1d7044e0b6c0db820d02aa00b417382e9004a00340f8819702de013c30b845905aa083c2dd80b5037e0004235400d841a0b9c1748025001a04bc64d81a503c6092451d812b14bd078e527812b155d04be006864114b20924122812f149d075e174863e834b294455941558446089c16d82d5005104c662880f10462075a016c2db005903ee0f18048805f0abc64880ed03aa03a46188459005e003a039c6b7034a05540ee81d117be038425982af1922075402480af01f60bc4144876900e635d207dcc9101d20abc0ea80ed001e317430e813101f6116401741a5835e19d416885d1044e176c0d28697055e075421981aa82632a6c593813115b1078e2ae82fa83c305dc16b8b5483bf057c072819100b5007e00f891c835b19dc33a80e282f70af40ab4109831e10c40914031804600c40b18109150a06b4061867900c9042628284fb02122a9a087c17b11ae19d4087410b8962042a0eec5eb004600c4165801e83b7110424c8355036107664b886750191063e4c8828f0229058e0118031014a01940c7867902a1043e0bd812880eb001c1c840138476043a003c35708b2004c31c8177004a180417582ef03b209fc01180b500620d4c12680070e0e058c2998c5d00ea0ff418d8029014a08e203ac031004601942f580a5152e296c5518a9d1516092c2928894800f00c405a8023042208fc03d80071bda00a41fe80650bd633ca003c23f073a084c03a82030bce3544003805e83b30bac5a441558d6e05520e5c5971bc106be0d78027044e15820d7c1af0c75071e24c85bd08ed06be2b28026822f03dc03e4083883610f40d78119022e096c04141bf840a18b42cc41bb89320e120dcc3d70c0906de01981b58cf219dc02d40bb8a2202ea0ccc6a7171503d624a80ef0331006607a8505003106ce0fb811e815f2ea414f80ae80ef0adc1598076821f187411e836b001d04363308542815b0b6405640d18d6e23a433a80d08217008c259898c802706d4086810f02ee03dc085864f0ce20124009827f081e147a085c10b02ee043c0868025036a0d4c024827f08b6158428f86510562056c0d941b585d60e420d9c35706b60e6c13e81db0353251c33a80d4828309fc0244087828218ca00dc0870422006c21e406d81c608cc094406580ca01b2014c065005100160328004803f019400f403380ca00ca01dc065007500c603280308047019401141a780ca0f1a0d2c0650b35067e03283988337019435a418f80ca1aa20c6c0650779062e0328d7683130194248418180ca17520bfc065094105ee03282dc80d30194034403980ca00e20bac0651395059e0328d1682cb019441e416180ca1eda0afc0651331055e032889a82ab0194407415380ca23620a8c0651301053e032891e827b01944cf413380ca25f2094c06511a9048e0328994824301944ab411b80ca256a08ac06513410396032885681c7019448d40e180ca263a06ec0651315036e032899a81b301943dc40d580ca2512068c06511cd032e0328852819301944b740c7847a003a062c3570ae1030e03284bf09722602060c0c1018628a40ee8a228187078c0f08aec81832bcc58681df145902fe0c88629139102f62678ac281770f7431380608173167c2d58619128d02ce10e82ed1b3502c60c887050dba15f2053c649014d01666c78c6b03520d0a020c0e300b20102005c317098618dc322800b0caa029a054c5c3009a)))) (q (q (ReplayFast.packedGroup 6 0xa401083550055006e01b801b089500ae3bd837508fe0a72006c00d004f004433a86b710190086008802b083d00366a180110012121422e829900ca19d41f0800d17d636b411a8855021e08ac44e863709c900360bb801503b2004433a8009090a003416c8cc1004203ec42a889d005209dc312822f119e180c011c9470642265a010c27f057a027c13183f508b610ac21480708013011401180210011008e022800900aa005424e87f480131adc0068027004601542f58045006a004400b81bb019a015c5e682a50012227202bc023006a01540228027002217ac00b897f101a06ec06684b9014a18dc05c82330de21bd45f48bfb0e5e1ae43c98273028e09dc0b885050a16383c004843502ea10ea02ac1771a86011400a81d90932014e22d85f4808b004433a86b7131900d635b8035002e263201cc27f184900d601c801503b2115c31d849906aa320a011c8c700460c5a015c3211731009e00a81d88047005400888bb063a30d200ac0231a86004433a8023002a385448e4015804e1e1c5c3878d0dba1e3c3698015113a08bc00882a5004605dc31182d9198203ec42a82770b5a0704417825111ae1d2c0c389f5012203346bc80b3132202b428986351b4225644b3897f0d8e26341ae812c804f004400a889d054a123c3118035092621546508946802b09fc00a83f50045005600a899d12fd00560118015046a247200ac01110aa123c31182a7006a1e34008862307ba0af400a806111ad008e0158017004e008c35b8011091e188c46b8de310aa00fe13f8e0f00ea32e2015c0170d6e008c44e82810bd6005c35b8011091e008c013803f131a08bc15287bd0f76188c342802b0e321cb442a8ca1128e16ac24980df12ba1e3c06680cf01a615cc0e18713008a25fc5b789590b0e12f467a83af170234f417f8d9d09f90116013825f062d008e35b8023008a0c5a023c00105f9011635b8011091e188c02280530216005c4c68055113a08b402b897f08a6097c023872d0aea37fa02bc65304e20b540174055855e1adc00b8011091e188c69d809100aa25fc3ab841701ee00041c6405584be1c8c15f40538042011635b800c807f035c03582a5045e15ac2b4828d0dee35ca010c2af0261007e15e8140802f19d4008c017007e004402b845718ad004600880dd008a038c02a802101ae007c064818d00a62daa01fc03f00af0154010801101ba011407180d5032a014e02982c9002203745df829705b6045201fc123007e005c02982c90022037402280e300aa008406b822501920fac65080cb08ae187c12e815680ab0b64029c04501c6004406e801716920454029802101ae0b3c1128c650191014e00b899d02ae2d2408a8045002203740bb81290a3a0c0c06484571c5a0d642b340458d6e0abc70a8021003e004406e8017022a011414b8bbf02520b5424b8c9103aa055c06680e901da0c0c24d80c901aa115c12c404585a204a200fc01101ba007c0108167095e04542708120803f004406e8017098e132402a81148023004402281148023004400f84bf0041004602b801108e611c40668045022a005c26781210ba6007c01083f30ca20c5c1688b8f0f3a1e64389871d16d2014c07186c504c2032c2b58ca101aa33d4194806d00ce115c631406d81aa088c064818919922e0409180430b1e060a029c0f10023015c00f8011033e311a008c045022a005c02b84cf0242174c00f8021062e2e3c3cc8b690f3a1c4c07182cf00da1b1413080cb0ad615ec0e2822300fa014c03f80d507b2066c55882210dae2fdc0088b81071611fc0c4830b18d901fe267847880fb1e7438e8045022a005c02b84cf0242174c00f83af08f20352036c045022a005c02b84cf0242174c00f8021062e2e3c3cf86870f362fec3ce871d0c6201b407182cf07e6177406a83af00a204ac09d827504e6068413b807d0b2e16341bc81cb000235c203ec01700ae133c09083f30bba066c022801f16e611fc674850e80af011408a801f0042005c1f980570242174c18b863105a22e3c3ce879b0e3a2fec03e847d0b2e16341b6860f01aa066c55d83af166e014409d800105aa08540368df680fb011408a80570242174c00f8021062e2e3c3ce871d002e0fcc67f80eb01aa33d4194844f0a35015e0228115002e0fcc02b80db003e008403e80e3059e0a3c3cc8b690f3a1c4c5b8847f16de03341b98651062e1b1413080cb0ad615ec26d8607024601fc19c82e480ff035400b83c907122ea41888449019101f6709801680ab0c9c0904045802e00e62688c44803f005c0738db3002e134c00f83f318e604845bb80d507960f6408a80f30a3a0b6459b401f802e36fc00b83f3022a12ec6398120802f04a400b80391c2a008200bc133008a045407182cd002e03542c880dd096e00e401080550f3a1e6c38e807f0242007c2e9819b06be1db41d680c9187a01f203fc72f096e18dc71080c917160ca436c405581ce045407182cd0996048426b805d02ee2d7200fc045022a04cc25b801701aa038c16680390042048426585d303360d7c3ce87990e3a2ef43b683ad1896036c19480dd07da039c24c8d31088216341bb87850a8e340c04081da802f011408a80e30072008409984b7002e0324229801f01ba015426c812080ab0f74166863709961e6c39780bb00aa048c2a580da803f) (ReplayFast.packedGroup 6 0x10c2c440018d6e053c0a9823300160f440a8863700120b2c05280c3000206040ce845304be1cb439a872f16d21ba43a282730a1e09dc0b88e0f0052039415081c117cd000635b81510012030c0a9814f0596049c31b82330016178c02d800108a201e40708069032a029c0bc873b048e1b8a000c6b70bc6016c0a880090186054c052814f059618dc119800b002a1e8413981a104ee00342f1805b02a2030c0a9814f0596049c32881bb09320fb40e38089019a03ac07780750032383c014800101ca00c408081c119ce13ac0a486f30bce014404a821502be073c0f64015818605440a980a5024e18dc37086e7177a1ccc0ca843501c20f6c009c45b038d00360708069014e091c0bc4009801206bc35b8151001a054c31b814f0466192c00580130302067422983dd02da057c02b81530c6e046c00284b509e204f46438329033233d2009c6b70026039400481af02a20034073800b07a2053c32585e3093237bc6938d3302ea12ac08d800503fa1634278813d0f0a013c0be815f0132077c2888b0106fa2c12009c009035e1adc0a8800d01ce053c325800b00ae046c00984b509e2178c69980150279002635b8151001a06bc073800b029e07040728057002634cc1bc858d0b0a37bc24c85e303fa046c0de83d1002a04f41a3810d0ee20cac0d0854f03162adc35881590a622e0c1428009083206cc59440158b1a12643c284410132340c04e81b08027046c0a981510c6e067402288e3027a19ac0af400d835e002c1e886b7029e16840708069095a312c1f0877f0e7a1c7400685730382039400e83af1976046a006c5a106c20f44625873d0e260e24185814f0c9600343a78dc30a26057c09e85350ab60f3c299857f192e178c0be400d8b420d841e88c4b0e7a1c4c1c4830b07c212b40a98637029e08cc2e4800503ea04f465d82d9003e016c30886290572057a005c00d00161adc0f5400b802619e400581af05c600fa009c17f001606bc00980d1055e01ca009c00d002608cc4584013801a002c0d78177002621f415e80368027002c0d7800d02ee0b6407d8277008e20cc0098181119e019449e4013801606bc006817705b203ec13b804710660194009893d08fe233a009c0fb04ee00340238833054a01b4032893d020a1354467854f061601a401983571905002e00386b702fe0034068800b126e004c029800d002621f431282a51162019449e80491066378c651847f03021bc41f680b08017003424284b301a2035c009800b10fa0a940114007855e365c00381ae801b0034008401380da0af41c6803500ea3392008c03500b90036333817e8017034404b8614800f0b5400580251922004c3b182af001a03c407e80f701f2001c0ea8d3b004e01dc0cb80c102ca2c94537801115f9002e00582c48023092c0da400b801615740ea8c91024e1d8c64a861d047a00340788011002a13a45d48038802b07442f38bc10436019c2a280150611002e2ae8c91024e00f4111805f04321614648803d192a004411e861d03aa01f464880f10bce049c3b183b909ce0c24040800a802738540e882c9015e01ec24b82c90aba2f44009802b08b6045a009c55d192a2f44076801101e200941118e150ec600bc14d807f002e1da418c8335002501ee15782c905f207545e88c951c2a074403d828916be0cec0a6408183a2194c1c983b280fb16bc03e40158bce0d441e0400b855e075464880e901da003c70a876309d20dc419f8c95092e194c00a81250016105413881fa802b003c274837118621cfc00a84190141019e00783410355017603680670065014e068822f022100e6029805d0072290409b8a8280ff06bc0ad84e700a7188409a813e809b014c16084a3009a00941f880a90392073401340538946014a02ec0390272051451e405780ba179c26b8b1306961b62024c05706b2012203ec00f066a131203cc3ed038d002620e8bc7013a061420d4007800e0022018c5e9006101ce0f0800880e317a40ee406d844e0022035c5e900e5019e062800880cb16c40044037806e002202bc663001101562f4860e8093342400440479b92002201fc5d7001100d62b2800880671804004402b9b02376c050402781fa03dc03a841c802f0f5c61640158326112c19f84e8800f0abc11382f900921594003863a802308ec063400d81da329a005c3b7077203a407686530c3a08ec1488295001e049401d83bb072a0c22004c6b700220024006848500150036008800d002e0a9c152802b007e00ca006c0110cae00540ec800d024e0024013804700660aa401584a511660c5c0d4822d00aa00d420980b700ca058c4db85a280ab00440238033055200ac2528659004e00540ec800d024e002422e8c6509ce02dc0b18aa6808f00543be81d8808b12d403c40398286021a01bc227071900d6118800c802f005c48e402b802e2152011c6ed051615ac5ca400b802e00544b8800d024e31940068127001211740858017004600544b8801112fe139c005865b0c061e1c0d48737170e128c0f98b31055e2472005c017001a049c00480110056002c48e4023802e00442d585a5004500ae00a801712e20044312877d1139009e00684b30011008619480a303f500360068021004d00a6023804880430054008817709be076416c803908ae38b4612810f036e09dc1168e151982)) (q (ReplayFast.packedGroup 5 0x843bd8091061602fa014c6790cee00a2012c6790cee0094014c0070001009633c8677004a3284009402596ee06bc33c86770f12005c00d82cb19be03bc07580cd003e1b143798c01004a33444ce8008804b007c29086790cee153c02c8024803f19e433b800700020c8400f40278d6e077a001c6b70005009635b818a80471adc0ae40218d6e05d200fc6b702bd007635b819c80371adc0a940198d6e054200bc6b7029d005635b813c80271adc072400d8d6e0382004c6b700b5001635b83ed002500060008459000a1adc0058009000205dc632819d002a0032004c0050e261adc00583d1029e16840008cb90012038403483611c160e24021830b002e06e402d8c01029e1684716854f00320394191815f0c5214a40c382230119006604a809302be17242ad813c802f01a4070800b02a60b04072804b035e006c1eb81191a45002600286b7029e002c65c805b00120b040728095002a057a004c6b71972001400b81fd001200b200bc3f318e62dbc5d480bc8013002c2d0811b03fa140c23f849900120672002c6b7029e1b9439e8017000200644ce817508b200141f58e2d003e194400e83550105007e150802902a6267402d822f04ee002c070806905be06540d7864b095613746248ba3023618243068285050609cc01083cc80372b8c27784dd03f9001635b80010032116439e800b033a001407083d70a8212ac27740058d6e000400c899d00b606743158181002e0a84014817508b2053c11782770dbe007400d800516e207f4571401d8d6e005c000899d044605d2002c00b07a2192c2d08043020e2dbc08d800503fa0d7c5c081d302961c3c38a84ab09a60a1438b81af0d820ebc09589c4803702341218187025a094c048811d00762ea4561401980021d1c39e86b700160f440a7817102ee06bc0ca80e11b8e046c25e801908a2115c0c0850e8033002c35b8001029e1cf40bb81af032a03846e381fd004a005c15083d1197205d41e982eb00e22ccc27f811300dd005e35b8017033a006400084571c5a31940bb835915ad006635b814f002e06742f1805b0de60b042ae80e519ce0b24035800108b20fac716834f0035005e39e86f30d6e053c00b82bd0582016c0728ce70fb20b24066806b02ee000422c8df3023607f42f281d309a6038200bc00b091a1c9c35b83d1002e057c0458b5101c2054400c801d004a371c08d81fd1932153c1fe401d86221b7c0a7899d0052016c13b822f0a7e01c407285b30446153c2f983fd06a22c3a00cc177025a134c02a8558802f000422c80158ac618ea006c7131802057c5b08cc90a9e062c666811a80131c4c0318b8102be) (q (ReplayFast.packedGroup 3 0x5401186d10de2079467387d9043a0b240668cdb0bba0fec1fc800f0082006c16581ae804719dc33c8009004a006400f801707ba18a42888028800f19e433b8ca10001000e33c86770012007c00180070026008c0268000804719e433b8009003e000c00380130c52009400c85111166006c005822d0b45001e33c86770046001c00b4023803e19dc33c802500320f8431485110502000425180230053018400d402385460704117801f03221174012859d0da21bc40f48ce70fb232cc02182c9019a06bc0bb80231a5e047a012c01f0cf219dc012800d0052001c00b899d0012000c117804d0946115c1f58cd90026) (ReplayFast.packedGroup 2 0x22178c33c8677004a006400f8009000600340008c510f12127400d847f0016007431b822d07a20f742298c3d0af205b2000c6770cf2000c00680250002001c00e8e1f0009001e33c8677002e001c00981c10042007c29080270002000c0068009004a00642ce83dd02d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20478 : (runProg 6 (evenMask 217) (s20478,get4 s20478 0) p20478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h100 h112 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20478 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5035,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,Z6570,Z1125,Z1125⟩,Z2147,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z421 65),Z5372,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z7192,Z1447,Z1447⟩,(R u48 Z2349 48),Z3323⟩,⟨⟨(R u78 Z684 78),Z5553,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1680,Z7540,Z1680,Z1680⟩,(R u48 Z2467 48),Z3632⟩,⟨⟨(R u65 Z845 65),Z5816,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1935,(R u117 Z2738 117),Z3861⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5098 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1206 u23 23) u32 32),Z6787,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,(R Z2187 u122 122),(R u57 Z2951 57)⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R Z5419 u91 91),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1500,Z7262,Z1500,Z1500⟩,Z2391,Z3385⟩,⟨⟨(R u78 Z701 78),Z5657,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u100 Z1750 100),Z7733,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2560,Z3707⟩,⟨⟨Z917,Z5871,Z917,Z917⟩,Z1975,(R u53 Z2756 53),Z3886⟩⟩,⟨⟨⟨Z225,Z5164,Z225,Z225⟩,⟨Z1288,Z6908,Z1288,Z1288⟩,Z2222,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u4 Z557 4),(R Z5477 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z7401,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,Z2413,Z3477⟩,⟨⟨Z723,Z5700,Z723,Z723⟩,⟨Z1803,Z7834,Z1803,Z1803⟩,Z2634,Z3741⟩,⟨⟨(R u53 Z1032 53),Z6318,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2026,(R u117 Z2788 117),Z4911⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z5323 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1339 u122 122),Z7068,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2299,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u78 Z626 78),Z5526,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u87 Z1594 87),Z7474,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2447,Z3574⟩,⟨⟨Z746,Z5764,Z746,Z746⟩,(R u53 Z1879 53),(R u124 Z2703 124),Z3795⟩,⟨⟨Z1090,Z6462,Z1090,Z1090⟩,(R u57 Z2095 57),(R u117 (R u87 Z2845 87) 117),Z4971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5050,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1160 87),Z6614,(R u87 Z1160 87),(R u87 Z1160 87)⟩,Z2159,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z428 65),Z5381,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1470,Z7205,Z1470,Z1470⟩,Z2354,Z3341⟩,⟨⟨(R u78 Z688 78),Z5561,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1706,Z7584,Z1706,Z1706⟩,(R u48 Z2472 48),Z3644⟩,⟨⟨Z869,Z5831,Z869,Z869⟩,Z1945,(R u117 Z2742 117),Z3874⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z5105,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨(R u96 Z1223 96),Z6820,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2195,(R u57 Z2955 57)⟩,⟨⟨Z515,(R Z5427 u91 91),Z515,Z515⟩,⟨Z1518,Z7297,Z1518,Z1518⟩,(R Z2395 u112 112),Z3417⟩,⟨⟨Z706,Z5668,Z706,Z706⟩,⟨Z1765,Z7748,Z1765,Z1765⟩,Z2582,Z3713⟩,⟨⟨(R u87 Z956 87),Z5998,(R u87 Z956 87),(R u87 Z956 87)⟩,Z1984,(R u53 Z2760 53),Z4419⟩⟩,⟨⟨⟨(R u78 Z262 78),Z5179,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1302,Z6937,Z1302,Z1302⟩,(R Z2238 u123 123),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),(R Z5487 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1553,Z7408,Z1553,Z1553⟩,Z2417,Z3498⟩,⟨⟨Z731,Z5707,Z731,Z731⟩,(R u100 (R u68 Z1848 68) 100),(R Z2661 u123 123),Z3762⟩,⟨⟨(R u117 Z1056 117),Z6330,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2030,(R u53 Z2807 53),Z4940⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5332,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1348,Z7125,Z1348,Z1348⟩,Z2318,(R u64 Z3221 64)⟩,⟨⟨(R u78 Z631 78),Z5531,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1637 96),Z7480,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2451 u112 112),Z3579⟩,⟨⟨Z752,Z5779,Z752,Z752⟩,(R u117 Z1900 117),(R u53 Z2724 53),Z3808⟩,⟨⟨Z1101,Z6537,Z1101,Z1101⟩,(R u57 Z2102 57),Z2859,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5076,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1176 87),Z6654,(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2167,(R u57 Z2929 57)⟩,⟨⟨Z440,Z5393,Z440,Z440⟩,⟨Z1479,Z7236,Z1479,Z1479⟩,(R u48 Z2362 48),Z3355⟩,⟨⟨(R u78 Z692 78),Z5573,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1729,Z7646,Z1729,Z1729⟩,(R u57 (R u53 Z2512 53) 57),Z3674⟩,⟨⟨Z882,Z5853,Z882,Z882⟩,Z1952,(R u117 Z2747 117),Z3878⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5134,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),Z6845,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2207,(R u57 Z3012 57)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5453 u91 91),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u96 Z1530 96),Z7337,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u48 Z2404 48),Z3430⟩,⟨⟨Z711,Z5679,Z711,Z711⟩,⟨(R Z1789 u36 36),Z7763,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2608 u122 122),Z3721⟩,⟨⟨(R u4 Z980 4),Z6138,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2003,(R u117 Z2780 117),Z4551⟩⟩,⟨⟨⟨Z281,Z5186,Z281,Z281⟩,⟨Z1311,Z6982,Z1311,Z1311⟩,Z2242,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z612,(R Z5501 u91 91),Z612,Z612⟩,⟨Z1572,Z7434,Z1572,Z1572⟩,Z2439,Z3530⟩,⟨⟨Z736,Z5731,Z736,Z736⟩,(R u100 (R u68 Z1857 68) 100),Z2667,Z3780⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),Z6378,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,(R u48 Z2044 48),(R u53 Z2818 53),Z4948⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5352,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,Z7142,Z1363,Z1363⟩,Z2325,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u78 Z635 78),Z5538,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1649 96),Z7519,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2458 48),Z3593⟩,⟨⟨Z758,Z5785,Z758,Z758⟩,(R u117 Z1909 117),(R u53 Z2728 53),Z3830⟩,⟨⟨Z1114,Z6546,Z1114,Z1114⟩,(R u121 Z2119 121),(R u64 Z2876 64),Z5013⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5087,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1180 87),Z6692,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2177,(R u121 Z2942 121)⟩,⟨⟨(R Z462 u14 14),Z5410,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1496,Z7251,Z1496,Z1496⟩,(R u78 Z2381 78),Z3375⟩,⟨⟨(R u78 Z697 78),Z5580,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u100 Z1739 100),Z7675,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 (R u117 Z2538 117) 121),Z3682⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5862,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,Z1971,(R u117 Z2752 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5149,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1271 121),Z6878,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2215,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z548 4),(R Z5467 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1535,Z7383,Z1535,Z1535⟩,(R u48 Z2408 48),Z3465⟩,⟨⟨Z715,Z5693,Z715,Z715⟩,⟨(R u100 Z1796 100),Z7805,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2620,Z3735⟩,⟨⟨(R u4 Z989 4),Z6253,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2021,(R u117 Z2784 117),Z4715⟩⟩,⟨⟨⟨(R u87 Z321 87),(R Z5315 u91 91),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1317,Z7043,Z1317,Z1317⟩,(R u124 (R u100 Z2276 100) 124),(R u64 Z3174 64)⟩,⟨⟨Z618,(R Z5508 u91 91),Z618,Z618⟩,⟨(R u96 (R u87 Z1587 87) 96),Z7450,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,Z2443,Z3547⟩,⟨⟨Z741,Z5749,Z741,Z741⟩,(R u100 (R u68 Z1863 68) 100),Z2693,Z3787⟩,⟨⟨Z1076,Z6409,Z1076,Z1076⟩,(R (R Z2080 u72 72) u112 112),(R u117 Z2835 117),(R Z4962 u91 91)⟩⟩,⟨⟨⟨(R u1 Z396 1),Z5357,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1396,Z7170,Z1396,Z1396⟩,Z2345,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R u78 Z680 78),Z5546,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7528,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u64 (R u48 Z2462 48) 64),Z3611⟩,⟨⟨(R u1 Z814 1),Z5809,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1917 117),(R u53 Z2733 53),Z3839⟩,⟨⟨Z1121,Z6554,Z1121,Z1121⟩,(R u121 Z2126 121),(R Z2906 u128 128),Z5021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5043,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,Z6602,Z1126,Z1126⟩,Z2151,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z422 65),Z5374,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,Z7193,Z1450,Z1450⟩,(R u48 Z2350 48),Z3325⟩,⟨⟨(R u78 Z685 78),Z5554,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z7552,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 (R u48 Z2468 48) 64),Z3633⟩,⟨⟨(R u65 Z851 65),Z5824,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1937,(R u117 Z2739 117),Z3866⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5100 u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z6797,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,(R Z2188 u122 122),(R u57 Z2952 57)⟩,⟨⟨Z493,(R Z5421 u91 91),Z493,Z493⟩,⟨Z1505,Z7263,Z1505,Z1505⟩,(R u78 Z2392 78),Z3390⟩,⟨⟨(R u78 Z702 78),Z5659,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u100 Z1752 100),Z7735,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2573,Z3708⟩,⟨⟨Z932,Z5914,Z932,Z932⟩,Z1976,(R u53 Z2757 53),Z4309⟩⟩,⟨⟨⟨Z228,Z5168,Z228,Z228⟩,⟨Z1299,Z6914,Z1299,Z1299⟩,Z2224,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z5479 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z7402,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2414,Z3481⟩,⟨⟨Z724,Z5701,Z724,Z724⟩,⟨Z1805,Z7837,Z1805,Z1805⟩,Z2639,Z3756⟩,⟨⟨(R u53 Z1041 53),Z6322,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2027,(R u117 Z2789 117),Z4913⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z5326 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1340 u122 122),Z7071,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2308,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u78 Z627 78),Z5527,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u87 Z1599 87),Z7475,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R Z2448 u112 112),Z3575⟩,⟨⟨Z747,Z5766,Z747,Z747⟩,(R u53 Z1885 53),(R u124 (R u100 Z2706 100) 124),Z3801⟩,⟨⟨Z1093,Z6478,Z1093,Z1093⟩,(R u57 Z2097 57),(R u117 Z2846 117),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5052,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1161 87),Z6618,(R u87 Z1161 87),(R u87 Z1161 87)⟩,Z2161,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z430 65),Z5382,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1471,Z7206,Z1471,Z1471⟩,Z2356,Z3351⟩,⟨⟨(R u78 Z689 78),Z5562,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z7601,Z1712,Z1712⟩,(R u64 (R u48 Z2473 48) 64),Z3645⟩,⟨⟨Z871,Z5833,Z871,Z871⟩,Z1947,(R u117 Z2743 117),Z3875⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5111,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z6826,Z1235,Z1235⟩,Z2196,(R u57 Z2956 57)⟩,⟨⟨Z517,(R Z5429 u91 91),Z517,Z517⟩,⟨(R u96 Z1527 96),Z7301,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2401,Z3420⟩,⟨⟨Z707,Z5670,Z707,Z707⟩,⟨Z1782,Z7754,Z1782,Z1782⟩,Z2585,Z3716⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6061,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z1995,(R u53 Z2761 53),Z4509⟩⟩,⟨⟨⟨(R u78 Z263 78),Z5181,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,Z6940,Z1305,Z1305⟩,(R Z2239 u123 123),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z5495 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1565,Z7412,Z1565,Z1565⟩,Z2418,Z3500⟩,⟨⟨Z732,Z5717,Z732,Z732⟩,(R u100 (R u68 Z1851 68) 100),(R Z2663 u123 123),Z3763⟩,⟨⟨(R u117 Z1058 117),Z6342,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u48 Z2032 48),(R u53 Z2808 53),Z4942⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5334,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,Z7134,Z1349,Z1349⟩,Z2319,Z3237⟩,⟨⟨(R u78 Z632 78),Z5534,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1638 96),Z7483,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2452 u112 112),Z3585⟩,⟨⟨Z754,Z5781,Z754,Z754⟩,(R u117 Z1903 117),(R u53 Z2725 53),Z3809⟩,⟨⟨Z1104,Z6538,Z1104,Z1104⟩,(R u121 Z2112 121),(R u64 Z2864 64),Z5001⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5078,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1177 87),Z6658,(R u87 Z1177 87),(R u87 Z1177 87)⟩,Z2169,(R u121 Z2939 121)⟩,⟨⟨Z450,Z5396,Z450,Z450⟩,⟨Z1485,Z7238,Z1485,Z1485⟩,Z2365,Z3359⟩,⟨⟨(R u78 Z693 78),Z5576,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1734 u36 36),Z7649,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u57 (R u53 Z2518 53) 57),Z3675⟩,⟨⟨Z885,Z5855,Z885,Z885⟩,Z1957,(R u117 Z2748 117),Z3879⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5137,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1248 57),Z6853,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2210,(R u57 Z3013 57)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R Z5460 u91 91),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1531,Z7343,Z1531,Z1531⟩,(R u48 Z2405 48),Z3441⟩,⟨⟨Z712,Z5683,Z712,Z712⟩,⟨(R Z1790 u36 36),Z7782,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2610 u122 122),Z3722⟩,⟨⟨(R u4 Z982 4),Z6193,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2007,(R u117 Z2781 117),Z4585⟩⟩,⟨⟨⟨Z290,Z5188,Z290,Z290⟩,⟨Z1312,Z6995,Z1312,Z1312⟩,(R u48 Z2243 48),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z613,(R Z5502 u91 91),Z613,Z613⟩,⟨(R (R Z1578 u23 23) u32 32),Z7435,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,Z2440,Z3531⟩,⟨⟨Z737,Z5745,Z737,Z737⟩,(R u100 (R u68 Z1859 68) 100),Z2679,Z3782⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),Z6382,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,(R u100 Z2057 100),(R u53 Z2820 53),Z4951⟩⟩,⟨⟨⟨Z387,Z5353,Z387,Z387⟩,⟨Z1364,Z7149,Z1364,Z1364⟩,Z2336,(R Z3263 u123 123)⟩,⟨⟨Z641,Z5541,Z641,Z641⟩,⟨(R u96 Z1653 96),Z7522,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2459 48),Z3594⟩,⟨⟨(R u48 Z767 48),Z5788,(R u48 Z767 48),(R u48 Z767 48)⟩,(R u117 Z1911 117),(R u53 Z2729 53),Z3833⟩,⟨⟨Z1116,Z6549,Z1116,Z1116⟩,(R u121 Z2121 121),(R u64 Z2877 64),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5090 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1181 87),Z6694,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R Z2183 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u78 Z472 78),Z5413,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1497,Z7254,Z1497,Z1497⟩,Z2382,Z3378⟩,⟨⟨(R u78 Z698 78),Z5582,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u100 Z1740 100),Z7685,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 (R u117 Z2544 117) 121),Z3683⟩,⟨⟨(R (R Z914 u66 66) u84 84),Z5864,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,Z1972,Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5153,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),Z6891,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2216,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z5469 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1536 78),Z7385,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u48 Z2409 48),Z3467⟩,⟨⟨Z716,Z5694,Z716,Z716⟩,⟨(R u100 Z1797 100),Z7812,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2621,Z3737⟩,⟨⟨(R u4 Z990 4),Z6262,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2023,(R u117 Z2785 117),Z4717⟩⟩,⟨⟨⟨Z322,(R Z5317 u91 91),Z322,Z322⟩,⟨Z1322,Z7044,Z1322,Z1322⟩,(R u124 (R u100 Z2282 100) 124),Z3183⟩,⟨⟨Z619,Z5521,Z619,Z619⟩,⟨(R u96 (R u87 Z1588 87) 96),Z7455,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2444,Z3563⟩,⟨⟨Z742,Z5752,Z742,Z742⟩,(R u100 (R u68 Z1864 68) 100),(R u124 Z2694 124),Z3789⟩,⟨⟨Z1084,Z6418,Z1084,Z1084⟩,Z2083,(R u117 (R u87 Z2836 87) 117),(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5359,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1397,Z7178,Z1397,Z1397⟩,Z2346,Z3317⟩,⟨⟨(R u78 Z681 78),Z5547,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7531,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u64 (R u48 Z2464 48) 64),Z3613⟩,⟨⟨Z833,Z5810,Z833,Z833⟩,Z1924,(R u53 Z2735 53),Z3840⟩,⟨⟨Z1122,Z6557,Z1122,Z1122⟩,(R u121 Z2128 121),(R Z2907 u128 128),Z5028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5046,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,Z6606,Z1127,Z1127⟩,Z2154,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z424 65),Z5376,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,Z7199,Z1455,Z1455⟩,(R u48 Z2351 48),Z3331⟩,⟨⟨(R u78 Z686 78),Z5558,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1694 65),Z7553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u64 (R u48 Z2470 48) 64),Z3641⟩,⟨⟨(R u65 Z854 65),Z5827,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1939,(R u117 Z2740 117),Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5101 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1212 87),Z6800,(R u87 Z1212 87),(R u87 Z1212 87)⟩,Z2189,(R u57 Z2953 57)⟩,⟨⟨Z512,(R Z5423 u91 91),Z512,Z512⟩,⟨Z1507,Z7281,Z1507,Z1507⟩,(R u78 Z2393 78),Z3412⟩,⟨⟨(R u78 Z704 78),Z5662,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1755,Z7737,Z1755,Z1755⟩,Z2576,Z3710⟩,⟨⟨(R Z940 u23 23),Z5974,(R Z940 u23 23),(R Z940 u23 23)⟩,Z1977,(R u53 Z2758 53),Z4311⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5170,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1300,Z6922,Z1300,Z1300⟩,Z2233,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z561 4),(R Z5480 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),Z7405,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2415,Z3483⟩,⟨⟨Z725,Z5703,Z725,Z725⟩,⟨Z1808,Z7840,Z1808,Z1808⟩,Z2649,Z3760⟩,⟨⟨(R u53 Z1043 53),Z6325,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2028,Z2805,Z4917⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5328,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1346,Z7072,Z1346,Z1346⟩,Z2310,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z628 78),Z5528,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 Z1633 96),Z7476,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R Z2449 u112 112),Z3577⟩,⟨⟨Z749,Z5775,Z749,Z749⟩,(R u53 Z1888 53),(R u124 (R u100 Z2709 100) 124),Z3803⟩,⟨⟨Z1098,Z6493,Z1098,Z1098⟩,(R u57 Z2099 57),(R u117 (R u87 Z2847 87) 117),Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5053,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1163 87),Z6622,(R u87 Z1163 87),(R u87 Z1163 87)⟩,Z2163,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z431 65),Z5389,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,Z7223,Z1472,Z1472⟩,(R u48 Z2359 48),Z3352⟩,⟨⟨(R u78 Z690 78),Z5565,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1718,Z7643,Z1718,Z1718⟩,(R u64 (R u48 Z2474 48) 64),Z3651⟩,⟨⟨Z873,Z5834,Z873,Z873⟩,Z1948,(R u117 Z2744 117),Z3876⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5114,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z6839,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2198,(R u57 Z3010 57)⟩,⟨⟨Z532,(R Z5430 u91 91),Z532,Z532⟩,⟨(R u96 Z1528 96),Z7302,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u48 Z2402 48),Z3422⟩,⟨⟨Z709,Z5671,Z709,Z709⟩,⟨(R Z1787 u36 36),Z7756,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2602,Z3718⟩,⟨⟨(R u4 Z973 4),Z6070,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1998,(R u53 Z2762 53),Z4511⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5182,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1307,Z6943,Z1307,Z1307⟩,(R Z2240 u123 123),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z599,(R Z5498 u91 91),Z599,Z599⟩,⟨Z1566,Z7413,Z1566,Z1566⟩,Z2420,Z3501⟩,⟨⟨Z733,Z5724,Z733,Z733⟩,(R u100 (R u68 Z1853 68) 100),(R Z2665 u123 123),Z3775⟩,⟨⟨(R u117 Z1059 117),Z6362,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2033,(R u53 Z2809 53),Z4944⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5336,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,Z7137,Z1358,Z1358⟩,Z2320,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u78 Z633 78),Z5536,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1643 96),Z7503,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2455 48),Z3589⟩,⟨⟨Z755,Z5782,Z755,Z755⟩,(R u117 Z1905 117),(R u53 Z2726 53),Z3823⟩,⟨⟨Z1108,Z6541,Z1108,Z1108⟩,(R u121 Z2115 121),Z2865,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5080,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1178 87),Z6666,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2173,(R u121 Z2940 121)⟩,⟨⟨Z456,Z5404,Z456,Z456⟩,⟨Z1490,Z7244,Z1490,Z1490⟩,Z2379,Z3372⟩,⟨⟨(R u78 Z694 78),Z5577,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1735 u36 36),Z7650,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 (R u53 Z2524 53) 57),Z3677⟩,⟨⟨Z897,Z5858,Z897,Z897⟩,Z1967,(R u117 Z2750 117),Z3880⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5147,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),Z6860,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2212,(R u57 Z3014 57)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z5462 u91 91),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u78 Z1532 78),Z7359,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u48 Z2406 48),Z3446⟩,⟨⟨Z713,Z5685,Z713,Z713⟩,⟨(R u100 Z1792 100),Z7783,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2611 u122 122),Z3724⟩,⟨⟨(R u4 Z986 4),Z6202,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2012,(R u117 Z2782 117),Z4587⟩⟩,⟨⟨⟨(R Z302 u23 23),Z5189,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1313,Z6998,Z1313,Z1313⟩,(R u48 Z2255 48),(R u64 Z3170 64)⟩,⟨⟨Z614,(R Z5504 u91 91),Z614,Z614⟩,⟨(R u96 (R u87 Z1581 87) 96),Z7447,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,Z2441,Z3534⟩,⟨⟨Z738,Z5746,Z738,Z738⟩,(R u100 (R u68 Z1860 68) 100),(R (R Z2690 u36 36) u60 60),Z3783⟩,⟨⟨(R u117 Z1067 117),Z6386,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2059,(R u117 Z2833 117),(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5354,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z7158,Z1367,Z1367⟩,Z2342,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z651,Z5543,Z651,Z651⟩,⟨(R (R u96 Z1654 96) u128 128),Z7525,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u64 (R u48 Z2460 48) 64),Z3595⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5792,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,(R u117 Z1913 117),(R u53 Z2731 53),Z3835⟩,⟨⟨Z1117,Z6550,Z1117,Z1117⟩,(R u121 Z2123 121),(R u64 Z2879 64),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5092 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,Z6745,Z1182,Z1182⟩,(R Z2185 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u78 Z473 78),Z5414,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1498,Z7257,Z1498,Z1498⟩,(R u78 Z2383 78),Z3380⟩,⟨⟨(R u78 Z699 78),Z5583,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1743,Z7694,Z1743,Z1743⟩,(R u121 (R u117 Z2550 117) 121),Z3684⟩,⟨⟨(R Z915 u66 66),Z5865,(R Z915 u66 66),(R Z915 u66 66)⟩,Z1973,(R u53 Z2754 53),Z3884⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5155,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),Z6902,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2217,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z5471 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z7392,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,(R u48 Z2410 48),Z3470⟩,⟨⟨Z719,Z5697,Z719,Z719⟩,⟨(R u100 Z1799 100),Z7820,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2622,Z3738⟩,⟨⟨Z1023,Z6298,Z1023,Z1023⟩,Z2024,(R u117 Z2786 117),Z4719⟩⟩,⟨⟨⟨(R u87 Z327 87),(R Z5319 u91 91),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1328,Z7050,Z1328,Z1328⟩,Z2295,Z3204⟩,⟨⟨(R Z620 u14 14),Z5523,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u96 Z1589 96),Z7456,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2445,Z3566⟩,⟨⟨Z743,Z5760,Z743,Z743⟩,Z1871,(R u124 Z2697 124),Z3791⟩,⟨⟨Z1087,Z6426,Z1087,Z1087⟩,(R u57 Z2086 57),(R u117 Z2843 117),Z4967⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5362,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z7189,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2347,Z3319⟩,⟨⟨(R u78 Z682 78),Z5550,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7535,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2465 48),Z3620⟩,⟨⟨(R u65 Z840 65),Z5812,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1929,(R u53 Z2736 53),Z3841⟩,⟨⟨Z1123,Z6561,Z1123,Z1123⟩,Z2131,Z2908,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z5049,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z6610,Z1128,Z1128⟩,Z2157,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z427 65),Z5378,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,Z7204,Z1469,Z1469⟩,Z2353,Z3337⟩,⟨⟨(R u78 Z687 78),Z5560,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z7554,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u64 (R u48 Z2471 48) 64),Z3642⟩,⟨⟨Z864,Z5828,Z864,Z864⟩,Z1942,(R u117 Z2741 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5103,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z6803,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,Z2190,(R u57 Z2954 57)⟩,⟨⟨Z514,(R Z5425 u91 91),Z514,Z514⟩,⟨Z1509,Z7287,Z1509,Z1509⟩,(R u78 Z2394 78),Z3413⟩,⟨⟨Z705,Z5664,Z705,Z705⟩,⟨(R Z1763 u66 66),Z7738,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2581,Z3712⟩,⟨⟨(R Z942 u23 23),Z5989,(R Z942 u23 23),(R Z942 u23 23)⟩,Z1982,(R u53 Z2759 53),Z4417⟩⟩,⟨⟨⟨(R Z250 u14 14),Z5171,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1301,Z6936,Z1301,Z1301⟩,(R Z2236 u123 123),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),(R Z5484 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1546 78),Z7406,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2416,Z3489⟩,⟨⟨Z728,Z5704,Z728,Z728⟩,⟨(R Z1817 u67 67),Z7843,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R Z2660 u123 123),Z3761⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),Z6326,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,Z2029,Z2806,Z4920⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5330,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1347,Z7092,Z1347,Z1347⟩,Z2316,Z3211⟩,⟨⟨(R u78 Z629 78),Z5530,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1634 96),Z7479,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2450 u112 112),Z3578⟩,⟨⟨Z751,Z5778,Z751,Z751⟩,(R u53 Z1891 53),(R u53 Z2722 53),Z3806⟩,⟨⟨Z1100,Z6533,Z1100,Z1100⟩,(R u57 Z2100 57),(R u117 (R u87 Z2848 87) 117),Z4975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5056,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u87 Z1164 87),Z6630,(R u87 Z1164 87),(R u87 Z1164 87)⟩,Z2166,(R u57 Z2928 57)⟩,⟨⟨Z436,Z5391,Z436,Z436⟩,⟨Z1473,Z7232,Z1473,Z1473⟩,(R u48 Z2360 48),Z3353⟩,⟨⟨(R u78 Z691 78),Z5572,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1720,Z7644,Z1720,Z1720⟩,(R u48 Z2476 48),Z3671⟩,⟨⟨Z879,Z5837,Z879,Z879⟩,Z1949,(R u117 Z2745 117),Z3877⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5130,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),Z6842,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2206,(R u57 Z3011 57)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z5450 u91 91),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z7310,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R u48 Z2403 48),Z3424⟩,⟨⟨Z710,Z5678,Z710,Z710⟩,⟨(R Z1788 u36 36),Z7757,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2607 u122 122),Z3719⟩,⟨⟨(R u4 Z976 4),Z6129,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2001,(R u53 Z2763 53),Z4549⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z5185,(R (R Z277 u66 66) u72 72),(R (R Z277 u66 66) u72 72)⟩,⟨Z1310,Z6949,Z1310,Z1310⟩,(R Z2241 u123 123),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z611,(R Z5499 u91 91),Z611,Z611⟩,⟨Z1569,Z7414,Z1569,Z1569⟩,Z2438,Z3527⟩,⟨⟨Z735,Z5728,Z735,Z735⟩,(R u100 (R u68 Z1854 68) 100),Z2666,Z3778⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),Z6370,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,(R u48 Z2038 48),(R u53 Z2817 53),Z4946⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5339,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1359,Z7141,Z1359,Z1359⟩,Z2321,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u78 Z634 78),Z5537,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1644 96),Z7509,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u64 (R u48 Z2457 48) 64),Z3591⟩,⟨⟨Z756,Z5784,Z756,Z756⟩,(R u117 Z1907 117),(R u53 Z2727 53),Z3829⟩,⟨⟨Z1110,Z6545,Z1110,Z1110⟩,(R u121 Z2117 121),Z2866,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5084,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1179 87),Z6674,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2175,(R u121 Z2941 121)⟩,⟨⟨(R Z461 u14 14),Z5407,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1495,Z7248,Z1495,Z1495⟩,Z2380,Z3373⟩,⟨⟨(R u78 Z696 78),Z5579,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1736 u36 36),Z7661,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u57 (R u53 Z2525 53) 57),Z3680⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5859,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,Z1969,(R u117 Z2751 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5148,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),Z6871,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2214,(R u57 Z3015 57)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z5463 u91 91),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u78 Z1534 78),Z7377,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u48 Z2407 48),Z3462⟩,⟨⟨Z714,Z5686,Z714,Z714⟩,⟨(R u100 Z1793 100),Z7784,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2618,Z3733⟩,⟨⟨(R u4 Z987 4),Z6221,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2018,(R u117 Z2783 117),Z4713⟩⟩,⟨⟨⟨Z303,Z5192,Z303,Z303⟩,⟨Z1316,Z7006,Z1316,Z1316⟩,(R u124 Z2271 124),(R u64 Z3171 64)⟩,⟨⟨Z615,(R Z5505 u91 91),Z615,Z615⟩,⟨(R u96 Z1582 96),Z7448,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2442,Z3546⟩,⟨⟨Z740,Z5748,Z740,Z740⟩,(R u100 (R u68 Z1862 68) 100),(R (R Z2691 u36 36) u60 60),Z3786⟩,⟨⟨(R u117 Z1069 117),Z6394,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u100 Z2068 100),(R u117 Z2834 117),(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5355,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z7160,Z1394,Z1394⟩,Z2344,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u78 Z679 78),Z5545,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7527,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u48 Z2461 48),Z3596⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5795,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,(R u117 Z1914 117),(R u53 Z2732 53),Z3837⟩,⟨⟨Z1119,Z6553,Z1119,Z1119⟩,(R u121 Z2125 121),Z2882,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5094 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6783,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,(R Z2186 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u78 Z485 78),Z5417,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1499,Z7261,Z1499,Z1499⟩,(R u78 Z2384 78),Z3384⟩,⟨⟨(R u78 Z700 78),Z5586,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1746,Z7701,Z1746,Z1746⟩,(R u121 (R u117 Z2551 117) 121),Z3686⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5868,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,Z1974,(R u53 Z2755 53),Z3885⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5156,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1282 u91 91),Z6907,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2219,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z5472 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1539 96),Z7400,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u48 Z2411 48),Z3472⟩,⟨⟨Z722,Z5698,Z722,Z722⟩,⟨Z1802,Z7833,Z1802,Z1802⟩,Z2623,Z3739⟩,⟨⟨(R u53 Z1030 53),Z6309,(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2025,(R u117 Z2787 117),Z4731⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u72 72),(R Z5321 u91 91),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R Z1337 u122 122),Z7058,(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2296,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z621 u14 14),Z5524,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u87 Z1593 87),Z7458,(R u87 Z1593 87),(R u87 Z1593 87)⟩,Z2446,Z3568⟩,⟨⟨Z744,Z5762,Z744,Z744⟩,(R u53 Z1874 53),(R u124 (R u100 Z2700 100) 124),Z3793⟩,⟨⟨Z1088,Z6453,Z1088,Z1088⟩,(R u57 Z2089 57),(R u117 Z2844 117),Z4969⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z7191,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,Z2348,Z3321⟩,⟨⟨(R u78 Z683 78),Z5551,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),Z7536,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 (R u48 Z2466 48) 64),Z3621⟩,⟨⟨(R u65 Z843 65),Z5813,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1931,(R u117 Z2737 117),Z3854⟩,⟨⟨Z1124,Z6562,Z1124,Z1124⟩,Z2136,(R Z2909 u128 128),Z5032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20478 ok20478)
