import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s30413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 8560226081394077073430) (lf 90117)) (node (lf 3288670245) (lf 1144037459110920199) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 123151745450042) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 107758783856696) (lf 15906676941) (lf 15906676941))) (node (node (lf 1646725) (lf 139646432804869) (lf 120952453529632) (lf 1646725)) (node (lf 65425170178103) (lf 963882476215304236) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008925627905540248) (lf 1080981565829988436) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 738667307118886924) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 118753161887792) (lf 14161240211)) (node (lf 1026932878649892996) (lf 9150548926545760272430) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800609) (lf 8855473108646722584676) (lf 53332555800609) (lf 53332555800609)) (node (lf 2040049) (lf 972855590743441422) (lf 2040049) (lf 2040049))) (node (node (lf 1812127759) (lf 1080976069815566412) (lf 1812127759) (lf 1812127759)) (node (lf 114912724033677) (lf 1117018059967332404) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755017) (lf 124804904779802) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227961) (lf 936830091722735636) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138823) (lf 3375481) (lf 8191093043734633545754) (lf 1138823)) (node (lf 95668988559498) (lf 1117019160485757030) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726248130400518164) (lf 1144034160575987770) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958063) (lf 124809468690494) (lf 1958063) (lf 1958063))) (node (node (lf 13624254603) (lf 1008901982968873006) (lf 990900775847247904) (lf 13624254603)) (node (lf 66524279136309) (lf 1144031961552699436) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1144039658134208596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130791) (lf 882782497342357516) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 1116992772072472630) (lf 990899676335603768) (lf 819738705199775878)) (node (lf 7047028807) (lf 100061195714612) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764496) (lf 1022425976460066828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195149) (lf 972855590743687182) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 125353386082388) (lf 2885984291) (lf 2885984291)) (node (lf 14027382927) (lf 1116992771199549494) (lf 14027382927) (lf 14027382927)) (node (lf 136904835915945) (lf 124805710135328) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 8117261029244364079126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3408255) (lf 7969885237237047148570) (lf 1155205)) (node (lf 130853629149350) (lf 1116988373152940076) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804250415303) (lf 963882476215369804) (lf 135804250415303) (lf 135804250415303)) (node (lf 974947) (lf 1022438075651555408) (lf 974947) (lf 974947))) (node (node (lf 9961448974183116652550) (lf 3892740101) (lf 972867685371543588) (lf 9961448974183116652550)) (node (lf 69823216705591) (lf 1117024657037197356) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 8486529212276024311894) (lf 15101305051) (lf 15101305051)) (node (lf 16712130793) (lf 8191327223218675843084) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893333) (lf 123154228576314) (lf 999913472794427454) (lf 10268893333)) (node (lf 15638143177) (lf 136347495383092) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 1044959917650018318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 6051207677487115059220) (lf 3211553) (lf 3211553))) (node (node (lf 55528894308389) (lf 1026938371845161046) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 8855401025763917086774) (lf 1712209) (lf 1712209)) (node (lf 909355) (lf 138003473989664) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 7674584207470803320854) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598023) (lf 112155286667271) (lf 999889283538255904) (lf 598023)) (node (lf 3959873587) (lf 981884780365135916) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 8855419052257054507084) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056403) (lf 639588117061419020) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 123151745187847) (lf 972868784883171366) (lf 14026940557)) (node (lf 1613893) (lf 963865983540740142) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 9371972930014716657754) (lf 15101321435) (lf 15101321435)) (node (lf 208914994790492) (lf 8117243010447808053262) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1810587) (lf 139647037456442) (lf 8117540284307098763344) (lf 1810587)) (node (lf 51132727140427) (lf 139646433132596) (lf 51132727140427) (lf 51132727140427)) (node (lf 108203214782563297027211302) (lf 124804636344342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 990873288056242196) (lf 3440941) (lf 3440941))) (node (node (lf 96218610196643) (lf 1117012563281772634) (lf 96218610196643) (lf 96218610196643)) (node (lf 16174948553) (lf 9371972910223507357750) (lf 16174948553) (lf 16174948553)) (node (lf 2056395) (lf 124805710282790) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 1044917583901818902) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 8191345243114743496726) (lf 548871)) (node (lf 7046832169) (lf 1080989263820882020) (lf 7046832169) (lf 7046832169)) (node (lf 48933972369477) (lf 136347495596090) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 138002668585016) (lf 7584210991) (lf 7584210991))) (node (node (lf 1384601) (lf 95666437521454) (lf 108856349278240) (lf 1384601)) (node (lf 93696104730989123407855654) (lf 1144026463994478636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454455960) (lf 1035947767908483156) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 76969974956044) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182836929063844724740) (lf 981884783251111990) (lf 1044943972181000240) (lf 10182836929063844724740)) (node (lf 98531217821732469624815622) (lf 9371927869829187059758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517664) (lf 9372063007504822370404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 738668408375377934) (lf 3162371) (lf 3162371))) (node (node (lf 6375563279) (lf 1144026464464650316) (lf 6375563279) (lf 6375563279)) (node (lf 121509793800333) (lf 1144040757645852724) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 124804904976410) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 1044916484390240276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3473785) (lf 936833390257504282) (lf 1204363)) (node (lf 11068532859376786292772) (lf 1144040758250029158) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106488855) (lf 1117015860944044090) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1022431477776384068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 1035923580867362862) (lf 990906273405468704) (lf 11476885643)) (node (lf 66524279119897) (lf 1117012562409111596) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1117024657037197396) (lf 1810525) (lf 1810525)) (node (lf 17114783959) (lf 936825693676224524) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 112159112134714) (lf 972891874627551288) (lf 963870385950048390)) (node (lf 5973352521) (lf 1026920777309929524) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 1022439170599796748) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 7305793436785970806798) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 131950455947348) (lf 11208532131) (lf 11208532131)) (node (lf 14966939847) (lf 8043699250522946633782) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052579048063176) (lf 15234220064) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 747680004065984534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3539327) (lf 8191291202118238208026) (lf 1105927)) (node (lf 1071952929991475342) (lf 112155286732844) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1035940071327039564) (lf 118211661586583) (lf 118211661586583)) (node (lf 811059) (lf 990910671921840216) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 112159112134708) (lf 999889283538468900) (lf 1187857)) (node (lf 4228309039) (lf 95663149187118) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 8855473100950141190230) (lf 1826911) (lf 1826911)) (node (lf 16712114393) (lf 666610812324053006) (lf 16712114393) (lf 16712114393))) (node (node (lf 1269787) (lf 126450682773509) (lf 1044953867785797694) (lf 1269787)) (node (lf 6107521091) (lf 981896874993221684) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229124) (lf 124804502257684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457315) (lf 7969669061156398088212) (lf 3457315) (lf 3457315))) (node (node (lf 88255274414891845003001860) (lf 1080981567373705302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418129) (lf 8412697182392592056374) (lf 62127843418129) (lf 62127843418129)) (node (lf 13355938164704931299370) (lf 138004279394336) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3424599) (lf 7969741119849947774998) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598033) (lf 123151745122309) (lf 999890383049900064) (lf 598033)) (node (lf 100067571941522) (lf 1116992771199516716) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 9150593979034708475980) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 126452763508788) (lf 990883183661137958) (lf 1812111379)) (node (lf 55530505183301) (lf 1035923578652409902) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612375) (lf 9150666044325327929434) (lf 140202699612375) (lf 140202699612375)) (node (lf 1720444884563509310) (lf 693632411162066958) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1810573) (lf 963882479369502796) (lf 8560280156475442823248) (lf 1810573)) (node (lf 51132727140365) (lf 1080981565829988404) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394278) (lf 1022424877619511318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))) (node (node (lf 127005875298467) (lf 1144034160575987719) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353741) (lf 9372062982216054931510) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 1022435873809694758) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 972859988790198294) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 84666556350490) (lf 286739)) (node (lf 15637749925) (lf 1117018059967332359) (lf 15637749925) (lf 15637749925)) (node (lf 51133264076821) (lf 1035945568885194810) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194343) (lf 127558583386168) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 95661404307463) (lf 122052099424288) (lf 1138699)) (node (lf 135801968320663) (lf 125351037141036) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955625001034) (lf 1026943867054456916) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8523800679) (lf 972854491231813644) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 1008906381149601846) (lf 990910671452045360) (lf 10268876947)) (node (lf 15503777987) (lf 9150593962542034059310) (lf 15503777987) (lf 15503777987)) (node (lf 15101321437) (lf 9372063014101892137072) (lf 15101321437) (lf 15101321437)) (node (lf 3383707) (lf 891790796242944014) (lf 3383707) (lf 3383707))) (node (node (lf 6375858199) (lf 117656804573268) (lf 6375858199) (lf 6375858199)) (node (lf 8707800064226900869260) (lf 918834384642457654) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642281) (lf 1022431474957811738) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522875) (lf 8191291198819703324692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3391869) (lf 972862187813404698) (lf 1597587)) (node (lf 26941189349415) (lf 1144046255808168048) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215052822) (lf 1117018059967332410) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192074449) (lf 1130525565414785092) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 1116988374025961518) (lf 999917870841004064) (lf 9887652990688889487364)) (node (lf 34638576115739) (lf 1080987063388209196) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398294605) (lf 8855419057754612645974) (lf 51133398294605) (lf 51133398294605)) (node (lf 16577650871) (lf 7674728317161321299980) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 9060384826) (lf 999920069864292408) (lf 3825410071)) (node (lf 14027399367) (lf 1144014369366392884) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 1022401787338113038) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 8560181040999756775438) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 139646903238740) (lf 12013854883) (lf 12013854883)) (node (lf 16040648847) (lf 981884780365381686) (lf 16040648847) (lf 16040648847)) (node (lf 9150666052579047833768) (lf 124807857881120) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490125) (lf 882787994900365334) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 95666437472300) (lf 8560262112390119358490) (lf 581639)) (node (lf 11215841098488869093392) (lf 126450682724396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 8043744298613848326220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007267) (lf 1044959922616074328) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 5637570567) (lf 7674737337554715590692) (lf 2214731789)) (node (lf 11732696719070832541742) (lf 819750793585803310) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701911) (lf 9372026971011221946454) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089211) (lf 6051207674188580175886) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707979) (lf 131950321729594) (lf 8191291225207982391364) (lf 50031738707979)) (node (lf 14698520779) (lf 1117004865827602484) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 1022431474555158548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260709) (lf 8191048004439824875540) (lf 3260709) (lf 3260709))) (node (node (lf 125355399856260) (lf 1144031961552699399) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632368042000) (lf 8412724203990356328502) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941707) (lf 124805576114212) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 82467533226006) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1106053) (lf 125353251864620) (lf 114354578391072) (lf 1106053)) (node (lf 11363716797751741530148) (lf 117653516009516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103972048106303450790821912) (lf 9371981929517390020684) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131109) (lf 675616914080448524) (lf 8121131109) (lf 8121131109))) (node (node (lf 10134659219) (lf 136348368306228) (lf 8560181054193896308774) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 918829987132964910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 9150612004428334268512) (lf 1843297) (lf 1843297)) (node (lf 17114718431) (lf 8191048001141289992206) (lf 17114718431) (lf 17114718431))) (node (node (lf 4228128795) (lf 1008918475643289676) (lf 8560289170271767347292) (lf 4228128795)) (node (lf 100344827939109294114947084) (lf 1080983764853276724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 972859989528608790) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 8191102047635353419796) (lf 3375413) (lf 3375413))) (node (node (lf 8486322021408760414342) (lf 1026943869403299936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1008918473160097850) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 15234220080) (lf 7584194605) (lf 7584194605)) (node (lf 3457381) (lf 7674728322658879438870) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 999883785980084250) (lf 1138821)) (node (lf 3959791659) (lf 1144039658738401380) (lf 3959791659) (lf 3959791659)) (node (lf 102762974726248130400632900) (lf 1008926169741606970) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958119) (lf 124809065988158) (lf 1958119) (lf 1958119))) (node (node (lf 5033271307) (lf 963865986695086126) (lf 990899676335603744) (lf 5033271307)) (node (lf 1107986125593821334) (lf 1008923970718318636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765570287405265141786) (lf 1144037459110920276) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7986798647) (lf 738667307924226060) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 1080963973643681797) (lf 120952453578808) (lf 84023517546404981246148614)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 124803965386764) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 891790796243009550) (lf 3260681) (lf 3260681))) (node (node (lf 6509830161) (lf 123154228576340) (lf 6509830161) (lf 6509830161)) (node (lf 14027415751) (lf 1008906378532044854) (lf 14027415751) (lf 14027415751)) (node (lf 132506789404901) (lf 1022439171539320858) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490115) (lf 693636809208578070) (lf 3490115) (lf 3490115)))) (node (node (node (lf 106501) (lf 3506557) (lf 990876586591371290) (lf 106501)) (node (lf 91277957943850287122169870) (lf 1144050653854679160) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 1144040757645852730) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 1022438074980466758) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 1144009971924451374) (lf 1044957166320730144) (lf 13758472331)) (node (lf 1414162721943142426) (lf 1080989262411497516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510321749) (lf 8486511197877514797142) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 8117459182130410602508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 119855693643834) (lf 972886377069330494) (lf 5972893717)) (node (lf 14564270277) (lf 119852807700532) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 1022425976594284558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 8560262105793049591822) (lf 3326229) (lf 3326229))) (node (node (lf 29140078338083) (lf 981902375571374166) (lf 29140078338083) (lf 29140078338083)) (node (lf 1071971074081079438) (lf 1144014369366638646) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893003) (lf 124809065988128) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 990874387567869974) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 100059182366727) (lf 90163174998048) (lf 1630343)) (node (lf 1466419) (lf 100059450884140) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 9371909871923351961676) (lf 1777753) (lf 1777753)) (node (lf 2023651) (lf 1044959923018727518) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 119855693643828) (lf 91263223595046) (lf 5436088337)) (node (lf 13356277955) (lf 9150404811357684154414) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 8855446081551400173658) (lf 6376087639) (lf 6376087639)) (node (lf 25502318700) (lf 7231799294908138962958) (lf 25502318700) (lf 25502318700))) (node (node (lf 1269909) (lf 136348502523962) (lf 7969930297422576746566) (lf 1269909)) (node (lf 1663115) (lf 123151745450036) (lf 1663115) (lf 1663115)) (node (lf 108203214782563847118798918) (lf 1022439171136667668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 81368021467156) (lf 3227943) (lf 3227943))) (node (node (lf 88858040197222780681601030) (lf 1035947769988956250) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206733) (lf 9371954895824997842998) (lf 15101206733) (lf 15101206733)) (node (lf 1958091) (lf 1022435873675477028) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 82467533291542) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646727) (lf 131950321729580) (lf 127550328537120) (lf 1646727)) (node (lf 31339772796967) (lf 126450682773548) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 981902372551442516) (lf 123709622509721) (lf 123709622509721)) (node (lf 958549) (lf 8191029985643268849676) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 100064484081718) (lf 118753161838640) (lf 10403111059)) (node (lf 918844288368394372) (lf 1008901980485746734) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018385) (lf 9371981940512506298464) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114734817) (lf 78069486583822) (lf 17114734817) (lf 17114734817))) (node (node (lf 6375612439) (lf 1035940073407561804) (lf 6375612439) (lf 6375612439)) (node (lf 121510062301387) (lf 1117015860944044084) (lf 121510062301387) (lf 121510062301387)) (node (lf 57731273498665) (lf 1022439171270885398) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 936830091722686484) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 1080987064797626464) (lf 2751782949) (lf 2751782949)) (node (lf 6107586579) (lf 1117004865827602490) (lf 6107586579) (lf 6107586579)) (node (lf 893005) (lf 124809334456368) (lf 893005) (lf 893005)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 8117540252421261557782) (lf 90119)) (node (lf 3825541157) (lf 1144037459715145824) (lf 3825541157) (lf 3825541157)) (node (lf 14698569923) (lf 125351037141050) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 124807723647032) (lf 1957999) (lf 1957999))) (node (node (lf 1253521) (lf 139646903238700) (lf 122052099375136) (lf 1253521)) (node (lf 31339772698647) (lf 1008918473160097836) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570648) (lf 1117010363385823316) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114405) (lf 747674506507845644) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 100064484294710) (lf 120952453578800) (lf 7748434236364146507923)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 9150621013826612281444) (lf 53332555735073) (lf 53332555735073)) (node (lf 2040033) (lf 990869989521358862) (lf 2040033) (lf 2040033))) (node (node (lf 4228079639) (lf 1117004866700378188) (lf 4228079639) (lf 4228079639)) (node (lf 130306960662733) (lf 1144039658134208564) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500754985) (lf 137999044313114) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 972858889278570516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204359) (lf 3408249) (lf 8191102050933888303130) (lf 1204359)) (node (lf 26941055131661) (lf 1144040757645852677) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 1026943867054456890) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 138003608223806) (lf 1974385) (lf 1974385))) (node (node (lf 10403045515) (lf 1008901980485435399) (lf 999907975236206624) (lf 10403045515)) (node (lf 66524279136297) (lf 1008926169741606956) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 1080990361923141716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130775) (lf 936825693676109836) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 1144014369366392837) (lf 936857579513495608) (lf 963853893275631750)) (node (lf 5436416069) (lf 963870381587218484) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 1022431474018287628) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 990869989521604622) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 126452763508820) (lf 2886000675) (lf 2886000675)) (node (lf 16040845521) (lf 1144014369366425654) (lf 16040845521) (lf 16040845521)) (node (lf 136905372803301) (lf 15234105376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 8191048005539336503318) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3441023) (lf 8191246166121964421146) (lf 1220741)) (node (lf 1071952929991475342) (lf 1144009971319816236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 981896874993287244) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 1130524466708447312) (lf 974931) (lf 974931))) (node (node (lf 11745239183) (lf 8925954100) (lf 1044925280483213348) (lf 11745239183)) (node (lf 4228341807) (lf 1144046255204073516) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 8855464093750886432854) (lf 14832853197) (lf 14832853197)) (node (lf 16712130777) (lf 8191345237617185357836) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563877015) (lf 123151745236999) (lf 1044949469739221054) (lf 14563877015)) (node (lf 8560262142083443769540) (lf 139646432919604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307766132901) (lf 1022401787740766228) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 675621311724306452) (lf 3244321) (lf 3244321))) (node (node (lf 55528894341157) (lf 1035945570965700694) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750395977) (lf 9150548930943806783542) (lf 53331750395977) (lf 53331750395977)) (node (lf 811083) (lf 124809468690464) (lf 811083) (lf 811083)) (node (lf 3490133) (lf 7969732112650693017622) (lf 3490133) (lf 3490133)))) (node (node (node (lf 598021) (lf 8926167084) (lf 91263223513120) (lf 598021)) (node (lf 3959840787) (lf 1008906378532012076) (lf 3959840787) (lf 3959840787)) (node (lf 53332287332425) (lf 9150566957436944203852) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056371) (lf 7305550241306580729868) (lf 2056371) (lf 2056371))) (node (node (lf 114358941237388) (lf 123154362794036) (lf 990883183661088806) (lf 114358941237388)) (node (lf 55530236715075) (lf 981880382318657582) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101321431) (lf 8855473103149164445786) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 8191029986742780477454) (lf 2089087) (lf 2089087))) (node (node (lf 1220749) (lf 112159112200268) (lf 8191327260602071187536) (lf 1220749)) (node (lf 44535388921869) (lf 981902372551442484) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 137998775877654) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 999880487445200916) (lf 3457325) (lf 3457325))) (node (node (lf 100617059377319) (lf 1117012563415990362) (lf 100617059377319) (lf 100617059377319)) (node (lf 16175079633) (lf 9371981917422762115126) (lf 16175079633) (lf 16175079633)) (node (lf 2056363) (lf 124805710331942) (lf 2056363) (lf 2056363)) (node (lf 3375457) (lf 882787994900611094) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 8560280124589605617686) (lf 155659)) (node (lf 7046897705) (lf 1080989262411497479) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369429) (lf 139646433132602) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 124809065988152) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646745) (lf 819750798618968110) (lf 114354578505760) (lf 1646745)) (node (lf 93696104730989123407855638) (lf 117653516222508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1080983764853276756) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 882782497342226444) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 981884783385329718) (lf 972891874627551280) (lf 10182981044251920580612)) (node (lf 12027736550504451858438) (lf 8412724199592309817390) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 12986944728738600452128) (lf 9150666050922397696102) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227907) (lf 7305649321597894688782) (lf 3227907) (lf 3227907))) (node (node (lf 6375858203) (lf 1144026463994478599) (lf 6375858203) (lf 6375858203)) (node (lf 130305886822541) (lf 1117024657037197364) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 124804905025562) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440955) (lf 7674737328758622568468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3187075) (lf 972862187813339162) (lf 1335435)) (node (lf 11068532859376786292748) (lf 1144046255204073477) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 1144037459110920250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 1022435875822960708) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624369291) (lf 1080959577006932014) (lf 999913472794427424) (lf 13624369291)) (node (lf 11511025036863824265240) (lf 1144034160575987756) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817045) (lf 1144046255204073556) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114783927) (lf 972854491232059404) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 112159246352442) (lf 999913472794427448) (lf 1253401)) (node (lf 7047094345) (lf 1035927976698888244) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 1130525561656688652) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 8191237152325639897102) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 136348368306260) (lf 11476967587) (lf 11476967587)) (node (lf 13624729743) (lf 8265060179407863906358) (lf 13624729743) (lf 13624729743)) (node (lf 9150666052579048063144) (lf 16844832800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 82466593570838) (lf 3293511) (lf 3293511)))) (node (node (node (lf 122887) (lf 100064484048903) (lf 8560226083593100328986) (lf 122887)) (node (lf 62125695688749) (lf 5637570604) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 1080976068271833164) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 1022438076188426328) (lf 679987) (lf 679987))) (node (node (lf 1140973581) (lf 112155286732807) (lf 1044925280483262500) (lf 1140973581)) (node (lf 69823216672815) (lf 1008901980485484590) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 9150621006130030886998) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905641238745) (lf 666610814337318926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107127827) (lf 126452763508794) (lf 999920069864292414) (lf 6107127827)) (node (lf 6107521035) (lf 1008918473160097844) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 124804502323220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 8191029990041315360788) (lf 3178789) (lf 3178789))) (node (node (lf 92370051022980) (lf 1117010364258517078) (lf 92370051022980) (lf 92370051022980)) (node (lf 62128917192777) (lf 8855419040162426601526) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 8117315072439892623382) (lf 3490135) (lf 3490135)))) (node (node (node (lf 598041) (lf 123154228576300) (lf 1044926379994693664) (lf 598041)) (node (lf 31339638579237) (lf 1144014369366392876) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426865689) (lf 9371954907919625748556) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 666609713886167052) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 126450682724359) (lf 999890383050096678) (lf 3422724115)) (node (lf 55531042054213) (lf 1080959575597203502) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587355) (lf 9372026973210245202010) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884026638398) (lf 693632412101591054) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120956615032972) (lf 963882479503720524) (lf 8191345279398627213400) (lf 120956615032972)) (node (lf 51132458639373) (lf 1117010363385823284) (lf 51132458639373) (lf 51132458639373)) (node (lf 8781695141208057757862) (lf 1022425977131155478) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244337) (lf 7969732111551181389844) (lf 3244337) (lf 3244337))) (node (node (lf 127005875364007) (lf 1144034161180262490) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085556881) (lf 112155823800378) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194661) (lf 1022438072832983078) (lf 7584194661) (lf 7584194661)) (node (lf 3375461) (lf 990874387568115734) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 936833390257373210) (lf 548883)) (node (lf 127554691580068) (lf 1144039658134208517) (lf 127554691580068) (lf 127554691580068)) (node (lf 48933972254741) (lf 1080981565829988410) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974511) (lf 124807723647038) (lf 1974511) (lf 1974511))) (node (node (lf 1006739467) (lf 918829990421299246) (lf 127550328651808) (lf 1006739467)) (node (lf 100617260679318) (lf 131948912214060) (lf 100617260679318) (lf 100617260679318)) (node (lf 12765570287955625000986) (lf 1035951066443415636) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 8523800663) (lf 990868890009731084) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572884127876) (lf 1026920779524898870) (lf 999917870841004080) (lf 83572884127876)) (node (lf 127008023044291) (lf 9371954891426951331886) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179345) (lf 1022398488668962828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178761) (lf 990869989521489934) (lf 3178761) (lf 3178761))) (node (node (lf 6375858191) (lf 119855693643860) (lf 6375858191) (lf 6375858191)) (node (lf 8707854109071898132620) (lf 100061195747382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807456308923179341512744) (lf 1130517866014703642) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277119) (lf 8191327227616722354196) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3416479) (lf 999883785980280858) (lf 1597603)) (node (lf 34637904994343) (lf 1144050653250650117) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038389123694614) (lf 1144039658134208570) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507057856721) (lf 1044959921273897028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797105876965343236) (lf 1116988374160179246) (lf 1044953867785797664) (lf 9887797105876965343236)) (node (lf 1414164371814629418) (lf 1117015860944044076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6241869909) (lf 9150566962934502342742) (lf 6241869909) (lf 6241869909)) (node (lf 2039929) (lf 8191237151226128269324) (lf 2039929) (lf 2039929))) (node (node (lf 5972893719) (lf 117656670355514) (lf 1044957166320730168) (lf 5972893719)) (node (lf 14564270279) (lf 112155286782004) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 124804099473422) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 8117504219226196017166) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 139646433132551) (lf 12013887651) (lf 12013887651)) (node (lf 16040845455) (lf 1008906378532257846) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052578913616040) (lf 138001997414432) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211601) (lf 891795194289324054) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 3490021381) (lf 8191345245313766752282) (lf 1171591)) (node (lf 91882494582086001678942224) (lf 131948911951916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007251) (lf 1022439175968505948) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 9060384820) (lf 8191246171619522560036) (lf 3288473613)) (node (lf 4765294659) (lf 8043600166933097791534) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 9372062999808240975958) (lf 6510338135) (lf 6510338135)) (node (lf 2056411) (lf 675618012652552206) (lf 2056411) (lf 2056411))) (node (node (lf 14698111123) (lf 131948912001031) (lf 8191327254005001420868) (lf 14698111123)) (node (lf 13758980235) (lf 1144026463994478644) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 1130517865612050452) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 738671705165398036) (lf 3309861) (lf 3309861))) (node (node (lf 125355601207428) (lf 1144031962157006934) (lf 125355601207428) (lf 125355601207428)) (node (lf 12396716465226405969936) (lf 8486511180285328752694) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941675) (lf 1022424878559035428) (lf 1941675) (lf 1941675)) (node (lf 3293529) (lf 936831191234248726) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1187975) (lf 125351036813319) (lf 118753161773088) (lf 1187975)) (node (lf 11363716797751741530132) (lf 119852807700524) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103972048137830297584074776) (lf 9150666036628746534988) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131093) (lf 7231799293808627335180) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 139646432870405) (lf 8191291208715307974694) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 8043699246124900122670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051161) (lf 9371972933313251541088) (lf 53332690051161) (lf 53332690051161)) (node (lf 1148555360443678942) (lf 738668406630514702) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375612443) (lf 1008918473160097799) (lf 6375612443) (lf 6375612443)) (node (lf 100344827939107644646129676) (lf 1117012562409111604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454243941) (lf 990874388038123542) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 81367618945044) (lf 3424565) (lf 3424565))) (node (node (lf 8486322024707362447494) (lf 1035951068523839584) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5839167571) (lf 1026932871938015290) (lf 5839167571) (lf 5839167571)) (node (lf 893029) (lf 124807723647024) (lf 893029) (lf 893029)) (node (lf 3506533) (lf 7969876227838769135638) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1044919782924877850) (lf 1204357)) (node (lf 3959808043) (lf 1080990363332509798) (lf 3959808043) (lf 3959808043)) (node (lf 102762089264516544363790356) (lf 1035947767908483130) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040911023) (lf 120952923586622) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 963865986829303854) (lf 999906875724562464) (lf 9597722763)) (node (lf 135252212498582) (lf 1026938369496236076) (lf 135252212498582) (lf 135252212498582)) (node (lf 122610379350171) (lf 1035953265466703956) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 8117315066942334484492) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 1080963975053443126) (lf 122052099424312) (lf 100615582834835)) (node (lf 4899528773) (lf 9372062977818008420398) (lf 4899528773) (lf 4899528773)) (node (lf 15101305049) (lf 124803965452300) (lf 15101305049) (lf 15101305049)) (node (lf 3293449) (lf 1044913185855307790) (lf 3293449) (lf 3293449))) (node (node (lf 1297089471455625232) (lf 123151745449991) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027415695) (lf 1026920777309962294) (lf 14027415695) (lf 14027415695)) (node (lf 136904835916005) (lf 1130525562596212762) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195205) (lf 693636810148102166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3539325) (lf 999883785980330010) (lf 172037)) (node (lf 96218744414351) (lf 819750793317302316) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881991) (lf 1117024657037197370) (lf 122610110881991) (lf 122610110881991)) (node (lf 958563) (lf 1044959921408114758) (lf 958563) (lf 958563))) (node (node (lf 13758505101) (lf 100059182432261) (lf 90163711967268) (lf 13758505101)) (node (lf 11584834533905444192282) (lf 1117018059967332396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321741) (lf 8855446079352376918102) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 7969930265536739541004) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 119852807700487) (lf 999907975236206654) (lf 3825475609)) (node (lf 15638012101) (lf 123151745237044) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 1022431474152505358) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 8191345238716696985614) (lf 3162391) (lf 3162391))) (node (node (lf 55528357404707) (lf 1008923973201428566) (lf 55528357404707) (lf 55528357404707)) (node (lf 1071978771065159822) (lf 8043744286519220420662) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 892971) (lf 138003205521440) (lf 892971) (lf 892971)) (node (lf 3277139) (lf 999881586956828694) (lf 3277139) (lf 3277139)))) (node (node (node (lf 139271) (lf 3892674565) (lf 90164114522144) (lf 139271)) (node (lf 3691421747) (lf 918834384642424876) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 8265123241897275113548) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023635) (lf 1130531064717836382) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 119852807651335) (lf 891803990382477350) (lf 5436219409)) (node (lf 13624713411) (lf 9371765740242601426990) (lf 13624713411) (lf 13624713411)) (node (lf 8523604059) (lf 9150593986731289870426) (lf 8523604059) (lf 8523604059)) (node (lf 25502318684) (lf 7305586271203111387150) (lf 25502318684) (lf 25502318684))) (node (node (lf 14832328853) (lf 139646432919557) (lf 8191291226307494019142) (lf 14832328853)) (node (lf 14698504387) (lf 126450682986548) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 1130525562193559572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 882786895388737556) (lf 3260711) (lf 3260711))) (node (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948557) (lf 8486529194683838267446) (lf 16174948557) (lf 16174948557)) (node (lf 1958059) (lf 1022438072698765348) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 936831191234314262) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187973) (lf 131948911886343) (lf 4161208352) (lf 1187973)) (node (lf 31339772796951) (lf 131948912001068) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043081) (lf 1008923970718318676) (lf 136903762043081) (lf 136903762043081)) (node (lf 958517) (lf 7674539165976971395084) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 100059450884103) (lf 122052099375152) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 1080959575597416494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018337) (lf 9150666047623862812768) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089201) (lf 882783596853854222) (lf 2089201) (lf 2089201))) (node (node (lf 4228128783) (lf 1035940073541779532) (lf 4228128783) (lf 4228128783)) (node (lf 114912724082829) (lf 1144037459110920244) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 1130525562327777302) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 972858889278521364) (lf 3424567) (lf 3424567))) (node (node (lf 3288670247) (lf 1080987064931844192) (lf 3288670247) (lf 3288670247)) (node (lf 102157552558725185994768402) (lf 1144026463994478650) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 892973) (lf 124809468690480) (lf 892973) (lf 892973)) (node (lf 3424615) (lf 8191246163922941165590) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155655) (lf 3391851) (lf 8191327228716233981974) (lf 155655)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 126450682986554) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 124807857881144) (lf 7584211047) (lf 7584211047))) (node (node (lf 1384593) (lf 139646432804871) (lf 127550328602656) (lf 1384593)) (node (lf 34638307581975) (lf 1026932871938015276) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 1144031961552699476) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16645005540) (lf 76969035431948) (lf 16645005540) (lf 16645005540))) (node (node (lf 46732801122323) (lf 100064618512438) (lf 122052099424304) (lf 46732801122323)) (node (lf 12027664485213765386246) (lf 8265123225404600696878) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332287299617) (lf 9371981942711529554020) (lf 53332287299617) (lf 53332287299617)) (node (lf 1974497) (lf 999877188910317582) (lf 1974497) (lf 1974497))) (node (node (lf 6375563287) (lf 1117004866834595916) (lf 6375563287) (lf 6375563287)) (node (lf 121510062301325) (lf 1080990361923141684) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642341) (lf 1022407285701640218) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 990873288056487956) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335431) (lf 3424633) (lf 84666153828378) (lf 1335431)) (node (lf 24741897609229) (lf 1144040758115811430) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 1035951066443415610) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913489) (lf 127558583386174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 1008901983103090734) (lf 1044943972181000224) (lf 11476787339)) (node (lf 66524279136281) (lf 1026940568519524396) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224362949183415074970) (lf 1117019159478976596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712130743) (lf 999876089398820876) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 1144014369836744758) (lf 999907975236206648) (lf 7896026202252887867526)) (node (lf 5973286981) (lf 981884780365135924) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 1022435872064864268) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 999877188910563342) (lf 3260685) (lf 3260685))) (node (node (lf 3422871587) (lf 126452897726548) (lf 3422871587) (lf 3422871587)) (node (lf 14966988943) (lf 918834385179476022) (lf 14966988943) (lf 14966988943)) (node (lf 132506789388457) (lf 16844718112) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 8559982887014198624278) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3473791) (lf 7969930273233320935450) (lf 1351813)) (node (lf 130853629149326) (lf 100059182432300) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804250415255) (lf 1008918473160163404) (lf 135804250415255) (lf 135804250415255)) (node (lf 974899) (lf 1130525566220091472) (lf 974899) (lf 974899))) (node (node (lf 11745222795) (lf 3892740103) (lf 972867685371592740) (lf 11745222795)) (node (lf 69823216705583) (lf 1144050653250650156) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 9150611998930776129622) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 8560280119092047478796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563877013) (lf 123154362794042) (lf 990910671452045374) (lf 14563877013)) (node (lf 1663051) (lf 112155823800372) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 124804502126612) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 675621312126959636) (lf 3277089) (lf 3277089))) (node (node (lf 88253503491431971867082756) (lf 1035945571099918422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843418185) (lf 9371909859828724056118) (lf 62127843418185) (lf 62127843418185)) (node (lf 811051) (lf 138003608223776) (lf 811051) (lf 811051)) (node (lf 3359063) (lf 8191093041535610290198) (lf 3359063) (lf 3359063)))) (node (node (node (lf 204817) (lf 9060384812) (lf 91263626166304) (lf 204817)) (node (lf 12282388643) (lf 1035927976698888236) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 9371927886321861476428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 8117206980551277395980) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 125353251864628) (lf 1044926379994841126) (lf 1204243)) (node (lf 55530505150531) (lf 1008901980485533742) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114603743) (lf 9150621008329054142554) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884563640414) (lf 8559964868217642598414) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14832279693) (lf 112155823800327) (lf 8560262142076933308496) (lf 14832279693)) (node (lf 51132727140421) (lf 1008923970718318644) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143297191) (lf 124804636475414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 1044916484389994516) (lf 3522861) (lf 3522861))) (node (node (lf 100617059360931) (lf 1144034160575987717) (lf 100617059360931) (lf 100617059360931)) (node (lf 15101206673) (lf 9150666024534118629430) (lf 15101206673) (lf 15101206673)) (node (lf 1663147) (lf 1022424878693253158) (lf 1663147) (lf 1663147)) (node (lf 3408225) (lf 891795194289569814) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 8560289131788860375062) (lf 286731)) (node (lf 11342766245) (lf 1080989263955099748) (lf 11342766245) (lf 11342766245)) (node (lf 46734814781461) (lf 981902372551442490) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 124809334456376) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646761) (lf 95661404307461) (lf 118753161887776) (lf 1646761)) (node (lf 93696104703966975552176150) (lf 119852807913516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909840411) (lf 1117012562409111636) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147479) (lf 891789696731185164) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980840614172431630340) (lf 1008906381015384118) (lf 990906273405468720) (lf 83418980840614172431630340)) (node (lf 12027736550504384708614) (lf 8486511175887282241582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944727638820388896) (lf 9372026979807314968678) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3416479) (lf 7305658328797149446158) (lf 3416479) (lf 3416479))) (node (node (lf 4228046863) (lf 1144026464598868044) (lf 4228046863) (lf 4228046863)) (node (lf 8707854109071898132676) (lf 1144046255204073524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738601) (lf 137999044558874) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473723) (lf 8191246162823429537812) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3219847) (lf 990876586591256602) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1144046255673950320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 1035953265466703930) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 1022438074846249028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7453250302387237781643) (lf 1080959575597105159) (lf 1044949469739221024) (lf 7453250302387237781643)) (node (lf 11511308765289750265880) (lf 1026943867054456876) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 1144050653250650196) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781975) (lf 990868890009976844) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 5637619717) (lf 990910671452045368) (lf 1677910037)) (node (lf 7047159881) (lf 1080963973643681844) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 1044959917515800588) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 8560172033800502018062) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 136348502523988) (lf 12013838499) (lf 12013838499)) (node (lf 14966939791) (lf 8412634131997808754742) (lf 14966939791) (lf 14966939791)) (node (lf 8855486620552901755048) (lf 124807723647008) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 82467130441750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 117656804573189) (lf 8117540254620284813338) (lf 188423)) (node (lf 62125695672361) (lf 123151745187884) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 1117004865827668044) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13651122103079349665842) (lf 1022439175700070488) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731791) (lf 112159246352436) (lf 7969876235535350530084) (lf 2214731791)) (node (lf 8523341879) (lf 1116988373152989230) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 9371981935014948159574) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712016089) (lf 5682272792713718054926) (lf 16712016089) (lf 16712016089))) (node (node (lf 6107389979) (lf 126450682773511) (lf 1044956066809086014) (lf 6107389979)) (node (lf 1679563) (lf 1035940071326974004) (lf 1679563) (lf 1679563)) (node (lf 8707908163813707907236) (lf 124804502372372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195173) (lf 7674539170375017906196) (lf 3195173) (lf 3195173))) (node (node (lf 1026913085091496068) (lf 1117010364392734806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192721) (lf 9150566945342316298294) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941731) (lf 124805575999524) (lf 1941731) (lf 1941731)) (node (lf 3178841) (lf 8191102048734865047574) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598057) (lf 123151745122311) (lf 3758489632) (lf 598057)) (node (lf 31339638579221) (lf 112155286781996) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 8855473095452583051340) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 7969660049559096819724) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 131950321729588) (lf 8191237165519779430438) (lf 5570207763)) (node (lf 55531042086981) (lf 1116988373153038382) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 9372063002007264231514) (lf 17114587351) (lf 17114587351)) (node (lf 14093884494345342271550) (lf 7674539167076483022862) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214813719) (lf 981896877879017548) (lf 8560280160873489334360) (lf 2214813719)) (node (lf 100344827939109294114947140) (lf 1144031961552699444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076843046387410583718) (lf 1022431474689376278) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260721) (lf 8117306064141126238228) (lf 3260721) (lf 3260721))) (node (node (lf 6715398561535624495238) (lf 1026943869269082208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 132505178579089) (lf 963882476215304250) (lf 132505178579089) (lf 132505178579089)) (node (lf 925805) (lf 1044959919260631078) (lf 925805) (lf 925805)) (node (lf 3391845) (lf 999881586957074454) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 972862187813208090) (lf 548899)) (node (lf 1400875) (lf 1144039658604183652) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 1117010363385823290) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194287) (lf 124808529051710) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 95666437783598) (lf 936856480001851424) (lf 1812045835)) (node (lf 135252212596902) (lf 139646433132588) (lf 135252212596902) (lf 135252212596902)) (node (lf 12765570287955624935450) (lf 1080987063388209236) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8523800631) (lf 999876089398689804) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1035927978779656246) (lf 999920069864292400) (lf 1237015)) (node (lf 15503909063) (lf 9371972905825460846638) (lf 15503909063) (lf 15503909063)) (node (lf 15101321433) (lf 124803965255692) (lf 15101321433) (lf 15101321433)) (node (lf 3211529) (lf 999877188910448654) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613844475918) (lf 119855827861588) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8707854107422429315212) (lf 963870381587251254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751456828358694338600) (lf 1022435873004388378) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 8560262109091584475156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 936833390257618970) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1144050653720461432) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110882003) (lf 1080990361923141690) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175145169) (lf 1022431477910601798) (lf 16175145169) (lf 16175145169))) (node (node (lf 81000834017446539126980612) (lf 1144009971790233646) (lf 999920069864292384) (lf 81000834017446539126980612)) (node (lf 1414164371814629402) (lf 1144037459110920236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6241869901) (lf 9371927891819419615318) (lf 6241869901) (lf 6241869901)) (node (lf 66528440295481) (lf 8560172032700990390284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214797333) (lf 117656804573242) (lf 891820483057057854) (lf 2214797333)) (node (lf 15638012103) (lf 5637619764) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 124804099604494) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 8117540248023215046670) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 139647037456468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1071978771065159878) (lf 1026920777310175286) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909421) (lf 124808529051680) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 936831191234117654) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 100059182366725) (lf 8560280126788628873242) (lf 1237127)) (node (lf 11216124826914795094032) (lf 136347495333932) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 8855401037858544992332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007219) (lf 1130525567025397852) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 117656670355508) (lf 8117540260117842952228) (lf 5435957261)) (node (lf 5570617411) (lf 8264961095818015064110) (lf 5570617411) (lf 5570617411)) (node (lf 8523620447) (lf 8412724223781565628506) (lf 8523620447) (lf 8523620447)) (node (lf 7852630109) (lf 675618013189423118) (lf 7852630109) (lf 7852630109))) (node (node (lf 14698111115) (lf 131950455947322) (lf 8560262135479863541828) (lf 14698111115)) (node (lf 1663171) (lf 117653516222516) (lf 1663171) (lf 1663171)) (node (lf 65427989127207) (lf 1022435872601735188) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162407) (lf 81367081943060) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 1008926172224684122) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078755344) (lf 8855446061760190873654) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1958115) (lf 1022425978070679588) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 990874387568001046) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 126452763508780) (lf 120952453464096) (lf 1253511)) (node (lf 11363716796102272647188) (lf 123151745237036) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103972048137830297449857048) (lf 9372026965513663807564) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131061) (lf 7674521151578461880332) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 139646903238708) (lf 8191327237512327004198) (lf 12013707411)) (node (lf 125907840311491) (lf 963865983540953134) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051153) (lf 8855473106447699329120) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114800369) (lf 78068547059726) (lf 17114800369) (lf 17114800369))) (node (node (lf 2214780943) (lf 1008918475777507404) (lf 2214780943) (lf 2214780943)) (node (lf 100344827939109294114897932) (lf 1144034160575987764) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755045) (lf 1022438071759241238) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 972858889278455828) (lf 3473717) (lf 3473717))) (node (node (lf 8486322024707295297670) (lf 1035951066443415559) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 1035940071326974010) (lf 6107603027) (lf 6107603027)) (node (lf 7315693645) (lf 124808529051696) (lf 7315693645) (lf 7315693645)) (node (lf 3539301) (lf 8117450180428713984022) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7674584209669826576410) (lf 1335429)) (node (lf 11745452195) (lf 1080990363466727526) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726248130400632852) (lf 1080983764853276730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089199) (lf 124809334456382) (lf 2089199) (lf 2089199))) (node (node (lf 10403029131) (lf 981880385204600878) (lf 936857579513495584) (lf 10403029131)) (node (lf 1107986125593821334) (lf 1080981565829988396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 1080989262411497556) (lf 122610245066907) (lf 122610245066907)) (node (lf 113039213253971785714155574) (lf 8191102043237306908684) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 118209782161559) (lf 1080963973643681799) (lf 127550328651832) (lf 118209782161559)) (node (lf 5436416071) (lf 100059450884148) (lf 5436416071) (lf 5436416071)) (node (lf 15101305041) (lf 124803965501452) (lf 15101305041) (lf 15101305041)) (node (lf 3326217) (lf 891790796243058702) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 123154362794068) (lf 1335331) (lf 1335331)) (node (lf 14966988999) (lf 1035927976698921014) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803303) (lf 1044959918455324698) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 7674539171474529533974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 3359103) (lf 1044919782925123610) (lf 303109)) (node (lf 131403384938639) (lf 1008901980485435436) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804653084887) (lf 1144046255204073530) (lf 135804653084887) (lf 135804653084887)) (node (lf 958547) (lf 1022435876628267088) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 100064484048948) (lf 1044925280483147812) (lf 918813498284261508)) (node (lf 34638576148527) (lf 1144039658134208556) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 9150593984532266614870) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 8191291194421656813580) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 119855827861562) (lf 972891874627551294) (lf 5972959257)) (node (lf 14564335817) (lf 126450682773556) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 1022435872199081998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 8560280120191559106574) (lf 3227927) (lf 3227927))) (node (node (lf 29140078370853) (lf 1008923973335646294) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978771065127054) (lf 8265105215404137693238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909411) (lf 120952923586592) (lf 909411) (lf 909411)) (node (lf 3375445) (lf 1044917583901622294) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204807) (lf 8925954092) (lf 972867685371379744) (lf 204807)) (node (lf 3959857203) (lf 100061195714604) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 8412697194487219961932) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 639588115048153100) (lf 2023603) (lf 2023603))) (node (node (lf 9731956877) (lf 119855827861556) (lf 1044926379994775590) (lf 9731956877)) (node (lf 14161584323) (lf 918829986595946542) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 9371954915616207143002) (lf 8523604055) (lf 8523604055)) (node (lf 25502253148) (lf 7674521152677973508110) (lf 25502253148) (lf 25502253148))) (node (node (lf 1269901) (lf 139646903238714) (lf 8560226107782356140102) (lf 1269901)) (node (lf 14698504331) (lf 131948912214068) (lf 14698504331) (lf 14698504331)) (node (lf 108202919607636519910162470) (lf 1044959918052671508) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3309863) (lf 936830091722489876) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 1080983766262743130) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027432081) (lf 8855464076158700388406) (lf 14027432081) (lf 14027432081)) (node (lf 1859787) (lf 1044959919126413348) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 990874387568066582) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253509) (lf 131950455947308) (lf 114354578456608) (lf 1253509)) (node (lf 34638441930791) (lf 136347495383084) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043033) (lf 1026938369496236116) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564565) (lf 7969687071156861091852) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 100064618299446) (lf 127550328602672) (lf 14161207443)) (node (lf 1026930679425286276) (lf 1116988373153251374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332689952801) (lf 9372026976508780085344) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089185) (lf 891790796242812942) (lf 2089185) (lf 2089185))) (node (node (lf 6375612431) (lf 1080976069681348684) (lf 6375612431) (lf 6375612431)) (node (lf 121510062301381) (lf 1035953265466703924) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243913) (lf 1044959918186889238) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 990873288056438804) (lf 3178809) (lf 3178809))) (node (node (lf 3825541159) (lf 1117015861816655968) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 117653516222522) (lf 14698602707) (lf 14698602707)) (node (lf 16175177957) (lf 127558583386160) (lf 16175177957) (lf 16175177957)) (node (lf 3457383) (lf 8117504223624242528278) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286727) (lf 3457387) (lf 8560262110191096102934) (lf 286727)) (node (lf 3825606697) (lf 1035953267681312868) (lf 3825606697) (lf 3825606697)) (node (lf 981902380672499858) (lf 131948912214074) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523751535) (lf 124808529051704) (lf 8523751535) (lf 8523751535))) (node (node (lf 1646737) (lf 139647037456428) (lf 107756703432736) (lf 1646737)) (node (lf 65425170161703) (lf 1080976068271767596) (lf 65425170161703) (lf 65425170161703)) (node (lf 9150593986187843141784) (lf 1008926169741606996) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 76969572302860) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 963870384741597238) (lf 990900775847247920) (lf 46732801155093)) (node (lf 12027736542807803314182) (lf 9150566940944269787182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 9372026978707803340900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139654621692128) (lf 1044913185855111182) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 4228079631) (lf 1144026463994478597) (lf 4228079631) (lf 4228079631)) (node (lf 130306155323533) (lf 1117019159478976564) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454227529) (lf 124804904910874) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 999880487445446676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3449251) (lf 84666556481562) (lf 1597575)) (node (lf 26941055082509) (lf 1144040757645852679) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1080987063388209210) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 1022425980218163268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 1035923580733145134) (lf 972891874627551264) (lf 13624270987)) (node (lf 66524279119913) (lf 1080983764853276716) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 1144040757645852756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783975) (lf 891789696731381772) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 1144014369366392839) (lf 1044943972181000248) (lf 963870386017198214)) (node (lf 7047028805) (lf 1008906378532012084) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 1022438071088152588) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 1044913185855356942) (lf 3293453) (lf 3293453))) (node (node (lf 87650737709102135901454371) (lf 131950321729620) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 16040730767) (lf 7896125297933001785398) (lf 16040730767) (lf 16040730767)) (node (lf 136904835899561) (lf 15234170912) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 738672804677025814) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3506559) (lf 8117504225823265783834) (lf 1613957)) (node (lf 130853629116558) (lf 3892740140) (lf 130853629116558) (lf 130853629116558)) (node (lf 122609976631447) (lf 1026932871938080844) (lf 122609976631447) (lf 122609976631447)) (node (lf 811091) (lf 1044959922079203408) (lf 811091) (lf 811091))) (node (node (lf 783705509597364358) (lf 112155286732805) (lf 990882084149510180) (lf 783705509597364358)) (node (lf 8523341883) (lf 95661404356654) (lf 8523341883) (lf 8523341883)) (node (lf 123160135155916) (lf 9371972927815693402198) (lf 123160135155916) (lf 123160135155916)) (node (lf 16712114409) (lf 5534689832924518449166) (lf 16712114409) (lf 16712114409))) (node (node (lf 118757524684948) (lf 125353251864634) (lf 999917870841004094) (lf 118757524684948)) (node (lf 6107537483) (lf 963882476215304244) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 137998641659924) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359011) (lf 7674521155976508391444) (lf 3359011) (lf 3359011))) (node (node (lf 88255274378863047984037892) (lf 1080981567239487574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192781) (lf 8265123229802647207990) (lf 62128917192781) (lf 62128917192781)) (node (lf 614443) (lf 127558583386144) (lf 614443) (lf 614443)) (node (lf 3408215) (lf 7674593214670058078230) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335889) (lf 119855693643820) (lf 891803990382395424) (lf 335889)) (node (lf 12282388627) (lf 1080963973643681836) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 8486511192379956658252) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859763) (lf 666609712812425228) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 125351036878855) (lf 936839987327385638) (lf 1543675923)) (node (lf 55531042021443) (lf 1026916379263451182) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070935) (lf 9371981937213971415130) (lf 14967070935) (lf 14967070935)) (node (lf 1720444884563640382) (lf 693632410088325134) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1810581) (lf 112159246417996) (lf 8191345275000580702288) (lf 1810581)) (node (lf 44535388872717) (lf 1035945568885194804) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 137998776008726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457327) (lf 7231862348601457147924) (lf 3457327) (lf 3457327))) (node (node (lf 127005338427555) (lf 1144034161046044762) (lf 127005338427555) (lf 127005338427555)) (node (lf 16174948497) (lf 9372026953419035902006) (lf 16174948497) (lf 16174948497)) (node (lf 9224444023323630321834) (lf 1022431475763118118) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490145) (lf 936831191234363414) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3457393) (lf 84665616826394) (lf 548875)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 51133264076869) (lf 1008923970718318650) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523735087) (lf 138003608223800) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767374980) (lf 95666437570606) (lf 120952453578784) (lf 7379454317793767374980)) (node (lf 100617327796375) (lf 123151745450028) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1144034160575987796) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147447) (lf 936825693675978764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645284720644) (lf 1008906378532012039) (lf 999913472794427440) (lf 10182981059645284720644)) (node (lf 14430036163) (lf 8855446057362144362542) (lf 14430036163) (lf 14430036163)) (node (lf 123710025212121) (lf 9372063008604333998182) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 78069486714894) (lf 3514795) (lf 3514795))) (node (node (lf 6375530511) (lf 117656670355540) (lf 6375530511) (lf 6375530511)) (node (lf 8117504253868195217548) (lf 1144050653250650164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 1022424877887946778) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506491) (lf 7969930269934786052116) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3375485) (lf 999883785980215322) (lf 1335443)) (node (lf 1433647) (lf 1144046255204073479) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 1080989262411497530) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312604388730732592) (lf 1022439174357893188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1155085) (lf 1080959577141149742) (lf 990910671452045344) (lf 1155085)) (node (lf 11511308765289616048152) (lf 1035951066443415596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321755) (lf 8265123247394833252438) (lf 6510321755) (lf 6510321755)) (node (lf 16577781943) (lf 999876089398935564) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 8926167098) (lf 999917870841004088) (lf 2214797335)) (node (lf 13490512069) (lf 1116992771199516724) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 1022399588314824718) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 7969885230639977381902) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 139646433132549) (lf 11476983971) (lf 11476983971)) (node (lf 14966907023) (lf 8855355989767643299894) (lf 14966907023) (lf 14966907023)) (node (lf 9150634525732254580904) (lf 138001863180320) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 82467533094934) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 139647037456389) (lf 8191327230915257237530) (lf 319495)) (node (lf 62125695672337) (lf 125351036878892) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 1144026463994544204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 1130525566756962392) (lf 2023669) (lf 2023669))) (node (node (lf 3288473615) (lf 8926167092) (lf 8117450188125295378468) (lf 3288473615)) (node (lf 8523341871) (lf 1144009971319865390) (lf 8523341871) (lf 8523341871)) (node (lf 6510338139) (lf 9150666042126304673878) (lf 6510338139) (lf 6510338139)) (node (lf 1121531563521933528) (lf 675618011578810382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738707987) (lf 126452897726522) (lf 1044957166320730174) (lf 50031738707987)) (node (lf 13758980291) (lf 1080976068271767604) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 1022424877485293588) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227941) (lf 7969687075554907602964) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 1144031962022789206) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396716473473078755400) (lf 9371927874227233570870) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2056429) (lf 124805576065060) (lf 2056429) (lf 2056429)) (node (lf 3211609) (lf 82467130572822) (lf 3211609) (lf 3211609)))) (node (node (node (lf 79791760605869320014184452) (lf 123154362794028) (lf 4161142816) (lf 79791760605869320014184452)) (node (lf 31339638464533) (lf 5637619756) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 9150621000632472748108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 991349) (lf 675616912067182604) (lf 991349) (lf 991349))) (node (node (lf 5570256915) (lf 131950455947316) (lf 8191246172719034187814) (lf 5570256915)) (node (lf 97926090784102505085681668) (lf 1144009971319914542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621479638) (lf 8486529217773582450784) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114783967) (lf 7969687072256372719630) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214813711) (lf 981896878013235276) (lf 8560289168072744091736) (lf 2214813711)) (node (lf 100344237589254090412032012) (lf 1008926169741606964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870067985174806694) (lf 1130517865746268182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 8191093040436098662420) (lf 3309873) (lf 3309873))) (node (node (lf 8486285992611741450374) (lf 1026943867054456839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8855446076609772716176) (lf 981896874993221690) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194637) (lf 15234170928) (lf 7584194637) (lf 7584194637)) (node (lf 3424613) (lf 1044917583901868054) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 990876586591125530) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1144039658134208519) (lf 3154485291) (lf 3154485291)) (node (lf 64327135043605) (lf 1144031961552699450) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718439) (lf 118753900298302) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885787659) (lf 95666572001326) (lf 972885277557686304) (lf 2885787659)) (node (lf 135252212596886) (lf 981902372551442476) (lf 135252212596886) (lf 135252212596886)) (node (lf 12765561280206010400794) (lf 1117015860944044116) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7986798679) (lf 1044912086343483404) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 1035927976698888199) (lf 114354578505784) (lf 5838921751)) (node (lf 8486466154191170060422) (lf 9150666020136072118318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101321425) (lf 1022407284762116108) (lf 15101321425) (lf 15101321425)) (node (lf 3227913) (lf 78069486780430) (lf 3227913) (lf 3227913))) (node (node (lf 6509830169) (lf 123151745449989) (lf 6509830169) (lf 6509830169)) (node (lf 8707854109071898083468) (lf 981884780365168694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751488355205353373736) (lf 1022438072027676698) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 693636808134836246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473789) (lf 972862187813453850) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 1144050653250650119) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748167) (lf 1117019159478976570) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 1022435875957178438) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887797121270329483268) (lf 1144009971319816199) (lf 1044956066809085984) (lf 9887797121270329483268)) (node (lf 1414164371814563866) (lf 1035953265466703916) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332555767885) (lf 8412724221582542372950) (lf 53332555767885) (lf 53332555767885)) (node (lf 66527500640313) (lf 7674737324360576057356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 119852807700485) (lf 936857579513495614) (lf 3825410069)) (node (lf 14027399365) (lf 117653516009524) (lf 14027399365) (lf 14027399365)) (node (lf 64328477483077) (lf 1022424877082640398) (lf 64328477483077) (lf 64328477483077)) (node (lf 3293461) (lf 8191327224318187470862) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 981902375437156438) (lf 1351717) (lf 1351717)) (node (lf 999913480043151502) (lf 1080963973643927606) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893027) (lf 138002668584992) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 972859988789952534) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 100064484048940) (lf 8560289133987883630618) (lf 1368199)) (node (lf 11216124826914660876304) (lf 139646432870444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 9150548943038434689100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 1044959922884509788) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 117656804573236) (lf 8191327236412815376420) (lf 3288604689)) (node (lf 97322144410151951708749891) (lf 8412535048407959912494) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451415) (lf 8486511200076538052698) (lf 69825364451415) (lf 69825364451415)) (node (lf 208914994790492) (lf 675618013592076302) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119857170497674) (lf 136348368306234) (lf 8191345268403510935620) (lf 119857170497674)) (node (lf 1794251) (lf 119852807913524) (lf 1794251) (lf 1794251)) (node (lf 57731273252903) (lf 1022438071625023508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 81367618813972) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 1008926172358901850) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716473473078722576) (lf 9150593966940080570422) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056431) (lf 1022431475628900388) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 999881586956959766) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384583) (lf 131948911886341) (lf 122052099309600) (lf 1384583)) (node (lf 1499191) (lf 125351036928044) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 9372062994310682837068) (lf 136904298930391) (lf 136904298930391)) (node (lf 958565) (lf 8117243009348296425484) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 139646432870407) (lf 4161208368) (lf 14161191059)) (node (lf 125907840344261) (lf 981880382318870574) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051105) (lf 9150621011627589025888) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089209) (lf 78069083930638) (lf 2089209) (lf 2089209))) (node (node (lf 4228128791) (lf 1026932871938015239) (lf 4228128791) (lf 4228128791)) (node (lf 114912724082885) (lf 1080987063388209204) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273498697) (lf 1130524462816133142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 882786895388934164) (lf 3522869) (lf 3522869))) (node (node (lf 1384489) (lf 1035951068658057312) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1080976068271767610) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 124809065988144) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 8191237156723686408214) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3309943) (lf 7969732114849716273178) (lf 1597573)) (node (lf 11745452171) (lf 1117019160351539302) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726246480931749908) (lf 1117012562409111610) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 138003473989694) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 981880385338818606) (lf 972886377069330464) (lf 11476770955)) (node (lf 31339772813353) (lf 1117010363385823276) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 1117018059967332436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114800375) (lf 76969572433932) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 1080963975187660854) (lf 972885277557686328) (lf 118209782145171)) (node (lf 5973286983) (lf 918834384642424884) (lf 5973286983) (lf 5973286983)) (node (lf 15101272273) (lf 1022424876948422668) (lf 15101272273) (lf 15101272273)) (node (lf 3178765) (lf 936826793187852302) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 125353251864660) (lf 2617548835) (lf 2617548835)) (node (lf 16040730823) (lf 1080963973643714614) (lf 16040730823) (lf 16040730823)) (node (lf 136904835915977) (lf 124805575901216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 7969687076654419230742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3383707) (lf 7674737332057157451802) (lf 565253)) (node (lf 96218677297294) (lf 1035923578652311596) (lf 96218677297294) (lf 96218677297294)) (node (lf 122610110881943) (lf 1144050653250650170) (lf 122610110881943) (lf 122610110881943)) (node (lf 958515) (lf 1130522267685158992) (lf 958515) (lf 958515))) (node (node (lf 1171471) (lf 100059182432263) (lf 90164114685988) (lf 1171471)) (node (lf 4228341815) (lf 1144040757645852716) (lf 4228341815) (lf 4228341815)) (node (lf 123709890977997) (lf 9371954913417183887446) (lf 123709890977997) (lf 123709890977997)) (node (lf 13872496542763149099064) (lf 8117540246923703418892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5973155865) (lf 123151745236997) (lf 990906273405468734) (lf 5973155865)) (node (lf 15638077641) (lf 131948912001076) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 1022438071222370318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 675621310113693716) (lf 3490079) (lf 3490079))) (node (node (lf 55528357437477) (lf 1026938371710943318) (lf 55528357437477) (lf 55528357437477)) (node (lf 1071978770662473870) (lf 8412679167994082541622) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909387) (lf 124809334456352) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 738672806421889046) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335879) (lf 112159112134700) (lf 990882084149297184) (lf 335879)) (node (lf 3557187619) (lf 963870381587218476) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769431) (lf 8486484170782192386124) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 639588116121894924) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 123154228576308) (lf 936839987327336486) (lf 14026940559)) (node (lf 8338874188302428700867) (lf 95663149236270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195735) (lf 9150612001129799385178) (lf 123710025195735) (lf 123710025195735)) (node (lf 208914994790492) (lf 7969669057857863204878) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 14832328845) (lf 139646432919559) (lf 8560262136579375169606) (lf 14832328845)) (node (lf 1679437) (lf 136347495596084) (lf 1679437) (lf 1679437)) (node (lf 108203214755541699262988326) (lf 1022401787874983958) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375405) (lf 972858889278324756) (lf 3375405) (lf 3375405))) (node (node (lf 88859811120685952419553286) (lf 1080983766396960858) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206729) (lf 9150611981338590085174) (lf 15101206729) (lf 15101206729)) (node (lf 1859755) (lf 124805710217254) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 999881586957025302) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384581) (lf 136348368306220) (lf 118753161838624) (lf 1384581)) (node (lf 34638441930775) (lf 139646432919596) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117015867454570696) (lf 1035945568885194836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 8191048000041778364428) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 918834388467810358) (lf 114354578505776) (lf 12013756563)) (node (lf 1026932878448541828) (lf 1144009971320127534) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555800657) (lf 9372063005305799114848) (lf 53332555800657) (lf 53332555800657)) (node (lf 16712081633) (lf 936826793187606542) (lf 16712081633) (lf 16712081633))) (node (node (lf 6375858209) (lf 1080976068271767559) (lf 6375858209) (lf 6375858209)) (node (lf 130306155323589) (lf 1080989262411497524) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454243881) (lf 1130531059885998102) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 1044916484390191124) (lf 3211577) (lf 3211577))) (node (node (lf 7046766631) (lf 1144037459580928096) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 119852807913530) (lf 14430134467) (lf 14430134467)) (node (lf 16175177933) (lf 15234220088) (lf 16175177933) (lf 16175177933)) (node (lf 3211625) (lf 8191291199919214952470) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p30413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b4e029805704854b462fb81c3045149ae35186130a5e167493552cf80b2113a966c60d0d221bb2965c11d25894b2684c853920bd4b1e309834d07754b1623e844ea58741847b1826f21054b0680b8fb903023c0a95fc85710a20af442e52bb8a4e183434c92baa57b19dc95cc21b24af0b1495c4831a4ae20c295dc1d70ab54ae6307883ca56f04dc8fb52b5925212f449752b38cee17cc29287eb0ee220bc29f8275082a1b7a958c6770be61b623bdc117104e1dec14552af8eea1d8e4088762a31f086c8c751fd87ee135c249483d8db247f441e478789ae1b92388c7110f0d4a6e209929aa55b09a433552ab84360af415947f184e21fc44088774a5533bdc1378ec8a38f471c326529580de4a5405b45a3907e1e1c15945498a5a1a0c2d18548a54f20443f852a58cee17cc29282ed097a14ec3f78827254720d436f52a18c16156238bc81d0e2e01ba94fc3d70f6b1ed4037529d8fde209c41a473b90561cea40ac833102a193238cc71900dd4a6e23a810b0f9e1cc64168730a53312d46354475864a11d294bc06f01624a569418714a5271d0c0cd528d895e4a32948c4b5095e25d2947cc87097a316a946c4b509663112945c14302411c863c0876a81ef03dc3905289863647da943c8270ef54a1633f8817904e205c326472b90561caa941c82d0e414a06029805907711c6638c810b10121cd28fac06f23ea1f423dac717103a1ed23a7c81d0e9d49fe50a8a19011d49f606f808ea4f7086415b5279a2fa19e48e65277856e1e4424c520386ae480a93ac6d30c3a0d5c379865b093d1e463c887970fbd49ce16091ce8f93209c3e452718f2e1e423fec8110ff949be1609208a4db098415f82b2a4d70c542b3483d907a1e1c3738645056549a634984dd0dc9499e3118706a4cb05ec89f52638fca1422930c2b524bf46f4417525d87ee124a92dc3f70996124292cc14d099e125292bc8330fc94956348860b0dc9494e2ee8665094949461ab85e6a4371f9c90d524f87b60ee2926c34d0719492e19d808ea49347d403752478e861e0640e87808f0b1f843c2524587ee10b2921c5630b5d1f5630387d4900f181c37245c9900e1722920c61504811c363868830a4230d1c2fc92108e231c4441786d8a47f487c2f3523d8dfa2e3a3eac7e70faa486a917c3d90a41474e91787c88fab1f5437287110c72474a91dc83f0fa9486e24a84930b7e486a91cc31522e548de33c8b5ea39f1a5437447e7907a2104388870d105e1f5c8e7470f8e1e1f9a91ac0f9025148ce30391caa44f116c21644838bf6489c372447f88fe022c24144558bf21b5a227c4550cb6113a918c60f0d2a0b2c373522f904e210a916c35906aa00d236bc6d7241a48ae348860b0dcd15862938560a45314bc30c83150d5a15ba370c6790dc1489e90686dca44b083c106854aa44714bc29981ee900b201437248038e22200c2e447dd8e1e1f72910c8330fad487e1a9834f0069487637291b5a36a1f5a3fdc7fb1085486e32186e4a43314c429980348f5f20443d752178c5648564188833101942fe1058205217d484e1fa84b109214846420870d0fae20f4388882f096a1b5c31e8490a41f18042f3520da3fa20f23fdc8270ff5482e10b824b046d482613082b2a40f086c13082baa40b0fcc215520387fa127a900c3c10c5147fe3ea91fd907e20ba3b3c8110ecd47ee0788112a3f31a9436751f7855a01bc3c191f590121c628f9c2670cd603f414b41cd808a08340e640f7905a1d0207ac0f701ea19aa8f8c1210d62048a8b9c6af22e547be21a843d0cd541e68f7906d041641e28f7c207041242120e6c1a9039947b68448321212547ae30085ff0b5947a60d78220a3cf0ea48f38317073a0b641c651e7865e0cc41c651e58c320d342f351df80ae477a8f1c207055547861a885e6a3bf07c40198316a3bb14548edc63507dd476602c8335011d1d36416874ca3ab015c8ea51d7841a015c0d481f0a3ab07c400e808e8003003c001800100de0c1438987a590561e928e9c82f0dbd47463c3878f0e221c3c41787dd239f124c24a863d239b16e436f51cb8d2a0b3437651c9a3921b7c41787110f0e204c15985c50c9947262db85bb0c9a0acc8e3c817104e1e2a8d2c6d309c246928e2c0830901470e18191c187e6116c21551bf8c420efa8dec83f0f0d46ee1308695057646e68cb86e6a36f46a428351b58e1a21028bad175094d4636292867f0bee46328d9c45b0a0d46c62968548a35f1ac433551ad8da60d4425251818da646028d5c14d057546a68bc87e2a34f1b4c1fe84e7234b0d5c24f51a38da60ff42738357094d468633d919f8bf61b628c5cd0d23160b1c61a518b9a1a30d426a918b105e1c443c3883d233b1ba4375864523271704159518ba31619ec5c2518ba3161b6a3c4d1930e2220bc8c487890e1a466e42091998dd21bac31c85b50db1462615a863f2311465e420919590661e228c9c787107a464615a86450dd1463e12e82b2a31b070c29f518b8972328a8c4c2b70b761b628c3c7d50fae1c44386882f1082461636b85b50dc9460e0a6821b0926192c15d518186ae0ff425348058b9221044198804a2ff19bc2fc86d8a2fb0fd42598490a2f7053415b5179907e20f28bbc4b7083145d62018405006945ce297861b03d615ba2d5c6ab0de516a62d4808d0b55) (ReplayFast.packedGroup 6 0x4bbc22f85090a0e1af435c819703320f4e195820b0f6a0f4a2b6c56d179612cc5db456d979615b437e8be70e062f9426484e317820fdc8c3c6890cde461a2b6cbcb09922f549b4856d26df12ac5db456d979615b45db536da60621029b5c5f30cee1b7a2b6cbe717aa4d9438386910ada462a9b4cbd517962edc25784c907ea49e43e387e50dee2f94232850926ce13b42498bc102da1a3421653678cf24bc29b2c3f5269d4b561a892d4a6931a849a45363862a0ed29b0c1770dd14d7e30c86530c9e0c542b386cb0899484e3569212a6bb19e4349845b269b4d4428448338b3620cc2fa8bdc8adb1a841fa934f269a1a4c5ee8bc10b360c542b6521386ae14bc1fe8315242611329adc2dd05f14d663418bb717ba12cc9a6535597824d545db5187a30e12442dc85bf0dbe48343725357818609129aac3f70d264d3e33c84b324f2461c2488841269d4d4e0b88508a3a7474c21653518fca1f8c386917923094d3e2df86e4a69b19f41fa85f30dbe20bc91d92fba5f6124a419c5710b3620cc5ee534b8ae20c0c2b353498b3615b29a0c4b90cda1a0c5ee85f30dbe20bc8bc86eb058e2e7a2b6c5670ada172c30d9225268207b29a3d20d0db14d160d681caa6871f0c41c53418352152a99fd2e710714cf60b6842ca4c3498436c533b8f5e1f02326c7cb0c994ce630b86a70ade159c99bc20f0b654cd693c8bb6a667083c0f6533190721b7a997d22109214cb6177879500dd4cae22e842aa6531ae4993c7c510414c9622d84b90cf20fcc21586df26471c343e35321858e0974376931f902a210298ec0a3018d4c6e3868822a63319c42ba86baa62f12e45db5263a4f2498a98ac66f095e119493c88230d794c4e38a875d03b14c463b78714a61f097415a42558e2a1dbc12a530d8aea20b62fa882ca61717ec36f5309833247da93cd2210e1a49e28bbc2ed08b60fcc33e9176a60f046439d870aa60b0f641a683b4a6071c3436f5301895a0d1c92d52ff895a4b7a97ec5f90db94bee0a68b9ea5f314ec20c92f78f861fca97ac4bb25e717e436f483f8cf220fa978d1ff0db54a861ab92a0a5df19bc976c5f9096a4b94975d1ff0dbd4ba623284ab0a0d4b9e3878506a36712e48d952e587ee12d496fc34709214b5625f849ea543130424f5295840e47da909c3fd094e19ac22b80ff2515482e92f918ea40f19cc23286b8a3cf1c543b78256a3bb17e425d86d6a377113c22684010241460e2fd8a66a2eb137c1fe849e907f12e436d48338cfa20b6176853a9057117c35c482784360aea1dbc5d9076d209616c8316903f04ec8fb481d88ba1ae240dc3472425206602892de902700e494a48118586460a053c053014d203e369917490130cf48ee480180b2479a3fbc2c123751fbe29392d48fdb149c95047e98c12482a3f0c2bd240d157e293855e8abb149c2ae453b8a4a14ea084c03b021115662938558838f00f40e341c9807a07220e2c03d03890bc601f82f085df00fc17742f3807e0bca05ac039016902c601c80b0816700e405940b7807202da08cc04d0231043601d810c8183012c06041db809e076a0eec04f03b9076602781d8821f00ec08741df809e077a085c03b02150c1e028830686130144184430580a20c12186c05106190c2e028830a8ab7149c2ad47d790661fb238ec83f0e391c6e41f871a8f8b20fc3fb47b7907e1f123bcc83f0ef11e7e404879e8eb720243ad475190121d42392c8090e491db6404876c8f5320243db479d90121ea200bc81d002d1e5e40e879c8eb320743ac473d903a1cf2399c81d0e651dde3cb87768ecb1e5c3b242d78fd20b5a3e5c7e90f951f0e3f487c28f631fa43d8473f8fd21cfa2e4c8110b91069e40881a68f7f204440747bb904e20923b9c8270ee51ee641387be8f47209c3f747958f2a1e8a3d6c7950f711e6e3ca87ac8d3b1f8434e47998fc220023b7c7e10edd1d763f0875c8ea71f843a94755905a1e6a384c82b0e111d2641587548d3b207c34e464d903619323a3c8190c991c76409864c87f71eec1fd42d78f320b5a0d3c749034d1c6e3a381a680df1c7403747158e3601ba389c71500dd1c2e389806e802f1c2c00b42b789b60b1c0a682b50c960adc2e386450b821bb442088330fae126229ec5250a7914fe292853ea517015494552c787b64b1a901c6d3240549d62759274a3e301548f852258a5a48928fdc04323f548d602a923483db015c0f641ef80ae07ba0f8c05703e107d602b81f4862f016418b46f38da21bca2d5c6d10b5507ce02b81f289471b4c25144a18da61282253c6d3094d127e369849e894b1b4c25241b58a6606d216fc53105bd15be297856e82470154091412580aa0492094c0550251049e02a8126818f014c06340bd808202f2089c0430225048602a81208a9714b42a5454f8a5a153a2b6c52f0ad915ae297856a8ad314bc2b445678a5e159a0e5c0450395074e02281d2839f01140e741d1808a074217dc04705f50be602382f885ff011c17f42fd808e0bf2180c04706011536296854c8aa314b42a845498bfa1522929c6d324a5488e02b9222a5c70b3c26e92cc8e131c2400b52e181b647da96fc31d253d029e06380a5014e179a96ec06f02121cc438a52db8cd6040c96b52d987fe100401a52d78bbe4b5a94dc139007e4a6a96bc5dd015a486296ac60b0ab5)) (q (ReplayFast.packedGroup 6 0x151c82d819f0a6a0ca4845831901060b6422091eb06fa423c0a0907b1eb209bc20881dc83670c3400a908d064a421c18f908905b20ca4845832d212601d403e8089063236a46d5882507320e741cf82f905fa0e041bf837d281a15142f386a30cd611440d980fb028200d4054816a861b11247d78015211a0c7c8448329061a422a963c3a11df1112632d8669002a42341929087063e42241969093089203f44128563052a04a28f5c3ef0b320bea3a5c7310215110600a908d064a421c18f908905b20ca4845831907b20be20eec06b00da0724396810e802b01b418c8143028a3ebc83d8f59002a1104845831d06460cac84490872126209418885630aa6419414182fd0a6a151c82d826f033e07240ee87490e951cb63a987368883147c0a18faf08820054366847e888347b4186c39d061910de941872c802b020c23c940b08fa050c7d781451eb2039c83d8089281e421c21b908b002a47b421d830d874242440c78ef8802b0f6c211806b00da0c64a0685b10b6642242a985350a8e416c13781090e5e1cd43d28751061a00540e44437869a503c843847d02863ebc03a807d01120c646d48dab063a0cac8449093086e110421d82d9062a4244a0291eb0b6219ac30992c70bce02940d9803501fe50460c29010a81f11f40448319064e0c6c19190932112422ca06c31507b616c2a05c319281a502c8ed908aa8170c6418e832328164222a06c319212647b4193940b861e0be484340c181260302a04c18f1f5d501e36685b0a80b151417e5403a50602ca14cc6670cb20a62a00c6e727ff465c1595217a42e1b7a9fec6a505294d7e25784cd26bd492e023924aa7f7151c18053f9813602f29fbd3f7192612bc64453f7897212cc66b53f587fa11429f9c68d08be132c21553f18b6a1b9a9f7c71d10414fb613091c8a7d74a7429d53e9807600fc01e8f6687ab07ec0ef43cf879e01a41ea53e78652391a6f4ce371bd2155c72845978e2a1e642cb53e587ee0fcc64753e38bf619e436c53e1a0ea4444282910ca7bf4f7c5c7868119594f7e339867516c14f7698d86da904b0cbc41253db8f76210a9ecc6770dad10ce1818432a7af0fcc20e53d58c3207a42b753d383023be2743c26f1d0d4c8e9918f36a7a319bc36d53cf87e64dfa9e6c67926154f2e22d8508a79317d49c953c78e4a1cd29e2c34706e54f0692493c0a7871a2437453c18fa211c29dfc45f08b632a29dec1eb05394eee07c8122a773190c2df8490a76f096c14553b58dd61ba42da86390dbd4ece10d917aa7631a249c751918fbe1f74938884723214ebe12e821927354eb630c86ad062a159a9d5c3410b654ea60e1867f0a794e9e16691cea74b21048ca91aaa3230b1c8c853a3859e4e8a9a7c3f50d124d3a9d1c60f0dd54e863458816a73f0b0c10d87df24e246aa9cec16d24894e6e0a682b8a733070c13853778bf24dda9cbc5f30bf62ae29cac3f509254e4e176853ea7231dac3c082aea71f1b7c90686e8a71b0f641a693638c324d8a9a4c68326914e2e2e18490a71319ec9855387813600d29c2c61f0de54e0e938883b0dbd4e06350856e8d33096c33d8698a6ff045c216c45d08594df622e9244a6f717e49755379828204829bbc5fb150d4dd63fd92ba8d33149c34c8816a6e70afc61e535f8fce1ba224ac5c709294d062b88568a64b086493653158f761af2913c16d02e23fa2909c71d105d480e04680890911470e3479314a30719342165131822e1a6c79bc3f3244d2f0633792f4975f098415a49198286049a390c5bd0dc9095e39082569067020c1f7456d8ada20cc3299183254220cc327856d17aa246426a937117cd24665ea88330c9e2edc2b6891917ce1c1c9a086c70b6a180c305918b0ace4d7c99249199066193c2b6937090672edc2b691831066246437e8be7175e13748e14baf8dfa2f9c2b68bc1097a2ebc1a884a302922e7c3c4c2c70f112f062b692030ada42d48a5817102ee414c91a9008923b40140ba8f36923320cc8c18bb70cf215b448c891d17aa12e4909937317ce1c1c359920317821a4c22d935d26a245ac0cb81990a0e1b34898917104160cac8fb53738ada2f549098bb70dee2f94232932ba2d6480c23f521389a6470e9018bc09067460c26088329d830fcc995483397aa460c3698bb70cf215b47608be70e0e13542618baf25ea20dc41a882f254e1f248bc925523161a8441992130c322f042b3869323853b065ea91830ada1bdc76084d317821aa49b8c61d0de53b065ea8bb70cf2130c5d792f510721c3c41a87b917ca1194254850706ae3b041b3841907e246060b084a69d8305840b4918108fe3b029b7c7310e254bee0418488a3072edc5e592fb23054da630082fca6cf19e497a91ff10354bee1fa87030dfa2f945f3868909b64d3a8c1c4b317aa133c1fa936725f515b62b684e123054c961818bc10d264c929b0c21904ba0ae298bc3f30831460e5ea9317176e15b42758be717aa132433c84e717821a4c1f9845b26ba460c41a882f0f9245e49b0842ca307460c36f535986a2130c25253558cf2116c36d9335906214222b6cbcb0ada132437e8be709c64d522b6cbcb17aa4dbc2b647b58f721eec40b841d04da1af22b6c56d179613243da93590e0d1ed6264856d0cda2f2c99a88230fca2f5448c891d0dee2f942768bc10d1a) (ReplayFast.packedGroup 6 0x38f2a32c5c7092d518e29685330422073a97cc5f505da4be2a30cdad082636e292ec4cb24b9517e296853105f951763cc8714a8b714bc298843b062d51661be833705f5515e27f8db4a893010ca2454558ae6514e6ee8d5d04de3842a28c33701c20e041f7544f9b9e14e4701439981c20e62a26d31104a1512e6d38d9f04de3512a24c0f3013a4862a23c15502a600d2a22c6070d121b9aa21c0ff02ad510626b84cd181d50fe60684d11831490e19a9242a3eb47d4237543d8e2a1e148f1543b8b96174c12254398f3a1f42a1bc1b104d1490e107924294231adc29c8a10a86b0b6417e54338f3e1f428f8c0fb025111068f88441024147ee0a091faa86306a40e553f387ee4fca999c56f2666159aa17c551042246c22d2c5db0ba6169431b51d98ce24762a16c351097e128aa15c3f709314c5698a8842a58f0bb496354298d2a1b9aa13c34d07b64d8aa12c351093d498e257846524c5508e9a386e4a84347fc24b541f8d1a12bc22f941d8dbe4c6c35c541b8ab21ae418184590899506618a93ad281a115c2b7928b041e00bc0f6541789d21bcaa0ac30307820ed2a09c7c5105d504641b87bf0c51503e1fe844ca81b0c54356844c8f0f1a4c3c352938e2e4a4aa05c5850d7150263dd86b8a80f45e492a540589be4b523b4c0d304a202c49418768a327464c373440b8ee61eec40b827308161af23a3c5c90e8d4fee95387daa58f14ec1b687b18f621fca925c21103a5433e12d871ca19b433c20890cca42f086415951ed835207b28f5c3d9249947963eb880ca3b3161429d4ffba2f21b9a404c67b0db11dbe1fe93588eaf12e43704753a31633d239cc739097212bc5464739951e12cc551472784de071207ed1e5062d03ee07e80fb0cd51c7e2d693810b650e5e1cb85d1071d1b1608482ab0cbb1e1439b42e986360b4c08582e905dd18c60688039026a043c39a87252492000c05943bd867e0fbc31986310bcd0ede1db83bc8b4f01440268ffa8a8f185c379444985de1e5439444378112121a1ccc38507dd0dee2e585d907250ba63ca873885c715cc665429b8bda485a149c3210e2d0776357861b03d615a205fc37b070e179a035c29b0cba0a4a00ac01520dd018e1a68392802b0b8c844831d2116018c744831b210e0e04070806b03ba423440480bf05c6422418e908b00c63a2418d90870702038403581dd211a005418c82e900aa492c18085a703650ba618c81dd211a018c744806b05c6422418d9087063a422c1c082e9002a06ca174c6c526b6115a171c1dd211a02fc221843b00c63a240ae8faf2822424205fc0631d1201ac0ee908d002a0c64366848480db03749fc406b8632424c8f6832b064e422c843838103b5018e0ee908d002a0c64031909323da0cac193908b210e0b6417c806b00da4b1a031c06320b601140ee908d002a0c6410882e9210e4fec171802705b202fc04742e980c6416c108804503ba423400a831b0646422484591d901be3be4366831b211207748468015063201b424242e38a8e0bf2129c0ff0cd502d6073810a80db0774846843b08865024848406b87b21202031c399210e01ac7ac822700d210dc1cc908704a6089c05a806b1eb20ba41079065033e0054031806100da1c8c38f874f038e0b8c08980e501e61c2404a9010886f02c405b809506d640440ad908e8733094c11380b500d63d64174820f20ca067c00a83990062044a1ccc06900da0c641cc42e98086005418c91d9011e422402b831b20ca421c0cf82e880d7089c03580690892003400880b10e461ccc21b81088893089c1f5843784de41ea1f5c06b00d201b40e287530e6e1c9c1e7c109001602c2174c06900da0c6402980271df20bf40498535086d094e8f69093064e421c16c832b211606dc0ee908d002a0c6417e82f90c02152c34181b38a3e122205ac1b703ba423400a8319016a424c8f6832b064e422c84382d905fa0be430083eb0a961a0c24440b5816a421c191908b01be3be4049822700d2038c04280b5210e0c8c84580df1df2094c008831b2112089c0368319038e14d417483cf0aa6158c0d99064879f02141f385ac84a7024c18d9089044e01a403680b10e461c9c38f874f0ede1cac12981c7033a067c832856303de08bc060425386364224034806300c201b418c853505c61c240ce819f20ca158c0f785ad045e188c129439f8846120205ac22700d201b418c80b5001a024c77c80df21160c7484482d907330bf417c853506be071c3a78723016d02d605a81dd211a005418c82fd06020b6405fd089063a422c1f58398816b021411381dd211a01a403683190a6a02fc1af80b50e461ca43a787ad038e067c832839f09e20fac845831d079e42243118563280d02fe18c82f905b2422405f831d1df2037c8454441851e19aa21bc1c701c71d3c39180b0817f02bc05f80e307ca0e7e0ee908d002a0c641ccc6cd09110c36074810a83bb0c7c8448059064a421c194908b065a424c00a806907423be40ee835f07020f74744924b0126083c108906520b641bc11a8227018210dc05a41dd863e422419290870632076e16c82f8836701a403682350126076c05a92830ead005618c8015211a0c7c1929089210e0b6417e8015211a0ca4845831f21120e741d090911df2502400a908d063e422419690930366158c8328325210e))) (q (q (ReplayFast.packedGroup 6 0x551eaa38156aad7187c2d5556986c618b2ab3c17d1e1d10b6346842caacb0f640315403a8061c4aab1c03102ad55861298156a3c317fc8f04fb19e2605d47ea4efb9df6063c7d8555f9f6e063c780511f9efa104420a911eaabb3c0c7dc818f21693dde7bb840f1ef5556e0be8ed2a64f075c9935025a04a41b2aacc57b0c55555e1ec83baa04b40940b990faaaab0fd41a384968ef30a2c3bc8820aaa7479431555518b9617641c642db85b60bfaaa7c6090c5555362cd86a10ad1535e16d82f8a693535c037454b8d06166c9a4854b0a9e0cbc16c860105f1202e346845d0d79044e0a281128627016418980348f8b1f1440555318c4209029dec6af277944b6a98849ea24315ec6824f7da25a3df42099120aa970fd424b542fa85e16c48d853278d1618142bd855b264e1aeaaa4c5f10455551e0168406aa8b0fd440a55438aa250bc0e5532f8f0e0fdc26b932f1081550615f8bb8aa7f07aca9ec6af052954ee2b8862aaa7317cc33b853caa6f1304250d535288e1284251840506ba00d2a9ac40306b6127aa99c52f134a4862a98c6650bcd54be36c925f24d954b630d81eb0481168ea90882f0b82168a93bc4db029a1bac37485c10b7e190c93b552b8db248349d35529a34248349d155278cfe1614a8e540587fa5012a92c2170496468496895238eca20eaa90d3470dcd482e9058808a42f097490b4c6f8b0a31baa8ec2a10d1e1aea39ec12d0e79042e09a810aa6db17b49b654f38bda5472a19c325286511c609c8470a95f0c6ca5746c5826e1b129aac4b926a94dfe34d937ea3731a548dc53178cf24c5aa20c68929e550fea20943ea79f1a6c9e754298c0e50a2a83c1372a0d528e09b94a28e4f080c393531989aa4e9a93cc4b324f114ae3459318834f14ac0d3471b8a561c6a16bc52905ad4fe606e93f8a96f0504a5b51d98bd647629eac6af27a9030606580c0a6ef17b49bb53978bda4e5a3f7c6910fdd1fb634887eca51f037494751ed841a47b2a1ac32f2869547e19c945e8a8f1a9c2a351b9858246e4937536da6da50a2a8ed3472851546e938883b0db554661a884c30945545e2fd8a8ea36b46d437654018b6a16eca0055158d5e15baa89c3410911544617d802d01790bf617c94df05f9543e19480db0e1550e621284f92a1e50e4237550f884a0c12a86c477089d542e31083b88f2f00fc3cb871700120bbaa84c5db0bca0efaa83c26f021d03de07b819aa6734ce42d4476d8eda1d12a82c6a308ad02ae05580a90bcd540e2fc8347096a0db2a19d43305dd4c5e25e9316aa03119425c86bd0c861062123d2150c5908fe12385db047d53fe30482389007149c3028802a9fb166c0ee54fb96262f648b98cf8a9f31a9414b5369a6d20e4a1c7c38f07261804a1a54f787fa13a424f54f58bda2022a79c66f284553c610d87f6816b04b405a54efa4921f4423954ed876e2094a62834d0c320eeaa75c2f9298a0b6c1da54e98bfa152aa73c38105f15176a2e8594a9cb0c3418b42538202094aa70c09329c1538e22b86a30911538606580b2a9bf18042a554bd85a652f2a6ec19f03b1536e199808ea9b3014494954d78f5a0f42a6ac35f0165534e36486c301f5534604a94c2a99f18cc2d954cd84de0aba3a5c7a5060911c6238874b0f9d50cea19846ea9970b4c18254c986760bf2a63c335062d531616c832f05f1530e06a83670165530604a80b2a97f1aa42769370a97b0c7418254bb8ba20efaa5cc0fb024552de07881228527014414954b58036008c04754b38032008404754b18cba043aa57c05105a64cb28edc33f0a3a476a186c6190ad1028609a830c813f027c05085e68e7b039c39e811904ee09a2085c03b03361d043a187310e2e001408554ad841a50c238cc03b0e3152ae0a193baa7f30e1c9fc54a987360e9c2f354a7867a147c1f747a786360b4c18282ef0eaa1e9aa46c3b7069a0ed41bd928f8c425232946c66f0db1310e946928f097212ec62154a587560ec42f354a381d209bc0844c6d83fa31b2a50c7150f0a0aaaa4fc0f92515471604391c4a93b0d5c252549b8056031aa4cc4291af9525e69185051a49525670c85051c29524e05192189b2336542828d908533015402b8298994b14147054c9b8c4e36d2639cd45027236e2637c57b193531b613e82aa96ff14bc5bf8ca505da31cc2b98c6e96ff16142ba8c6d05da328a5bec52d0a5e2df45c0857b16fd5216a428e330646391aa48c13d026a3552a47c0dd291b026c063548b81a2522604a80b0a90f051424442e38a5a14bc66782e3198951d6a3a8b86a90b0cac1938e28a907520c38943cf8e2e1c4c3918731079d520e398810ea9030e2417f4c83998233142bd8cc298fb31f4641547f8baa17741da547d9c8e14147284ddf9bbe37f40fd8dec9bbf08240ff8ddea8b70ccca2d4d519aaa14146a8547b81d24a6a664ce410c4e37e2660c52d0a5e33046658585199151e66a684131c253296296852f1952327e64f8573194951de6268c490aea311aa3ac573171551ce61b8c310ae630eaa38ce0d0d6e392aa37d1bd0ee136167038e0306ce346a6a1cd891b0a09bc6a1546d8a7236b2a35c321102535ae028804d1ad531fe06b91e698fb14b42978c7f0aea31f2a34c6590cca114c1ce8450a8af519c6df94571b71519ea3385050a06392aa33ce410a02) (ReplayFast.packedGroup 6 0x1562b21c689100d1e1e3038786ac8309749f7c67307e64fbab1fc2c3231d56f635795bcac7b097413a563b859e1b9ab1cc25d0432070c15c946fa8de09d2b1bc2c7242d58d630886af08554cf626e933ca43b183c26d921cac6717941225631858e51123a3c5270c161d1ab15d1bd0fd553dea0b85d929ed473630a86d30bfe579a8bdc14d096645ec3c792710fba20ec8e655fb8986469a9f8c4c328494bc60f28294a18b19a4133835b094d1ed69f886de885b1ed497886890ce658c41f9845d09ba10b416382cf16762b9453a91a1106a20bc3e491792bf510b622e83f30d664bc423f87b50d1219cc70b86e9108621043e487bb102e1c34216880b022a01aca5690c504d658aab18cc0f0b462d92b17c2f505bd0aa6339846b05521af2b13c15506ba129a978d2f12c330ff41ab84e7230157ce2ba87ee8f6b1ed461587b52be632fc359847f2c3157ce33995f30f6a2dec36d882f25e22ad48de825d0432581c15c55f38f6a1accaf9847f197e58665bd825d2c3220d48d08ab4ac331a3422e83f30ce61eec9a08817103a33e470b85710586077458955f3a5e255f625491a68ac3182c2b052f18f6a4bc4a1f86732c320fd4a7dc4b32c0212cca7d543fa87e30aa92bc2190bf6495aa7dc14d185653ec5bd51cda39a552aa7dc25d0db620bc91d91bd2afa552a978c7b504ee57cc97886732c3212cc1fa84db16f6097436d8835105e4e848de93b329f5586666e8b6f0d12168e163825d2802168c40452f18ce65864259814d25e256c2b0cccdd16de1a24163825d0dd25004420870d101156be04495aea87b13242155245840e50f2657c835105e48ec92286170a8e13242158caf2c4e56c2922c8350f9220dc3fe96192c4a4912b16c35129ed1ed63da934b8d565822215c68d08ba0fcc3e487bb08564d2c40e562ba7c62932b14cc250af60a6ab11c4eb0a8d58862c886c4ac3f0974909880899eb47fcad847b584ee1beca5f962319ea151c26486732c3e17b4b1083f5096649e436f8823106a20bc3dc923b09224e542e1962708ba1a3440e880b083a1ed42c880e90d89589e0a68c0e99eb1bec3558cf52c4b13249b85623a97e1bec355956b099233d4b0dc1eb22e60ebc11f4cf5ac360754339829500d6096408a8cf50bda588c1fa84b324f21b7c3e38835274210b465c5623954632bc66b93e32b7620d267accd907ea33d2b0dd61b24f21f1c3fc9245022a588c12c8296ac4712cc1fa867319ea17b4aca86df155e3094417821926fb46f49cd4cf58ce62ac467a93e3274220d2922d37d2b2a491465c537d99ea32ec345937cac433064582961d16dd587e5588c2716ee2c3c2fd961d8586482ab0dcaa32c322dbca0991a0a72f4e5c36f561999b2565466b53b385864ecab0bc4bd25e5099e1328266ac2b210c8e7561381be4c72b08c2192a5d583e19b83b4a303460424f560d87fa13a4253560b8c3e505ab04c4eb26e1505e3549416ac0f05248d15333862a1ab430c9332ac0b41bc7e881751e1d580e38692f2a43b487440d5601829a136c8c88492abff137465755fd87b618daafdd255085630941819172abf3135c9b2543fa87e4d3aafbc60f0dcd56169299585094957d630385ed2a4147662c291d9081e1ae27fdcffb105d55169159545108153ee67c831529f5546ea8d918ea69f30649a78c2aabe7306461586892be3136c9b255ef8bfe011c02095e0abdb13acab555eb881620d2af4c5990c6d491622e868d2489579e1a884c326b2494cac2c403080a56142f355e58bfe0f6c03155e39e463fac0ba908eabc30f6c1a68390abbf053488f55dd8a06442aaedc313266557663fe9594a19f1a3c86755d78c2e159a9f7c68d27de2072aeac3c1076d574e2648546aba3011c0228550ab9f10149ac557187e655c2ae6c3f30859572e1a88392ab9320d43dd880aab8f1ae4207853aab8b16640ee53a18a4e4e82ae1c57518e11dde36d8777107557062ee866aab7f1304ac355bd8c32159aaddc6792b730fcc9a044a386ae128aadbc3c10a4156d6313914eab670104021816aab6312cc9ca554b8966552aad7c123052d56b63419542ab570cac38b5479a8f23862ad4cabd0ae62afaad3c6a10acd569609b841cab471ae420491d8ab43015c02c856eaab31814aac559f8af620729f6c68f27d95676acd88350db5566e347825b081556660eb87e8ab2f06a40f755958c0a15ec345855aa81f1aa4a0755938c0246c2ac8c0e90211563e01d803f083d56362bd868b0d75562e300854cab132b849d68ae8a683149c9a0558786ae138425152ad806200cc9565585843e087401a52f7a5ee14faaa9c67d0bde554c416462585da19f42928347096217bc95387af0b9220b4312836cab07104c85755818bee14ea3d8c7b1278b12c49e2557f80660bd4aa1426784ce00d240ec673103944b6310835709c2128410e912c901719cc40555458ce65512abec5c7057149463109250aaf707ac14a55798c420ed240ec68d103955de04580890b6547968f28628aaeb1e2c24b85c3102d4d0634b8816846f1d9c3df82370c5607549a0557383aa0a52aa2c5270d165512ab8c45d083955563ec87df102e49c42e282ba881719cc205511f896255527bec13929dd3dde88f8f771ef955be2729370aaaf0d34aab41b5843a079c0da556d876a0e3e1cb832f071d)) (q (ReplayFast.packedGroup 6 0x4f74b37ca57057e592ab36c5fb269d59ae2cc854cacd3573c9ee8b52acb715d4b2d566789be0ff41ab91a7281a14649b152fb810e4beab32c2bf2cc609ec25c96672ca6598c13d96650ce6573c347826104ee592cb2788350f76481c2bd8cb9157d599eafd9652accb119433995cf09724f745c65663a9e6594ab30c7e50a0d597e3028628acbb12e4b2c5653a97e594ab2dd31b240d596637e827aacab2dd49eec68f05424f7435e5653aca6573cb2a56578ce6472634791c8acab59549f18aaaacab20bc8de93251555472615f91c8a5570984955565389660fd49f6c673057e4fb2b28d1bd0571593e36f92f30bda31d2917c4e3245d56de35695b6ac9b322c2668c94ac93321c22f8c7885b30b6417d56478c260ee2b14c3c70bde18b2b10c6070c5158561a68394abd31844af4560ba6a2141a3dac82310421c348bc87b4abfb0d5c25355db899a12bc9c752518da64942aecc79b060d574e1a384ad24b1547633a951c891f191c247940b843217c42e452778ce2502a8cbc45f0a0d0ade15b919724ed4dbe2f28242821b4dbc08655cf8d1e19bc93755b7862a115aa00c6130bfe57f2937c2610582500436c926f284d568e1d685e6a9e3183ca78538d89c64e32216c2cd0859566e084841eaaeb1ae431484592b6d55c605c8353072551962f18244a43f180490f946500691de634782a104b61de2aa2c57b0fd953de0a08124a9e713048d3546585ea0e32a1fc3fd27e14ede15093b6a81f1eec3398525281d509ea0095209ff70fd47fd526f905e17048de926ea81f568c40b41118222051a8ecc67323b14f3e8d18cbea39309840a695552aea47229c5d38305654d3e9c193249ff712ccb2385b70b7a3fec36f47798ef2202a216c42d09ba1f24b0a53418ce60a84404952f106a1714acd53038c0e53ca95dc129246a573a909c77304e14786308842a86270c4c2b751b98ce655c270bc5ed0dbd2f56292921326d52f4e18782de977b1ab4aed47e1ac0e1f82587c219237121be0eb878b250e0a2222ac1432a2510b626e93ce84f710b4339845504f621bc8f08b0f178e12cc37d8bd50bda1b7c41a882f0f7648ecb248bd30af62074a5f8bbc961f115415f827a961b20d4417881724764e2a437c42d0ce62c3443782bf177a1a3437d940e90df10b44378b0d058232fc1608b0f27c62ad2587c2c1106a1eec40582a116f52c36216867323c2582ca0b94f70df6180c30b84a9161a2f5456a8bd30bda15ec36f829b106e08ccaec4b0d857a2c3c58685ed0dbe20dc41a87fd0f76385a8f0c42d1c370afc437c2c717b109ee70d86fb1c3621bc60c842d17321a3c13d95d290df10b45cc867323c2303c1f986fb184e21bc2a384c926fe1edc410880b05422cea8f0d60b282e53dc37d8ae50c2e12a46138c250bda15ec36f94132575433e1668b989c3710b45cc8455059a30aa70bd58d04fa5652437c5ed181e19cc612857b24ea207425487f7a606208a22ac45514ea1acc22a842d17321fdc23f8c0f08ba385c1f98673219e115459d47f788aa386c3398a750fee30ac43791e11c3521be2fd8c252afa1b5a3fbc6fb2c16505ca7b8c2715ca180c30b84a9049658a2326c60726d9115670d864d284e1a3c9a7964b10de1154359847f0ce62a64b2887f688ab1acc3268707269e509c22a91e1885a32e61fe84e7293e468a437c6b31c361934383934f284e1154308852f2c9612f4abe86b308fe1a3c3698673156a2a6454183f308ba478470b8215102e1e2c42182bb24e60524264951888ab19cc347964b10de115465c87f7956a2a641f9964688ab19ccb25886f07fa2ad455784550fed21beb258673095212f48d38ab5155e1fdc54c922b07e24d0442147f78da62ad4437886b155e2a0c305922b26b221040a4815502a646543fb87e12432085451e861523c11936a13934f0df6592ca1f8673156217b436f8837106a1ff4a328aaf0a8e1324274864ca8cb15ecadd92bb1532582c51e464d8d6611fc3268a98a84f509c9a7c42d04c24d3aa07cbd50bda50fc36f8837106a1ff43dd940f17a6151c30b86a709d250f45de540f885a19cc2bd8605103a156435c8bbd06061164274940ea87f12a493a4cb98d6611fc2938e1708ba32e2a13c42d2c96298a9a7c25d164d4726a3282ba9c3719cc35996210d1e593c38396532c9a0fd48e4934f185650fc26484b32a8a591c61294271c35472634791c8a84f509c263564dac9a594e130825b1675593eb10868f0df609ecb2795d3239312cc1fa86732391574e1fa8673184e12cc2f686df106a20bc40b93a12476170c61295d30921594622e8e16ac9f09ecb26cc192c962a8aad1c6730b0a568ab25c21927c6497c159427b8ce6098460c8c27096617b436f88350f7609ec4058cafa97e303a13dc67304c230642598c270bda1b7c41b87fd04f209ecaca8c250d4e52fc6575621885a2f1c5cc84b307ea5884b008bd8ac430fd4259842d0ce61bec5ea85ed0dbe20d441787b90f7648ecb248bd32742563412e9620ac930fd42a384c9029a124ab10c3f5085a19cc13194bf177a117440e962108394c36339930ca93f1ab418a940d293e115a8e3c1d72b2946ae2e385c3238e46aab23c815102e210441a87b4a19f4684867882e8c9b098422e83f30d1e19cc15f937f1c2e1932aaac2bf04c20534aaa56458af6) (ReplayFast.packedGroup 6 0x4fb634895f0a7bb181c375539590624f2a8c1c3f308b6098408b869b23054d3e26c92e4a69b05346374cf599ea1d5a995c5732cbd4c6e2769384a5431a5493751fda47646f440851d9906e1ff434586550c9e55cc2ad51b58c1e58ea651c335042216ca64fc5ed0ead327630c941898df447c8ff87de98731954327957a986f13249f84c358eae133c67a4c2d8d124ea2612d31b0fbd306e27092a09823135492a4c05a41a20fa30ac6150c6d2fd621f847e973b1a2c2f6857b28392ba62f6959528261b7a53cc4d7236a47f24a6d435077125261668ba088c732746548575194508966378c9e837708941b941b98d1247620d3c3c7236d052e6028ae9184a12e49958c3909aa118c41f88390e1e142c5748c25180a4cac61c84d508c62cf461b8701186a0f341e584b92b3a2fd441f88390e1e1424233882f22f2201c322864327464e9c91d88350f7220dc9ae8c110cf225344a48a792bf6306c8be93950b8e0d241a5814b173a01bc92487150e161e5439a875d0e12077c0d381bb03720bc4acd4b9d88c630145748c2509724cac61c84d5167a30dc41f88390e1e142422c882f22f24e9c5ce8701186a181c33c824d053615c42c491f90d0630b259ec4b90cf21194344934c88c74cac61c8c0515d2309425c959d17ea19e44a68949032e066423183c1167a188c2ff8701186e1a249d48c1b06a2130c1c68a7905c24c2c41a87b90f7654041e99206967b2ba4612932b18721354ace8bf5180a30d4303883f105e48ec8bc86eb28ba05c460895b12bf6306a231cae9184a06640cb932b1872135460284b90cf225344a4934f0d6620fc3808837105e20e461a87bf22f21c3c2f68807274e141c322846327da29e430386290b1247dc6b98b3ca69f2ba4612932b1872135460284b9186e1c1c232868927ba141a995cc0515d2309425c959d17ea1bec37b8c35186e17b42328757106a20bc41c87c924761c3caf0932b0a0e132426784d3183650fc608532b984a301437b8c3708ca13f49958c1b272a05b4ae6934ea657130c275932aabc32ba46128c050bda1d5c41c870f09724f2c9a7d4bf18214d0630e83b495d34d0460895e109ba1a4cace8bf5180a4d9460d8ae90dca210438693e314f12ba625f86d31296253c303860f186a2ba42ff912ca68356745fa940518363014af084db26824d3aacecc050fbe20bc91d959d1836206c26d84cf18721bf4612559dab3a53cc608959d180a1f7c41791792bc2137434988070e0a30d2934c60724d1578637e8c38abaf0ccc18b559d980a1f7c41c870f106a1f243dc84bd0bf219e4612961918220fcc26991b308b64f2c20c83c7186a567461b868d2b9a05dc37d938f18714f2e26993caa6bf095410382090d754cc62fc84ad0c8618e497592fea43702acab047e78fce486c9af86eb0fba18e42da9330abab03e4ae4c0a302ad567617082ed0a9230b2abfc50706065752a2ec4d128731a4c40353ed8c0e17b431686290412035ca2e53dda6a219bc3808c36a6830fd49a09186a79315c43bc5251843a49429d4c4cd26c94e4e375927910814d3e3818c36a68312f42598bf5280a306a99dc4ef07694aae9d68b948fef19cc2f684b30fee2072909c35f2989472609381210d4603ea086c13901d204323d8c79905da1ec2724c34d07b60e326dec31f287135ce9c481c3242620d265cc4d925d92d9ea9c929d26d52c3619283292a050ade16382b690df19f49c9482d8c0255fa3f8c5fd2bd11f8633e93c88ac31a442b047df8cf2585a3d5c5ff2bc11e6633e882c8ef317dc9d44737868e12b41b845c58bee4ea40e187f08b6f098443792aa8b270fd42598b0d0dbe16dc2dc88170fb245f2294c6a72bad10be3ec87df102e49c42e282b8883b0f6c1da43078546597415195cf04c212e413d8705085e0c1c20e966e860f573c1838b8c885f1f84ae78cd116da17b49a0441d85425724a7a4307857e045c3bc42bb89a6045c80242a385764fb41f983f505461f84339868f16c61bf437d827b16d217b436f88350f76481c2bd962316cd0aee9f686470ce60a84ace42a3ab9e1f8415183f31ae50a9699d837285470aec31187e10ce6573c347826117aa32e49ee8b6d1b7a149c2db85290dbe20d43dc87c90f76107420c86bd0d720c9c15185930f320a943d587370212039c183842e9b7b1a3c6de867304c232e440b883525e659a265cc6730d1e09846de87e12b9e117462c9617106a20bc40b91bd197136f615d87e10ce61a3c359826124da4d3c6de84f108fe47242618e48a39319cc9ee86732b9e47245ba4e499c9220543e3937f89a64dfa9a7d5cf0fc235ce15d8d7324db11946dec70504f535ce33993dd16d90aee15d86b30e0d0aee3f086732b9e0aecb278835105e46f46b986730d1e098440b8cb98b8a49b215dccb909821f8433995cf04ee4aec15d8d7387e633442f6934f15410aee339868f04c21b6c41a882f102e46f42e28dbd1ae6098415f816d057532e633995cf0fc232e4b2b8cb508ba595265cc3f507e632d23f0d6532afa599437d87e0947f596c9b547e1aca609dc65c966304f65994b29868f2ce217b43ab88350f76481c2bd84e90d524e1415f85ed0eae20bc8de82612c961f8451f5671acc609ec15f82612c9619cc23293dd14a55996b32957d2ca55996b32870504f6119433995cf04c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ca4560870319fa17cc33b92b1106e4a9c3fe855d0aee4c24944945f289d4c262968d071b3e14e4a2f8daca51304ec984455d9c22371c6fe853b0aba04ec06b9288a6531a2c33885752652156aa5dcb19058630f2a12c6192ced49f693e8ab2a80f2e3c56287791a1149f613d8c988ff70cf493e4561a4aa1fec2b0505fa0be41d41138e92a67b09ec559533184f6266297fc33b29d54b962b894dea35f596c35e4bd784ce46ba4acc5f90cde15eca0892f28627172ca5d407186262514038805900a6147c1db46f58cde2e72287c3fd28490c4e278807100ea016402a8079062624f428783fd29c5143e27892c0887b0d5c5eb431380e201640298313125610f426689610c3a0d341df443d862624ac257807100b2014c22c83b7069a0f041df85070c3a18643f1940712c10c4e038805900a60edc1af84f100ea01cc03c845907820fbc0d384cd12c21bd424441a7895e4bfcb30407188b213242878945267a24f425794db12564cc4038861d034e2582038c4590a1e251499e893d29b624ac25784c900ae008c0108071004a484497f87e50a0e0f1c4aa8959105e48ec972893509da10f418989612b8349540a5495997821c044ac52ffa4421c3497f863d19ed536e25784c900b2014c1a694db07720f0428387e524f224c2a6dc61d0c3225840a58691293f4ea4498533d8a1e01d403c933ca80f501c0a541a78c06184c37281a712a94cf62738480a58301e403a8480a49f184c02c8053069a493a376c6170d4e5682287c50f09c224f425989308a1f143c03a807908b2138c2708935127a0fdc376814b0c32568435084848ddb1a5c26480230042014c02a84e109ca055c49e89612582182ca4f86ed14f2210c3e4933ca93f05dc0b88fa0a77f0ccc19e83b4a6f342e42ab90a28b3b1674ad351cf84b60a842054ca9995230f48e784d5184d473e2608ca9187a469c26e8c129a231ac4132866a99d313e48454ca99952336ea5f8c129953134c37e8c26987703c49bc4b8b80b2536a58bc4cf09aa33b2560cc3b19522e2c41791791582344458b8ac11a22135466d4b8b907e336a58bc2c7162d2b065c58149158233a4667c4eb06ae59cc2534b8b958233a427594bf17152f961fe949e9717333c30e91cf19b616ac5c58be4a39f473c5608ce919b60d5c8d193bf09a6333a9dfcac119d2336c278960d199e11fc9df904ea39f2b042758ce897170afc2698117239d2b0666d84cf15822e2c66d84af271220bc8de923b18760864b334cdb987657045598cdb056e33a2aecd5d900dd570655986fd1a21473e91a8feca35b086416291898c1e20f2685c3df0a4133de25a92f299b71304ac381490dfa30ec66d91a7199d336e6888c69858e137434986e9108246543869188985305bc7924bd78c3a0efa58bc6eb239e1ba4915860f17ca1a4c6858b172472333a5bcc331062d2c4631f86d8956733dc5bc8cbd17ae336c58884c318520974404882f237a2acc10c82b92ce646b2588cc2918d217e45bc8809105e46f465e8bd719b658745889675242e2acaa80c6d32b82129a9ffc25d2c95491e2fd9610a3b707a4a8a4f7d81aa3df264bc0b907292f5e6148ab323b62f5ca808c970cf259b28edcab32a02476a388c7110571476e65e85fb185208640a686ab2d061f7461491db0572192cb128492a3b749c441d86dc99ff14fc3d1883525610dd607091da86df0dd42dc836e8b5f14bc29685ae99f7491c0cd4cbd997a33de2fd8ab2997b33fcb448cbc99e34a9c3bc4cbd98522acc65e8bd704c2592c64b4cbd99fe5a043058cf70c1e2c449ff8cfb2b8a48e46788cbd0cee1374b3e568199fe30a441e821915654ffe67f9681156520f641e968d0c7e4ffab40d68f10821c34b40568f9852086430385ed2d125a36373863910795a2e1609428ad130b1c61456878bda1b628c9c25d23255a1634984dd0dd95a0e55988392d034f8c64b567f844e3efab3ed3470dd61ba492a91cf0c1e1a4c67b8bd7162248e465e567b8d22508ab3cc09d00694f662f993d8acef0c54a8a56758c3e0afc5eb84eb0b5559ce32d96089947596c67f845b19a515be2b78ca30ad159c692f82b8acdf13f489e566986064fca3a7cf01031a3eda20ec34d0839001e10082510ed61d3c38b80070389162e175858b0a75599e0a6939b0c96124a24cc3f7029a1262b32c82f256120ae346882aab4b065c0cc94a08d7f11acad286be947f1a2c25c8a3ea7d717cc9f59342acc7598c1c6541b8d16506ab31c1690721597e08b84309d831a347605175898245d2af9c6fb17ed11569d6940d2cce1154adb452b906e20d43fe87bb2be609f4295531788ba4c5a9a1c4b326d54c5e17687df26864c5a2c6c58d0555597611680d3045116362c682032a71596e232827aab8f17cc344857524aa21144218841254e1eec38695c726d50c3e18783b4acaf04ec0cd924705555956271844caca7093c12694a09e77452c0bd8f3aac9f4eb40a5563b906a1d5ab11c2c72339585e26a93a2abf3483437555e98be61d5a9ebc45b27ad06ee2e381baabc356dc18a936327aa047c916559ba6d620d43dc88370f5e0fd417693672a0613e420c5501895e12cc64b543f85c2209e1f9943e883f0fd417684b1083d098e0748263104d50fe22d84188ea31d443c151ad829246b2a0cc6932bf1504e1fa84b32c01) (ReplayFast.packedGroup 6 0x344e297853301de07d46f14d0f8e0230f2666cccd1c69331e6638db09a1b3434196832b1c7934369f38e509a1314b42989458999b391c2ab8de6998f36842ab8dc6997b389c29c8dd498ff347c69284131a2528dea308d44946715746e34a239a9237da50bcd071a1a2e32509c5d50bba4a023cec1c314851dfe3bc962b242d16366eb8d1706ce374a2c1cd1f06d238a21fdc70d25610f86296853128be0bfc2628a2a85f734546d182271b3d0b566af8d3102ea360214cc20f03dd043e1a085ae81df0bec2c1858d0cf60a6408786590cce148c296852f052a07543808705234220dc41a882f254e1ff43dd923b237a1de4a038d05186633cc415868b04ba08641f092070abe205c2ad86b905720b5407785bf08da0c1492c879d07f516362c182fb0b191d2e6f78dcf044e346a39bc203040e37322c6c10f0b1a1c145bd458d8cce196414a81d50a5a2e0c33b852f171217ec08782770e024ac45c78837106a1a2c95387fd0f761ae435d853b0abe20ac236813f0b1a0b4c3a5877c8b07043c2968abd0a5e2afc3808705158a2ad451f8a948b0337446ff826f1a9915e632c86510c6a1b3a17dc10f0e020bea286c1e304250fb6297853108860c5a1f3c4b90976313a1f0c52d142a448217dc571021e19642ea86670a5a173417d86370af20f8419e83e724fe050c14b43e18ae2173408785d50c6e0f842bc85710b9a043c2ea86370a5a0bec684870519e60fb422f8cc728d204741f3927e87db043c2b885cd0baa14b43828637142a0a646fb858124fe0fb4511850c8b0314b42978d050b06160450b8a13021e188c32c8667025636e406b8255045e488c14a450d878214322bcc5d50b9a15c40878637078214b417d8d09011a02243828cf30912328425c84651bee14366dc852d021e1c14679866f0a5e34142c18581142e284c311819718fe4c2c70c883902fe4b9a17dc52f0af20a642b8810f0cb2175433286670b9a14cc29886510c6e0f0438282fb08b21434254936b10721c3c39b8575197a141c2648b17288e540239bc52f0a6614c467c850709a6133c666961119cd15e65128575146914362ea85cd0ae2043c31b833d0a1a01f4244450d88b215c42e6810f0baa18dc1e0829904ee1dfc05787370aea15e42bb8a33146e32f49a6936b1c1a37e441c870f2c4a143239bc3c10be61774332852f19f251549b5883710721ebc38785070992127c673873707b631c23bfc4590ae2173408785d50c6e0f0433b829904ee1774332852f0efe0e5499d8d0f0aea33e4a2a92f510721c3c28384c9093e133c6734d0f8cee14bc6878a33146e32f42bc857725ea12ec41c8e0d1a4e37e438780d3103e14323bfc5d50b9a15c40878637067a517a17dc10f0ae217342ea87050c6e0a6413b852d0a621dfc023833705f60df41c0927d0aea51c4a2ac52f265256a293ec52f1a1e28cc51b8cbd0af215dc93e934d895e4ca4676527d9c1a349c7258df9027e034c8fb477f821e15c42e685d50c6e0f6c08785710b9a17543828637078214bc99d852f24fa1dfcaf484b9106e4a9c3d782ed0fc20dbc7018df31c56089c35b8ac4a677570c63b4a2389524ca494c477f994e15d4656455da8da367a087c55d04ee14cc298829929d64ceca2a8a231c22357409b94df28a6377410182ab0d8a1dfc07280e925061cc490c8d9d021e511c04e80a316ea2d0c6968d41269a5382a6fc52d0a660742511c55d0a5a14cc99181d114454c8e296852f29bd288e2ae94eb04ee14b433d968728964c8c41791bd144630ccb30c25d242e08640b882b8a24312a4257932919c1288e89086b30a5e15cc2c385890386288c5138dcf1b9a589609d80d723ed5156296852f008a23d450a945514494cee296852f2676020403f85aca92709bc362533b8a5e14c4a4985330532589401a811f298e03e429694c90b521c0c2b8855d0bda19642ea85dd0cca199c2e6829503aa083c2d6833f2cc64ceca4e84a90dba20dc3fe87bf2cea59843028ca7254a31c2b30c6292cee598467c83c718e159de65f83c718b159d6296852f1a0a331c30296618d2e156ab12c6590baa177c3338295041e488c0628244a4031efc9005611a88e468ab06c03d04064a4a94cd60d095e4a62b06ccdd0976319264bc5dd0b9a325aad4ccf9095e339aa75c6590cce47ec14b53298a6614c499454e384de3762a6fcb830ae62e22a6dc0d72cad524e32c8667052d348671a8e2706ce3482a27c25d04e135266a484131be54d5e04380850b5944862979120a653511c92953238a5a14bcad45121a24216142b98d0ea24314b429791211a1133266648e569937371c64d8da29457177429685cd0a620cdc1c982fe8abb14bc296855d0b521acc5158a2f04ee19643338295041e1b3438185ad19fa0c6419f93231b72368c6d38db5027e4b8610392e0a6475254a33817102c23642686c1c3158515769ab855d0a5a341c5188a2d0a5e343432c8667052e04549918ac10aea4ca46e353238e0611ec67e8cd11956134c958869726454d5e2968d07146228b42978d0d0cb2199c32886cf158215d46e38297265338940bd81711a823674984c0f9292515765188a2d0cb217542ef86670aba4c24911829702864d5c04753098cb2199c14a455d83ee11642968d07145628bc2978d0d04ee1964333829503aa078c1068b190c1a)) (q (ReplayFast.packedGroup 6 0x341400882e31a1203446c88ca50eb638d2652c095007214b429882930e4634c2515cd0501a200e440c801105c63424296853105fe50d41af815b1b220254059872314560a4c71b85051c6928ae515820b1949343e296852f0b5e15e42d640ed8166538404a8d3d01da3652515c20b1c0d248e296852f0b0a15ec503431980aa0c62171c0110a5a14c4a6482e28edb066c3b6825085c7004449182e2929b035c0688d18885310a48fa479d8f3a38e2291c4e501dd0b8e1718522903304f43c1c13b1c15148e29685dd002217544a642e39a0a0044023852d0a66014c994875b28be023469981cf0f064c2451586510cb21b3ca33852d0a5e343c6a182e3044a148c40c8d35992615d464848198baa173429084e501de18dc60382b71915148e646814d18110b8e32c86510d9e519c2ea85230a5a17342978681267a148426484e309ca03bc31b88191a6a2b04171860707e61a4c3728843102e0974a394d359a6a51c240cd4911c7a37dc6aa8e3701b20824313803b103134d635b84111a95343e2ea85cd0c6e2df2515cd0d1ca2395c7088d9d1c76391c6ae8ddd28a6014406c803b0822080c086478380a6004402385cd0f0655c490c866728be28ac3328d0e9a6700442ee852d0b9a14c417f81630725330e32c86670a5e14cc14b81f099833944a4c8e3a97cf36546ce86b71b112e161718cc10af615d46614b7d8a5e2df45f383fb0b0a2e12682c0110a5a14c4a648d049a63535417f4d2f81b6368a68fc6650cce343e0ae81029a0b371c6d389230cb21944a8f8db90d9e1adc2ea85cd193618dc5604be78a5e51d45be4be38bee4af25bcc72501612b6e296853108220bfc720835f071253846914923866e517a40fc52d0a6253223cece4b085235d23c1c52d0a620bfa3adc52d28690aae02a80f9055515de36685a887db0ccc1f640118022353c8fd85768e9b1964332805500b2114a2bbcd690aee36b2397c053270d160e19e84868aef00446a7816d02ea363c0768d36863303c490c41c98eb61e0a079c6350b5103b602980f281d714bc2988b78802300440e48e02802303b47018137002235a40738be30212248c073804d1c52380c09b803b0a5e14c439787350e76492418c9485063a389c18b8423023209dc14185771bc900460768e291c0604dc01d80550f3a03ac39a881f002234dc02587132506537c6e9826f294604246c780e50556347ca70858315b50aae2998531008259e2008c52d0a660aac07587351be603b4714881f0f3a01547018137007609bca5181091b1e001400893090e2601043a68d1f044e0712075c0ed124603b4714879d1c0604dc01d86590baa1734328924900a2389c0758333066a38ac71986cf0d6e37cc31b8627158103ae01d80ed1c521e7470181372492012c69b80511c4e0fb41d78e2b1c5e13e40278de51c0604dc291852d039a374c075819b1b591e7618c8329063a1e747154be39c0614b42998be281db03b46d64be384de0aae0e88dd28393081c6f940ed97c6384a075c7430f021d043a68731026e00ec101826f2a0e042415782ab000a004407680eb0d1e19cc38b81c503921c742fb87eb0b152f8e0bf817b1c5e0e9469b4adb82c238b2491ce29103f03646d6479d87da389a306c0e725b9156e06680d71a690fee2ba857315810956699816d02de34ba0ebc701187d03be07781d704aa0b2415f8aef1ac214bc0a58b430a5a183453f855b03860a8468783fa8c1b0afc619455f8c564854b43455b94fe14b4619853303a234145a143fb9b9e377413e85771b95095612a80ef0a5e2f8c49189270a5a2f84299867707f62f9c3808be90aea1a2c7088dfd0ab607540fa822f2562371c41b88350276035c3fe87bb26be157c18f86b887f703bc12a852f17c6248c493852d17c2196432885731c2237f4103855b07f61a2c5f48dc70d9e035c40f951f17720bac719455b84aa37f40eb80ef0baa177c1208ded04662b6a1fdc0ef0a5e2f8c302852d17c215cc0ea855b07f61fe229dc52d0a5e1c0c38285a884ab03bc2968be10cee17cc2ea81d70bbe15dc1208adb0a5e2f8c3068571256220dc41a92a70ffa1efc3dd95390a76095438287010c6a2f645f4868b0d72156c1198df50a0a368a12ac0ef0a5e2f8c30685770ae2248c49381d70a5a2f9c2d4862b0c521acc381820104660c8c5ec8de1251236820ebc0ef0a5e075c5f1852d17c209543808be70ae63894077852f03ae2f8c12a870117ce18142968be10ae61c0c5ec86cd0be64ac46d49495240220da12ac0ef0a5a075c5f086770a5e2f8c5f485750d1609542d487050c6a2f649588da91c2a20d4282940884ab03bc29781d717c614b45f085751c49075e698879d03ae03bc6d88dff1be2357c6e890bf007a36a409d80d70a5a14bc5c48b8311ee09526d8c0ef1ac317542ef852f23ae0902699cd61030234ca687cc3f0ae6343a079c0430a6614c405180f30069357e2ea85df048215dc7124d3183ae14b429981d11a6237c42c08dd1217e058c0ac8d1d1b16089c6a4c0950ed134c671285df0baa1e7407785770481345e1308d1384324e2a3ced4df03ae14b45678dd10f3a2c522bbc52f0a66083c0f84255a64615dc12a4d058386373a0ebc52f0a6603bc11781f51a0a075c6f14d059a0a14bc0a54d05845e14b42978d1303ae34142f9920b1711) (ReplayFast.packedGroup 6 0x1f404082b10dfa12244fe892112ae01f400d80190242055c1d484eb1396103635493f48753045c021804709a6116c6b88f491fe6105c8c142a380fa006c0408c250546255c37d8ac10562248413086fd091227f4a5f8125139619e464f83f30d36116c41a8817022e35c2158c95700fe01f403d808105b255ac37d8ac10bda1bf44fe84eb13c2053467a42a38df6309403e807b0082011c03f808105462544183891b2ad60b6437e84892662596c158840d12fa16b43009173073a0ea41c8440da6ce13ac4ee42b1860e246c3398043008e01fc04085b3141207742928a1b0d1615d49038f9522aa41448a48823081a0ac440a42a3984a596461282a3106a327a151cc2508ca19cc3dd89c3089630e466186bd0f76270c30f84b9297e0a8c48a8a0b120d0a8e15182a11185330e2b8868f0d1a24549d68906987319cc903882b0d0e1a3c98d890693871a2c2bd9206889701fc03e807b01020b64ab584650ce617b425c875710721c3c28383c7198620ac4e181dd22e607ac61c85b300d65744225860112d1270e27689c2998701fc04085710b0a077450285ad12f130964d586fd0df626644d3866f2d0e20d441787bb237a3094ab58cc30ae215ec0ee89a2998720ac276898e984b24bc481932510c52e762b8854f133d282e2a386a7287921c62f985fb10e125fe48488d905422782456c925136228d4183895c90f71eac4c448738bf6344a430c67d25f11f6e4b884cd12d916b602280470c0216b2319ca2d0ae628922d6d5d10a9a1a0c2d8439f984a20721c5d65b17390b6616c808f07160e7c2d6835722ea0e2ca5a82d9011e0e7c2d68123098213241ab849f0bb319a432d82968b5b13242d684dd09aa26ec1fe91a3234e237c34085d927e225c22ecc4a9029217e44a082c704ba4e0c15a45ad899255ac1ab89ff09a6273c2d3c3fd23010e7e16c808f099255ac4d882d9011e0e7c2b2c4d513310e7e264956b05b2023c1c58357136213748ba898e87170b6404784c92ad652cca5a838b073e136c4d884db099255ac26789ff0966055c4ae814d0aca55ac91c8a250e0a28b4302956b12ba149c26289892bbe0d1c3ed940b1105159681c817f202d158e2f686d6873f136c26c89ce87171324ab589e709ba26dcab589e724722764305869111b2264c3408939066b0b1c12e9426865f097447a429d80ae0154334865b05390c1602b80530bca176412442d980b2014c26486212a124b4a0edc2d300de1e6c1cf83048217013c2d38fcd0aca042c73c81db0bfe18040e683351f8a40347eb822710f621cc66685391ffe0dfc7fb41db8aca169c0ed85fd19860b647ff804f1f9a15940ed85fd039a3f1408585631cf10b660278fcd0aca076c2fe81cd1f8a042c73c85a7066218cc16c8fd7201a3fdc113853910e5076e0258ee30b4e22b40858e790b4e0e2c8068ccd12fe0cbc0ed438b8716042c73c85650a82150c7fb8fc50ac70d9c43082271fad076e0858e790b4e25fc1b381db1fed0e2e0858e79009e3f342d381cd066a3f148068ccd141625fc29c832f05b23fda19ac20f066a158c2d6410b80963b8c2b2805b00c2017c03693f902d2058c1c58fff20123eec7a58ff70a061054085432f86620cbc7ff83671fed330e7fb8953865e0b62456c3a11ffd15960258ee31986030c0258ee31986037c7ff80dd1cf23f5c042804f1f9a169c45681f323da15942b18fc5201a18dc1138ccd10f522b6456804b1dc6169c6bd8d79294922b60258ee319863fb406f8fff010a013c7e685a70bb606bc2d581ef0ac6403431b8ccd115a28bc16289529987012c77185a71af635e466183b1014d33363138fd69987012c771804f1f9a169c6bd8d7904765292652c20729b52b6e15091c29457181c2f99440929b17d4963481fab9e2cd2397c75b02c61d6c397815d0ab609546c0472f8eb6347c02085330a621cba3adc75b01a6156c6d1475b8ab634522bbd1a71885156e06b894d0ab603646fa857702f20e946fd45779aca0aac1d28d8702e637ea17fc52d0a5e0bfa079c52d0a5e03ca17fc6350aed0b8e06880a1278e5302076c31d24910046008951f0022207c00882e30a5a14c43ad80ed05fe5204696481981d21c6217fc01105c61d6c07686590ca21b3c6828d090a5a14c417f83891a4a348c68d86b70a0a1314559475b8a5a14cc0fb875b041608140e78dce8eb707dc29685331c22080c1f0c1cf1bb903b65158d05103200441718d091a1a03b468280d100720044296943529b238ea076c01105c634240768a2b1a0a034401c88191a1a1d6ca6c8e0481db28ac68280d10072196432886cf10320044171852d0a620f8456d8d5505fe50d41af8e3705261c8c0764adb8d6e2acc008852d0a62131417f43e19456341405786590ca21b3c40c801105c63424686875b15b61adc1f08ab295b7329471b4a2b9a0a206400882e31a123434296947d1456354456d8e0b194a50d471b4ca584163414068803900220144149872300721c4c398852d0a6614c4a2f82ff011a0d7c059800b0212073ca714adb9a0a00441718d0928fa28ac6a880d10072196432886cf1032343402386650a5e141470386b70416329468c8e3500a20a4c38987230e6234c422d8adb28be34ec03c808d2612330c2298ccd199534c62ea85dd016a35b402a9309077134663ad8010994b))) (q (q (ReplayFast.packedGroup 6 0x6c0908f4102f23d4a2b4c2c727b9159602280470c021542213c6070c55102e1608d1688134e2494e918c837300dc0dc807f00fa01ec04082d90546233c43191a1106e20bc953917924aa268ca7e81dd2792267a0dcc1b9006e01f403d8045008e01fc040899f0d06152c2a891d50553172c2e98240837306e4958428d8cee4bd20dcc2a3105e45e40dc89030aca4e9a0dcc82f22f20a8c481869503720b3437341b9806e0a8c30386ff134d00de151887f006e06e448195cf125d06e601b828d054601f403d807f01020b645ea8837105e4a9c8bc9255144a268a01bc28d10ae0a8c43f866f00fa01ec020804700fe020401b82d917aa571c41b882f254e45e4b2181b90ae2077450d87ab12f20bb48c688e883730a8c43f807f00fa01ec040803705b21a245ea88350f7620dc953828d0cde571c29288572b021ae4204840f102e0964a9f8874806f0a3442b85fb054621fc3378689045e00dc205884b11f24f8c41b8835254e1d8c3dd858b0552109c47f95ef1236181c2c281b924ee1aec14d813f2ca5109e9539317254a4c344838571275a2452154c58b0f760864344825d03864b44154940f2cba4d7a205c87f051a0a8c34488570a4a102cae788c288174684150825b2bd50a36151887f0cde1a2402385bd17aa20d43dd828d133e244c47282a108161af2146c5bd17aa20bc8de8857054621fc14695cf2c6e22f2146cbd5105e45e441a87bb250e1fbc2de82a310fe19bc0228047140a153c2a6864f0ca6172c2fe828d084e26fc45e442797aa20d43dd85bd054621fc3378689084e283c35e44278b7a2f5441a82a310fe19bc344804711f2102e3b982a104b6102c13984131c010a3634489031346233c4d385690542096cb2181d50d7a13241468459022a109c228898e940b2f5441a87bb10fe19bc15186890ae21aec2de8a05141f0a8447c4a0597aa21fc151882f22f21fbc2de88bd11d216644dfc8ed059a51123f7c8570bf621fc337934710ae17ec43f866f0db20a8c43f85bd0d1220d43f789bf133e244c18389468fdf16f43f749bf8a4e011402385710af615342fe891b134e473c47647ef906a1eec41b87fd054621fc9159255099201f4337868900361aec35c87ed0fde1164181842504fa241c090844e8b7b0a8c03e807b00fe020416c8bd5105e45e492a807f00fa01ec04082d910fe0a8c5ea882f22f2590c41a87bb0cde1a242de8a0f0ae21ae44df95c524da268a4dfc87f054601fc03e807b01020b645ea882f22f2590c5078571106a1eec4cf8a05103a48e44df4bd590ae17ec946887e8b7b01fc03e807b01020b64151887f0d12590c3728a0f134e286c2de8571247225444e3964111d9283e022804703ba286c50285fd0a99215e42b8862931357c4433485790ba0a8c43f95cf10ae0a8c43f866f0d1201f403d807f01020b644c48a0f146b181c2f69422941f0a8c43f868926ca19bc020804710be219c43c83510bfe1c141c883952662596c1e084a92c15262603f807d00f6020416c82a310fe19bc34485f9097a26249c7487f90fe26ac33c82a300fa01ec03f8081141e0b64490869524de255a507c5fb141e248415189ab0cf254aa507c5fb135619e415186d9106e20bc953917924aa287c0ee857111e21de450795c5158250e491c89ca944b07742b888630ef2233a505c043008a011c8668f6693ff23942c288ec93cf0d1c25a932e939f0a8412d827093870134983487590ea23a44ccc1c316cd262616382a2924b0a8c92a959d24724e9c47c486f878e504240ac57b140918ce29292848c3f17a42f985ed2ba228222d9c5ed0db916b692c85c72ccd112e0c481811f75105e78281851d9d0aee80893d31f5d0a8e15186f705750ea60b091a2865f4264ac18f60857726c447a82a311060cbc50a82bb13ce0ea426095b3038605244ae825d0432594495943a9838617ec4d8868100fa010c022808113fe12e436f8837254e4634437898909863db420995fb0902435215dc883038617ec3408041008e0fd425986df106e4a9c3bc886f0ae226243d5863305764eb449289cf04b61a6c5ea432f91ea220c2fd8681003a011402385490d0656b42a78a2d0c0215c42cd8989144a12f430286df106e1efc2fd8629078e1c0c4ff42bb8ae2077431942b1a59242da151c2b100fe01f403d8081054622b416c89b1146a257419788f5057620bc41c91bd0e1e0ea444187050432592c4ff965b057212e49a9440d82763dea1d4c8f5057620bc91d807f00fa01ec04082d90e0e56cc26284c11312206c4f342bba342220a158c2a3136228d4339895d02920ac43828a2d2d0e20bc8de82bb065e0ae215dc21911050ac61518a351362596c03e8081091227fc021804702c23ddc1588043008201147ba8f6b1cda089c44142b191ea011413784b921a90a8e15182b10036006415d84eb02ad0aee4d5807d00360064ab5815702420d5c20b840d0576263c22f83a8882f01f4040848522ea122215dd56b05760ea637e89988577240c03e801b0242103415d898e85630a8c30f807d0036006404082b102ae0ea409086fd09124cc4b2d84eb082e103400f8081062e1a9c9c2441786ae01f400d81210ce6010c023844f076a0f0420b890709a63e4c8a9841522d6141c26187e52c0623fa20bc307057624ca1d4c01b003257b40ab42b18546) (ReplayFast.packedGroup 6 0x2b6c4c7401b80fa006c092807f006e00740f6828d0cf6220c1fb888910f622843ed890c9113010401b88ab0fb6246a43dc879003e02042f6887b106e20bc3df923b09220d142df829b0c5a15c41e094e50771220e01b889d0fb6242243cc4b910f121ee64f8e1710f312bc4c9486ba97e1874355956f085519560bd818d1f5510ae35585ab0992006c03e8123051a010401b801d00fe0a5c035865503de187c37b881510d6202441a961d006e22c444c842b112921ae4ab892f12662146215963a8fb70b2408b8fd088ab09bc82c428d837223d437e88df0dee1154478804111da17b403e801b010252fc46a84870246117c26987db0d4e582446c92ef283e23242b8828d13fd1f6e00c803700f6031c0dc88f50dee23c402088ed00fe020447485b10af6452479c818d200d1c66b2d871880831c040dc8037003a01fc02088510df628542fe87db2ba207bc431c6550c9e0a52428c1b90df622b2020c6fb10a206e444189b103720104023884b10f5217601b8277257e482c42e485183721bec47a4815a66227f22dec2d91029159633f9398843700dc10d821910a10b662c2857514350a3602280472b1506e614682d9037217b42b285bd257221722dec03710a215960dc85ed0c0e00dc2b2888f04320b1c41e4565851a0b640dc85ed0c0e011402392570496230c36c9525106e251c3df86012a76153216cc66d0cf219dc2b2899e851b00dc1468893111e22241638037112a1f7c41791bd242e2142146c1b90bda0a8c16c828d12820b3c0dc892f0fbe20bc8bc94450e06255a16cc1b90bda24a4151c2c510d50a360dc8607054617b40228047108a21043df870d193e258c1e392f5051a18a43368b9c854706e42f68607006e5174b0b8893112a22641e387df106e1efc3148571006e135492a93ad114d06e643c85bd0bf20a8c01b8045008e0b6445e85490bfa15340dc88cf1356225443185510ae2268c8d086890c1e548416591d9120522f61518037112a218c4cf8be3125d16f615185bd10f11676308859c90f30a8c4d3486b843646222dec041008e1eac4b144558cde19ec47842d98cf6233a151c2a30e0200dc2de84550d1222c447895ef13061f7c41791bd05b2255a3edc5fd037116f602080471082465438687df0f5600dc44988c905b224a222ac0370b7a57dc91586e9114e132401b95f109ba227444c83fd08a916f601b91b5058e223a16cc2c5231d0a8e33c8879006e22ac92b895083730114023966a808700dc00e89c72666286a01bc04303720a8c16c803713110b6616c803785461a4434a8693006e1f6c2de8907121a4e3448a45bd8fb622f44dd923913e50b66472803710d60d7c02181b905b227742de83f509664e2441a863304ba254216cc5fb008606e433c82a300fa01ec03f80810c0e5484a1182d9124a0b344844925854657c40dc48e5806e1f6c02181b90546236446f941911aa4e349f688e88817096c319403791ca102c3ed81b9006e23fc381897091ff12cc33c85f925d6206a472c043006e1f6c38189d490e3201c433d20d1c2d102e02181b90cf20a8c03e807b00fe020416c840b10ce25b448484bd1225219e26d82a28817010c151840b09b62772205c07f00fa01ec04082d90546136c02380370a9221c402181b90cf20a8c4b6890910ce12f420589388fb70a8c3ed84cd11fd1f6e3ed82a3008606e43718041008e23943d589dd28324ea44e386950d22246c91c918a91cb1f6c15181b9006e23fca0c93a926ce2394348897d24d625e247fc7db008600dc38089dc90d71c0401b47db854606e464f882f22f2517441b87bf0bda181c278804310d624942b88629078e1f6c4b49255246625e491c88fe924b21ac15181b9193e20bc8bc945d0086135492a88e5275a27649b3897891cb010c0dc89b726ce25a2435c34d0082011c43583910ba606e41518c9f105e45e430384b90cf2135448992550dd60b1c47c952d129521ae15181b9193e20bc8bc945d106e1efc2f68607078258842b884d50dd60b1c02182a3126624e49d6885f89b65702021c1b90cf20a8c47280431c2e20bc8bc91bd117a21ac42f95fb28ba1fbc499486b837219e415188e50086385c4179179237a22f442f945d0c0e135437582c712522494499485f91be21acb1b894080870a8c0dc84bd00864ad442f858b1191010e0dc8043082a12e4254807d0082011c0408351072e0e5430095fb07b2120446f886b13da070c50549138c0e0b349b648ff921a0f1c47f48e5806e1c0445e81b90cf20a8c4fc88ed10f2254425c825d0bf60864163938a917b1c0c01b484b85da12f420445bd806e1c04504897d0d061592021c0370e06010c0dc82a30b7a212c42e887f907e21d63f7882e90970a8c01b81b90cf217ec36c882f22f2212c46184d5274e070c92a88f9128e215ea7e814a90970a8c3f7d1bd22f21354b1145bd83720a8c4a0886b11be162e16393fe8ad33d8c7c885051f25010e2de8043098256ca021c58b0992011402080431cd2011c7b381b9006e0a8c03d80810fde12e47b6870109864ddc1f787571ed220bc1b3917912fa15a449447ef837219e4151894110d6237c163825d28de485a2dec58b008e010c0228f67037201f4040849b093a3db425e84b9081e3dac8d284812bf625c22c5c04500863dbc022804300fe01f403d808105b2)) (q (ReplayFast.packedGroup 6 0x24c21b7c039007a00fc2fc86dd106e1ebc3b183730b8e08b4434836f10ed24be10c892f0db924c633d893092733ae474d85571d890dbe01c803f06dd1f0601e803b0f8124bea91822c854b00e401f84b1068e17bc152892e9267137408b91d31265044e9b7950a81eb03d4089493389ba472a498c03d007658f2023c03f0076596c023436f878e0dba497c3f52b1d24a613a92af04591f063dc87732b1e192c13a43198cf212cc1fa958f0f821ebc01c803f0bf24f1200cc01906311fee00c87fa924b0064994492180322e2a48dc01917ad245600c95e0921b006490f42678032099a484c0192189241e00c9584920700648e648fd8032579a47cc0192a6d23d600c912c8943006425048f1803254ca476c019288d23a600c92d891cb006496d48df80324b5a46cc0192459203e00c9218885300644074035803200d2047c019011d04ce09984289173183c45c48d586ce39da295c5f30ce24dac29586d6919f199432d86610ca647c2464d5f92d0d230e33e959a81db0144076407d81a201f245ec67727d506ee2dd81ba91731a4c53c48b58cf635ca458c33f1a1d22b62998d109157139c5f2441f8cfa107a3d8c5f50f61229e3378ae88f2f13443cb4037825a00da452c31b299501ee1ac807a914307e4a6e43ff87fe2f4a21ec4eb0879042e026810a913b19e47fd47478d221d1a44cc67922f522563568c9c911f596cb24488787e64dfa2e2c67f0b89220e33f963890cb19eca8d4811807e52ba3f4cb7f00211e5e25c935c806f039c084400f86ce1e5c39180b30006003c01b40ed81b203b225bc36704351256386919504ba20242dd82b2804b014c02c83b70992220c443802509de0d5c1dc950b0c26186424a89fb115e27243a982cf259a210c42087b90e1a12dc3f4867913511fa697a8981071a0b8441389a8896f12e44d44495910e009402c8053076e13bc1ab83b90c32542c24a84b7137a22944fb854b25c512de02c8053076e221c24a84b7099249542a5c8410e1a5a1a25bc887004a016402983b709de0d5c1dc8619138a5174420870d193e269224ac4950cf2267224ac05900a60edc44386390992201c420870d193e19ec4694025804a1fa44438495234e25bc4ca84b700ea008c010805300aa01e40ab893d058e152c24489e32cb6413479a81812005152e8d3899512de1a8c33c91dd13b61864ad04495804a1fa424a84ad0956259a24ac7e9004a221c0298059076e132424a834711fe24c40a6919124b11256495814d2c02464424a854a804b1fa4443897500a6016401283052a15009600c91a713ae015c0118021004a229440889f70c3250945de48118d2248744ce47e9911e0164029834d07721864301950b249e469c44383b709921fa44ef88af0ea60b3c96688412442465440889548fd31fa442292550dd60b3c45447e9912a1fa44ed89a507ea58044a747e9a4aa21043868c9f112e0b3c44b87bf0ece016443285f104961fa488385570c5522564eb88a513ee0b3c9668841244246544088944911f469c447889393ae12cc4ce488fa34e222e25784b91329221e5018887111312e44da488791121884309888b146222e4443824b20e9222e51888b900a60154443824b1f6122260298059076e13241dc834d06ae26344f588ff1369220e2e585d1077121ee0bd818d1f690ba620a80e7025a0ba243cce9321520d9c84c486b859a0b1c47e485d827a04ec35e48159ce60da47f847db80b201541fe95048ef705ec0bb8ee28d3f015c02a806a8c5f13fc855461f87b24c141db928f06f516fe40d93fb0f3116f664f920d28b916de1d995a28a9f00648f9923e8a970b1c321864b274a1ba2215c323007e036409d8712884300e4065870a88371a243488ce485b319bc33c8c8c851b19bc11ac67b246d086e06894c0837317c410b824b0451049665085f7024a1de43d188351011049665085f71366202407bc21904ba070c33f85f7106e20d441792a70ec61dcc8de918d04525974a27827505720c9c10381371031020606780d31cc901feb2d933d08b6305203ec0f7291501ee10f80c50159011e210863d083501163c792710fba20ec24b85b90db9010e30d94fd2a9a52b42a540418cf212cc975954a806f00fc1b383232659007e783823520d5006e33d8e1680330a3402081b9003228b4a7a81b9006e006445a895d051a20bc8de963e803300dc00c801b0dee22c200dc01900360a3437b85ed2c3a255a00ec5ed2c39006630e801d003617b41468675003200dc00f8043111e086ca9740438bda007c125885c803f00dc445961d11f1006e00d80410dee2b0401b88ab051a21ac48d825b05421a3c4a8918f0b6e1e2c3bd8042803b1aacab794bf0855006e020803711560b0c4a840198dfa011402380190c9e1a7c040804100fe1a9c2d8854f003e52fc18b861f10d60a3433d861d003613ac93a835709520ed436f83c1106e20d43df87bb003a2b0448d8a0905b2547200ec0370c5a18bc30485bd1161006e0208815051a19ec01b8879003622744ee897f13c2242499389d880372054146867b00821b7c41a882f2476006c56089c714120b64a0f401b851a19ec020801b053616f411289211396287c12d95ba803700dc2df860924b6226200cc61d003200dc03d80c726e21324b04956f10d652fc14686f70036272c48389bb136e) (q (ReplayFast.packedGroup 6 0x2a6a68dc203041642f268ccf550c4e3d9268bcf730c4e3dfa689d06d0c4e4212210c20304de2f5a134c26902ad030606084209a2309bc7d34d0f9d0e3a02686cf1702ee3b52684c4fd0a0a444a682c03b29051036502840c9a073e7c0bb903699f73e040bb8f468e5704dc09a812d1f5910ae0ba817b08563f622c4c5910b1215fc68140c18e560302225c449089605ec0bb8ecc99ef33dc06880d91d4533de74280d520e1333646c91be819b033477a80cb1d09330e77f887b211532860ba81791e29327609d812f1e852ade55b95dd22212ade2828501221912de55b84b71d8d30e677a8fab031e41da066c0d1019a397a2afc5ed0cde157a617c4af0a153096b0a83ee97cb173c2f0839297c7081c5ebc13729620aba5eacf5d1e9a05c47c04bd3a72209425dec0cf1dfd2e7618e915e971705d47ce4b7fa01605dc8a64b119cea3f044ae8f9c95ab2b54281850522d92b568b4850122c902de11380b6957b012c76d4abb819e034c72e411981ce0462099c04d02652ade0ba817b1e8922ae0bb8ee4903305d40bd8fee8f3f1d241ea44b782ee3b2a199c0e107dd086e2ff8e4882cb1a0c8d84009826a028440c873500121e7c177415b956e12dc0b284fd15aa354c0ad81731b25059625b8ab7155a1b4c2788e451ab6036428285031c9e3954199814502b62af40b294871b36131c2408d2b0d9a0d7c2218e5b1c1e086c085813b14f21c8a25bcab7096e383c27e8e08896f2c4455d8b11156e04d401d8aad09e2391406c85050a06393c72a833302d205846958d9b096e1c8c23f84810d9a050c72d810b14f112de25b88ab242638c2588cab7155a2c4472285050a06393c72a84431af605840b68d9a962313ec27e8e3f088605e46b74ab79b8a36dc27a8dc1156e2ab436986d11362110c6b1818502c2360a574c6cd2a252b6e0a1848695ab13f427b8e42957b00ec01c8d5b02ca34aa55dc6d309e21b444dd4ab98da21b4c2774ab79b8a13e46dd4aad8bae17841da4aa580a2013c8334a9b95362a9410481fb21c92a9654d90d903fe43f254dc1fd0416081c86e442b809639c47f18fef1fce024c10594c3250610aa05fc0bf0179111e22388ce952304ecb064a858286248253cc20b2b5529de10194cc949f43ec8958627226524ce3498932945b423479081751fd1112e7cd901102ea3baa224c449030e05c40c18ece88930aec0b7816d1dad105e009844b02da05cc77140138026112c20b40139dce3e5c0c7901880174a6c209800b00261122512cf0b1e22089c731400f8646003a159c2190bf62c441594a1f8af6506a50dc3f709b2124a41ec219107928562fd91ac941f4dd491847fb80a61fea505c1ab03952826105803b026e0a4a502c139027a04fc7ab49ff8052031a4fec0a3015209121e7c03b079d27e62b682a11581112e0b7844a93e7292c1258ac893db116ca2e84d1236d09a6015826893c306c40f849dda12a0dac74749d9a0663d44137902093ab09741308b3093972c7c1308b32937726c44dd8cbf09b233724a9c34d0c320ee2134c02904d10c064a9960f0601271e8db93dc835b06b40e843e587ca0f7c04749bf8cfa1a045c149bb89b657fa4dbc20b027633ec15749b38cfa14f2092cb61152a049460549b189aa134c2678cb485970f1c61e42bd859630ac5ec82bd16250b2e4d88ae505962e624d8c2c505822b524d5d4ad0481269e42e814a934741ec82d826f1eb1267e7d181751de1264e04680890901263e7c4826f2239165e29c83270b2d262659c825b172d260e5d1825b168525fe1618ace8dab16e431e86d5092125f634984dd0dd11f9e33d92a08e5b13549ee450f94ee1cb455d8a910a1e293c4be8abd0d1219e436d882f22f246f416391928e5b1c0c3f3450f8a1e2a942598a908a1f12a43f3897d157a25fc54294050a1e2a6c34982c70e5a1ba24bfc4bd1521143e264897d157a143c26e8a9a8fcf29dc556897d157a1354163872d27864f7455d870115711cb64208495149d07e616384d5029a1f9a0e3c4b91225067e0cf81f9038e1cb405a497d92fa1bf4556497d92fe1bec37b8abb0cde25f49cb88350f761f2455c845f10561bd42b88ab70a521a9c18193f32c122a924bfd4bf153520c610392928a17142c41886dc92fb12e454849798ae61de24b8c673235d25b64c68a31078e280a35ec2a10d1e1af247cc4e111f1092605182489067022c419486790ce51724b4d5a1144118ce12e863292c71ac4357882492bb089ca45495781d2524a2f7c5ef0f7e55a42e448ab81aa530242ec3fd2346139c43b88aa87a7036435e86b910ba0f4a224d4c306ce11224a8c057035212824a7c52d0d0619aa4a5c4cd12961ba437587dd2771251e2b889469297211c41c84cd095e4ed24a3cb3f14f61de4617493192622baa4a0cc3116821de453e4931973e48e4609492f827e5282496c34719ee12d4a104915841a565a04fc09f01790ef619f83ee86b31abc30c95a1284a0c549d681e9041e21dc33088e906b24d8c1df833f01be029404780a7077a4b2c30094ce90ef4eb4a12820f03d20c5435786192b42245422695b7023e050c46c87fb077d21a630e85aa90b7092caa74853870202e448647c18d8603d23bbc7c110a61ddc42d47c1807200f42fd87c1125e23023e0c67b271220d43b987c1126224b23bbc67b0eee) (ReplayFast.packedGroup 6 0x4724335844104ee22b40d8865501c25144199808f2b26074410946559aa62a6c35980cd0caa36a43bb873d21023d848508dd1216d1cf60be817f1e4519567368af9160a0b0c1678c210966302a2e7cabb057609a47368621287609142f1921a84d336a4aae817f02f23faa128c4cd04a107be21f81ef02ba0aea128c69126c907be1d1843f08fa2ba49d686f7234e1a8c23d862304a238b41f780850576161c0ac802b1ae628940f881ef052e27f41334251887e469c1ee825102b20aea128c35f019a10fc21d86c908fa2ba4351847b0d66188c211872b0576161c0158d731ba607dc512820d1b1e0bf451995930b9e50ec8f7826904a639b413b82510496143c32a873d05612896364843f0d4601ac11f82691cda35dc6e0889382ee387a32acabd1c9e12dc32a817501ce224c78e46559ce23f94a358fee8b0f581432a8ed302ee3bd2128cd8f0e562af406682510e7a41e46b185871c92063472e82271de5161e2c3850e8e7b2af40bd81771db634347728321252909463958abd019a1cf41288e451c9d094639e8d8f157a12dc128876b02ea039c512889391263c9a3b5d67f1ce11cf685f820121950946128876b0f021cf41568fd884d305ac8f7825304d139b639c824b15f136a679d90b48e7736a46b14119807647dc156877d0e76046480083211ff139ae21f83a504a9246e23e891a9cd30e9c3fd94a9014e38cc6ea48ab9ac620644554b05960a441248dc055239210e448d4b05aace41ba57ccb0515f212bc57b41e183c20902732c5d70bc20efa731c05103b5173e2e785e10729397ea8f8dec91270c84983488b9116224a692d167222a189c8b84d1f9a3e3492504d1371f02445c50491429cb752fc3834d119a223cfa72ac15d1849393e74480151025392673782271f4d3916744822720b5390e13f827d1f952c1625c84b31609161e1288587262138fe79683211e5138d6b1989068b2b0cac2ca453da3ca14f21b4c36922ce3b0c1b391569b9b345c6e64e33847647a24eed1412b6a441243cc9dd10f138ae715904686d30da475983651d790da61b4836b22a1389685c90770c4e42aa4eece2513b938c6133953c9c5f403c80d86272025344e68980d901ae443a689d07701b642aa666cd1320f9090e2f6944083631884a848ccd0362090a716c073294e0092715d02d0c4e41526e4c6c90e0d36de68c92b71a2536966db8da50c4e3722714d09d20fa346485683211c4f00ec95b4ca18bd617c42874c39868250bc2d44abb994230e2066cabb01993286650955b1fad38961b483651d15385650585e69c27131423f4e0f893a551a704c3cb2bb106be0d781ec97170d34a8545938cf2164a16ac6510cce1994472425584aa0b5255dc0d7157506060c08e0902de2e2a704ceed02da3b72702c975096a275a243c07900ea121a701c33d07dd06067da8eff0302404a2d0c5a1011d38066988d4e9bff3ee40c68f029bbb377481e816d1fdd353e6a78d69a1163ed40c190129a9f353c6fe86271ad2060c80d4dfda0de060c8074dfb86ae0d342634df3aa3e0e321a9c397005a0d4c9b44df186a602b262fc57b18bd0e362e685dd071937b62e685dd0729040e33386650205379e37b86fd08fd03c607894f69b1336248a74abd809a2af269bc33929ad02360468d369bcb01440268fb29adb014402790f0810f021c04184849a6f02242424d319ada34dc69842dd86720b7417e4de39cd63a641378e9e9a6334c40bc816d205d28ce51983969a4b346c69290bb040a43f269ecd3d215110de04684369bc33ee48478183202d37760b881771f49327613f91f68e5732743954b1196223ed26eac213048206ae0d581d08a1b1a7c286808e9ba752d4a598156931f263c8654dd186424ada68bc1351a2d350e6a181710b01345e09d8d169b9b04d409d8f7888ab3d5422a906c9347268c961819325523bca6c9d0ff20e205c48144d5380a2013c0258f0c805700ac6a94cf799ee364a6e5c17702ea3c7a55ec05115791cae3958f3f02623d5a6ddc277286e0a126d8cdb102e205b47e84db1a04e05dc7cc4dad80a201347fc4da990323cf26d1c17f02f23fba6d0c8d90769203e6d0880e9a37349468d4da1825e04ec7e786271fc103060608ea099ef035c67b4d9399ee036c0698e8e9b1f00ec01e80391cd136260bb900c9b0f05dc7c34d7ba0de41dc0c88faa9ae700b4ab14d7182ee40226b6cd6d02da05cc8064d6d9f4a05e482b4d378c4e34da519c33d18490bee51982fb0a1d35a684986272115358e7838d631f79359680081772285358e0c690929ac33cfc7ac818d1d91357e0bb8fda850b0a1488b8fe70506439a142c2851fb609f47e3428584fe0a1486f4d5b84fe0a14871444b84fe0a1483142bb88960aea6a9c02f02ad203e097813b1fb5040e081880e816b14c495640a1814202d47ce4d379a6e05b40b98ffe9a9f3eac3138fbc9a7b41d431390b69a7705f4766487b9dba21ec7f34d37a09205e47ce44499ff205b481f42bb85761124773818d1f2d346668c8f5c9a6709f47d44d319f3205cc7eb4d2b82da05dc0bc903a8edb035c3b64c9d826a32725dec0db177934961048201040e347c86140c19d6a189c75840938096024c01c871701821c8c12580b09a37347c68d4d23863a4292055c0ab006906b60d681d10a6619aa68fc1f72862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45824acd0af216a13e4854462f92b218ba2cbc2050b2d246e8b3850522d518be48d862f2161256627984f709ea429a48dc5010a06458a484cf87223609bc864487f9e0a06347dd486589fa140c8a542d5858e0b52407c6012a8503e671f832706363cc205fc0e1017d02ae0158d7301f202aa3c0c5fb0f011f561a0833d0c6d1e0610c87108dab1b546f047778eee05dc0ba8f228eef3fac0bd8ee08dab1b540bb816d20711b567d081711fd5162e6c38f4a88fb184c1df447b81ae0344752444980220c9c18d8e3a88830d9c171443b8586219221ac6890cea4c64150931487bb26744f882ed12e90ea662183999aea365c0b68dbe870f014c02c83b6870707a401a43798dba1b5436d43558cf62d621a7c691263e495218ec60b2cf5005637b80148527098412e8b2484a317cc287401580021b343808251063a0d3c00a825180020a4c128834f984e2ddc64a83338b162ac2128c0010526094443f8b5d152619ec12e91a10bf6086450a92a1105e1c4457d8bb722f205240ee876f0ea6593492a425184a2301a16ac2cf15d50946afd93ad183a09443a94015800200546258c07097621d497e4015800220fc41787ef17ee005460e84cd11fd0a4e14981490ede0b5207bc83701ee33c200ac015234d0c7600a91a700020b5217fc1c3237a4aca17ec2c718390b566758c3d029a0a4e67e8b8d187a32ac561821904ba12e4b3893cc848f17b415141ef8bda1f520d6c5ed048e16ca0c4c3a5057503060c48ef881430c9c1909134800302840b0800103de188c328852f0b9a0284a8f82d51936156ca428011007e19642ee86650cce197c2968293087e10ec6b5880f02d2347c0d687170e4637746d880c10c4e2c4216ac6cd18710a4ea808213acc6131a0f7c0a102c2084c00080a12a3e0aec02983a503dd084e000866705fe188c19e80a10732547c32c85d50cca14b42998651087e059c379950101de074417d83871a86135426d8b6e83df196433286670ca2540426386590bba199432f85cd08ae059c0b4966307420b520edd3350db9000631180011cb506c618a895282332acc13d8c44816f448c7c5826f21a102b646c957881231e941844013882e004c4cf81791a7500063668001036100561d484c6800302840b080010666000405080ad02d233dc0b081670d9211f435186b30952046402a843908864724a6984410cd609dc54d87770526131c04880b71c5e38945528db70316005205bca9b1a2e076c6b680b70e86066c27e83cb23ee293a0edc627065640948fb8051009e436a05bc7810e2e0ab418e912681232a6c23e91c904ee110c67b86b31b26076c1af844308721a8c6e6821303de1c8c04894c1016e06b480e4293ac4e2422048c44308720d7c1a780b30122246a0f7ca0903de05c482542139cf605c475441ef94120a4c0bf915a83b72a9471441198002028405681611c01000605080ad02c210fc0008da5042603066d88ddd02da05dc3139034800302840b3843f087602b40b48cf702c21b2421181ef234610fc395843b086a33dc23e86a308f61acc05084a90846131c1af87771a9e36c46ee82090c4e36b408c844904ee0c8414981db000202d439180b305fa03020f7c72b0d6652b40f742139afe35bc3138d6683df353c6d88ddd0c4e0a1408c40ad81420584311847b07321b2423e91a3098e0e0c1bc837d07ba46c41aa80ad0ff60e941d381ef042602942f38333866637146c1818b1b5502b615d843f08863994a8480ad1235224e1258a7e8e77099c14b442ba09205c48a040a1814206c63118e5a814306c436686f7004a02846648df3041b249462140a1a34e06c437b80250d921b3423e86a308f6028469e89591c5605746b9820d05f210ac21f84432baa0eda215cd3d0856224c12995c90e76161c3138f329127224c6bb40a1a75a310c9fb8739041a02ec0ae8163011e07dc050843f08865232050c72b1a9e36c46ee8d31049e15f4313843b17aa36b401d92930e261cc425c80a092b305cc0b8816d1a4a10fc7f5400f81aa003a464c6071191241e3348294918712d446146558982195244ac8771129103609a840c816f034c05b44178292105a47ec13714ed23d64ea898290b712bc0fc46bf8be2216a052c0a51c6519ce06b8bbc883b0cdca73434f869e58ba1ffc61308390d561aa83fe8a9f1a7c2a742378c1208da01ec6730d7d001e01e8006821b00ec086438b8ce60e2a2d6c4cf0b590cd633d8334915b18144ac47a78da6241a39ec6d311f9195636988f4823336b46b28cfb041204642e7cd5f222d14f61958d2286a705dc7e9420d97ca0d4c07a956102d506c623d81b1234e14b429783c108fa2ba437b80ef0c0e083462193f71cbe328439c815d1cd60e1c26d84d519aa2dbc33f8573038614f21c3ce211b3205c46e1420d802200fc72b8dbf1bf2383470e820902760c9c106855b0742398c71c420d82f634fa0f7c20d03a23754a4d41b1a34e11f4311842315d21b240d880df074a0e84701835f03de47ecaea816b28a20e1c04d95931cd20ccc6d98daf1a8e1e9c20a8dc086670ccc0b9817f1b190cce71181711b3507be8d3847d0362188c06f8e0307420e943648ae90d46115c330840101ea57240b59451070e026cac98e68836311f457486f70d92469c351847b0c4607bc2e780550872110c73280f529a6) (ReplayFast.packedGroup 6 0x34ec4588085067e30940b18d3b07520af445843a988ea0024381801105c20e341d4816a88eb1c0c004945700220b841c692530d66058c523437583fa07ec6f7400982ce0022171cd45146e369c2108d9e821b36e46a28d81146e0432004c7831a761c0c008800911620dd40fb82110eb60af41718db91a8a360451b944b064a0436468810c85c734ec297852d0af226741af88b1042207dc03b86b3002200fc23a82e3074a0e7446f8d391b36039438987150e621e146a18109055e352a23ac4fb02e6365215ecd3b0cce083c38185d50bbe1bdc12093fd0579002669d816928c600221c8c1711b2100263c180111a5e1cdc1c88d15001236d451b800e8013004417080091aa236446c58d8506ce528c6fa87350e4a25721c8cd2f00220b842ee85cd07223704381852d08ea266c43689ef12e6212c47040098e6e370435980111aa236446c580090826382ca51865d11f9095612a84d5074a358a6ccc05500a609521d4d25323f60ea26c5cdd90a0a375a6acce570a023942694c6590cca199c32884c709d65402171c0111ab239346cc8d2908260b8a15ec2bd1b1536ce20784151aa9291e6218a468427004417085dd0b9a084a68ad4971a2934be2ad8d2f1b692706008852d12d6264417689c09b37366c00847d1802200fc3899293250636d46c094d11a2911d663986b3002200fc92492930fa236e451b84748e6f36cc39b82011b9d1e0e6db87831b7134e6028804b1a7137060088323064a38f2639d49118e5002e35980111c9639046ab800b1a4d28de00882e1146d362e35980111c323534a3d8d8a8e97004401f87150f0a0abc6f7874b23cd0e167298e4109fa36fa1bac38506e936de09f813d1b4d36ce39b8dee822718840894db180f201cc1f74daf8cde59b269acab304f634d26d5c5571389001e11380069b4b596c6a349f1956627c42ba89f6887f17542e6843e8fab01e403b85ae8f3f1e7c3be4131827604c221fc43f0fa904c6098813f1f6d2b6e6d88dfd1f551f563ea8ada9b4341ec141906490333c9c40c90929b370c6c1928e36973b0cac1948b9c800300046f341d39416483c0e9473b8d621cea449c89315dd08e630782389b2f431c88182271d59356e6ad8e431fb90ac682f82b10a1d2c960fd820721c1291e0088d571b2e51ec7254997956609ec4cb899b1b2528465928b72940b13e483945a180a2012c6cd8f2f1e163ca45088f3087a30f4419485a0881b10345028da0948b291c5258a55060e29126d0d07f026e04ec7af45a186460cac8aa43598a5e0d622cfc59f0b4134ce6998fac9a1f343c7334d9b80a2012c78c4d93865247d26c6d24b0422180470a4d87838617dc1164d83994211fc8a34b2b96b6052c1838b2a964b2d5c59c830716491af622f86bc8c2b141c35c83c10ae218520d6c24b035935fe22f86f49af319d435e48058c1e085c4024a9b95362a5223ec05300b211f26bbc1b725c91a6e34d840a87070f946d0430d8d5e56f41868311070518ee5dd8c79060e32ca217cced060e2f3a115c5f10496085c115434f8a4e0d3a180c63b085d0b6e16d83008c9319bc35c46478cf219bc6044433a2e610cc9de442f8c8e1904324842f092d35be34495f6980719e433b8c028f8b1f143144433822a10ca1aec5850ef10c161ae835b060a00d26b6d2b10db217ec2874d698af6157a3f6c5ed0cde181cb439423106e20d43fe87bb0af61fb421286b8994719ecb0f43558cf20d525e9c20717a52bf657e8ca32121359e681901103223e5a6b1cd9902da35e26afcb37029a2d8a6a9c69f0e75353e8228171227933fe0808e0e98af33fc62b4d479812117c5fe4cf199e235a262bcc4108ca315a650cca108ca116c5b54ca196aa117c5af41839942405484681831f6d34ee32886590d9d326e64d8d3b211934f619b935a9a77326c80a81871e0134c68588171228d349604d948f03ca00d2691c21f1be12bf66518afc957712e425d896694ef29dc8a2474f95761d3a68bc905022e2642614cd1702e230a268bd03b02f63bc2651cca31a563e8c0bf8f9a9a0706140c58fae99ff117c22d8c4c99e333c40b8816d1fcd33c681a81771f39328e0b8816d1fd932869138d029937326c81b816f1e41326e0b8817b1ddd26267928fed02ea42423b6c2070ed90a4e1498988992b0b0c5894c458eee37fcaf14c398cde54aa5f2ce1b219e30aa5e2c5f30cee33fa5ded435008620925dbc67b04ba1c42588c88f19192bf680c81831f75198e32b8663052d091610e8621048928967418a251d2d267e33c833089e713cc4cf4ab7956e4f8483884ff20e52bee53582bf14fd2ac655893730ad92be62bd814a95eb19ec33c8b6093fb0b54a5d49d593fa275427f850121152ba619091588133026404b85c895ab3aec74885031d7d2af656a90ad216e13fc8594abb82ee05ec76f4ab1859a15b2552d0b102ee401254dc24b15fd13ce54d84fb09e6423a54dd14509ee423253bcf3502f642ba527c4d509a6305c6428a33978a0c1c6694a258aae3a32504ca0908ca116c5804a0995fa117c57a43318d121194b0542df866e0cc416f42518bf609424fec9d5227a140c84649d5a28a44fc282908e923719bc9d8462f8c5e246a4cfd091228e14048a5499da6ae0ef24c1cca3190a117c22d8cac92b3465438682b29237256448d84fb09fa)) (q (ReplayFast.packedGroup 6 0x515c08c8dc10a5e14b42988dbf1c9639042ad813d01d6531c92184231bd60dd44cb40eb801600440258009156609ec6df8e4b027a38e4075846f0f9a1e94a5e40eb80960024559827b001600442968c9105ca36fc725813d1c7236f41b38d270ce21e74155925325da321a025c0ef009603ac2ea80590bba014c28983be81d700243ea805900aa13c43a6810d02660fa407589c1198212f40118021001214b447889ad0aea2682099c10d00121f5402c805700aa004432c85d503a2377c09982af1246103c6f48968826711243978011007e39446be81331c7504363a680090faa016402b8055001614bc72b8deb1c721e746d540ef9426012a075c05900aa00243ea874d1382330402b852f130a25ec042845d1bd1012e025851f0096002c00882e10baa17341c680eb0a7603bca2d83ed057a04340a08dc6821b002c00882e1071a17542e6810d028318dc109410d9cb205e46be40efa8fe145402540eb8016012c6df85151ca651fc1f681791ae9012e382804a810b0024296852f28ed012e00584f10012004432c85dd0cca14b429785a9010a03bc0868517093e0b8c07583a1084611441ec814104260f946e38e5103ee156c192840f027a012a171c10d0a2e03bc005801105c217348f585dd0cca002c24f80090a5e14b42d480110426394420782fa821b03bc004852f0a5a16a400584f100220b841c69485021a0c0c15e82131b8e3944723855b081e0d946238c4918962594626866f0d1618142ac87f90ffa1f5c41495391522563215ec00b0cca4692086c00b00220b841c680ef001214bc29685a909e224940868213801214b415787e9097a12cc62e410d80220b84a428dc71ca2391c71d855b081e0d9416982ef0eaa1ecc1e840ef801636fc07785171ca604341d0817d1a7d04360058e53001214bc29685a91cae392c32c8665089a38e42128b8481df002c004852f0a5a16a472b86fd01de36fc725813d00220c9404284f105c20e3429087e9099247ec6ba810d009a0c0c15e858903fe1584680410d80160024297852d0b52395c32c866508a61e746414085801214bc29685a909e200446398213021a02141578e5105c6145c72c831b1c760bec169842506be50ca18dc3a102fa350217dce590bba1994005849f1ca219642268e3b084a310425a8c7885c70024297852d0b52002c1098085055e0044170838d0a42391c2648365188e31346258a2b0a45084e004852f0a5a16a400580111c96395c6ab8413055d002e00581611b3107463a680090faa016402a852d0a5e27245068a1d07f63302005c5dd001619948c081d105c6084ca0084c68427002432c85d50de61c1a0e8c00901e6002c17185dd0cca4604109400b82ce0744171800b02d2058400486590baa1994333865f0b9a194417d8637087e0e9447242fb80121c1c17d94bf1c250bee00485d508fe505c26341d185c600240058341240616ba086ca37055e371a005c2e300220b842968533021a05a40b0875b06360e746cd81d11a3e0bec005835f07225004299852d03a200246a1817116fa36721c8c01105c2353468e858128f218c2005cd1f1b3631cc25483910df603bc00580091a8605c41638be71681002e00882e11a9a1604a3c800b1a090e460048d290e0d0c6e00486590baa173431b82132c121c1a086c2e3001203cc6e08213093605a4a318cf718e61cdc086831b0722525218dc009267a266c3e842e38a3a146c0b3816118e605a46e084f100220b8429685331a5e074429d87050e6e0bec15e82e30336000c5118c7f0e824a0c05980b1044e1632086d44b02190b8e00882af1c8e357469684411b390abe004852d0a5e089415742bd802200fc2ad9292855f0024296852f08c5012e008803f1ca2350402591f484ab381494884bb12dd04d63808db08267103c09940859b660042005c52d0a5e239c9ec88ea8013021400480150e06002c19e814509010216004808500160cf43818015258212040a1813500220b846f6815d192e040a09ac009002a1c0c04292c1041a002c042852f0a62002400a95d70d66004401f8dbf1c7237e42ad80510636383409d929504ee24646ba817902ea394c1d28d3e8017002c042870300120044170838d002a4b04106400b8016004469780850a5e14c400480152bae1acc01f852d0a6636fc71c8cc91cae0144706813b0b2e07446ed408582ce021200ac4770029021600481350a3200546f381690eb605842978531001204d428c80152bae1b34224833d002200fc170852d0a6603bc68f81d105f6021424081431ad60954949413580220b842ee85cd2cc605a40b08d2f001614bc29880090a360054aeb852d0a66347c0e882fb026a014471d8d21197a25da09ac08500220b84a4286b3007e1c543c28d43055e1d2c7038def0c4e3842042c1350276352a005c6cd0013002c0ac80088017002c0048d3b0e06004417085cd02c20214a2b400b80121c0c0b08d3b00220b842e6800b010b22c42bc833f010a3952005c01105c214b46e0838d02ba0f74106800a80131c0c69d8009075222c42bc801105c21734042833f184a0af40b18d3b075222c410886b308ea0b8c69d88b104221acc00885011aaa382c6ec8df7082a09bc5f144759a760ea4458821100121acc0088e4b1c1a376c6ab841308410af600882e1001217341d487030af2) (ReplayFast.packedGroup 6 0x4f0c9ed920684c71f7438787cb24ba4e74284421b86fe0ddc17741fd8cde5072099c21b09b61374658410d95fa04cc08641f791b20c3c01a40ad8802079c05641ef8e0a00f20e5c2c71291061618a936323760edc2e88083014d00f637e803d0982131425481850a2214740e58c61191617e433c8703158207bc26e8cb1183a07dc16381a50dae338a0e5c185007a147428884c10e0612a416c8e17105e45e441a87bb106e1ff4303891324d2072c0fe82c7183e303435881a5029615ec1578669283507f670b882f22f249a4a2285631966069467241cb979a58c45cb4185807a130426284a918ca323c4f289e919d63084288851d0e0610bc6768277030a32d435881cb034a339a0e5c7df106a1eec41b87fd0cf217e429386050d1615ec45386f5115a5634a0d81fd08d211ac1e483f1194652820c2c2770fbe20bc8de88350f761ee41cf91b9101615c42c8857b19ce077458482c30876098c362403d898a12a401e818503960fd426d9601230e07ee3818bf883970e340c2c3910e06136c0759211180e2b0416393c2807b147428884c1098a13c4254870327be072c1fa803d130e31d45fd8c770bda385c0a68041106e20d441787bf247607ecaa58a1b18e20d149b18c58807b12a49ef92f3106a4a1c47f8c6f06320d1c1fa814d030a062c26c895f187a30fc60b8b4307322e8c01e814b034b18649b1940d062a476c20088d8807b4bcc41a87bb0f7220dc3df882f0bf215ec45386f52742563445688032ab200f40d281fd08d20f24118931283974f7c6278c0b195626bc656814d125a0fc49f28c850396503465343998d1e4eda1c8cc4b17d605340df438d89b623fa020c14d0cf2097436f8041105e171c9be41ad8c1206b21c4c4db27250e162b8857b2c9d095e5f58bf908ba2fb20e9c20704ae0ab2004c00903a50dd60048d8c86cf002492840ab801202aa05fc009017d0d6e00494b8813f002404f40f5801203d2192c0090f810c6e00485b6861300242a742fd80124722129c00904a50bee00494a881f7002407d40fd801203f2053c009014d0bce00491f285df00242f342e5801219aa171c5ed2c410b762fd880484f318ec60641fb8f7617b433c86052ab2229c37a958d0af64e840fd804f08d218a413c82dc83ef07dc56042dd81b624ba15ed20d27b90abeab988a685570b24acc403383223eb2016c02d00660d6c214421b99d61364668421386ae55e2106c2cd285107fe0bd8fd883ef33ac5e595cf1839073e37a8425039d072e3378e17106a1eec41b87bf0bda1bd445388ad2ab2563402781fb0792072a0f7c2fd1235074626d80ea839f1a2c0d541cb827e364a0dfc4db03dd06ae302964482e705ccaaf817d02f23b7a0b9c91d216105068bc9268821b2bf40868d671a563e6a09ec58b1ec504ce0bf8d6681830304099818b02fe064c7734133818230a480c81871e090306099813d0182404209ec17302fa3baa099cc29212104be34f873a8233014c692410f89e2260a056c387015904360b98d028207134c89840f38cb6241a077c65305b903ae25a9211100e18e41a3864326f61242048d43b1c6902161e68e0880df06ac4d5404b8712214a01fc69f1c61006609d876c802317ec41e400b8406255a004c00900220b84296852f0a66006403b805700b21f540058cc71b8e281c0e7855c80170064004807500ee01e4025852d0a5e14cc01f89f1001614040e5848900121f5402c8057002214b42978dd91bd214e4503400b8032012c004810d0016108c243403f803200243ea80551afa014c0ba8d40801700243ea80590892015439780570092002c008803f1aea37ac71c8e57025e07fc169855701221c2a00cc04b0016002400882e1003201bc1c6833d290e002c037801105c2325c00c838d067a37b402580090912050c0ae810280df01bc00c804b001600242bb847e80df002c6df855b0032012c004852d0a5e11fc97d9203084601bc72b8d35010a023c490833d1c720e145fa8d75025e0144008800b1cae0c9c01f88a50f4a1c2c1028ddf295a376a042c011001601bc72b8327007e14bc299812b028a050c6ab8e0d1aea039c10589c304ee0a0c0f88dea80df0024087401980960024296852f01d634d400c84b900220b84005806f01d6086c157401980220b84005806f1bda0d7c02580090a5e14b40758d3528ae36fc725855b027a13ec729839d1c7202142098d572892325c00c8398810b002c0088811041237e2037c04b00de002c106406f81d60214005804b001214bc29680eb1a6a36fc72584fb002201bcb2d82ed11fe249466f406f8022002c02580090a5e14b40758d3528ae36fc72584fb1ca60e7471c82d300a204f42ad8327007e37e4104806f0f361e5417980ef08464f042ba830881df03ac008800b00960024297852d1a6a515c6df8e4b09f6394c1ce8e3905a60c9c028855b027a00fc6fc820900de1e54179853718fa4bb44928b10810b002c02580090a5e14b469a94571b7e392c27d8e53073a004432c8665010a315c209845323f6355a075c0eb0016012c008803f0a5a17342978e571b8e39442ad8d59064a103c09e8c91133624946438c43096a1ce407791f5102213642118e3b10023962077c52d0a6607dc0df83e081d7002c004801105c214b429785a904360024079800b0096083402580090016))) (q (q (ReplayFast.packedGroup 6 0x15fc233940288ef060451885ed003e0f042b88629087b20343868c9f13690e1e0c08a390992280c00f83c105ba19bc927898d25ea12ec417883924761c3c283845f13a6139c4f595d312c10b76383818180b2008c010805300aa10f40ab82ba80ef12d42598966804b12f41aa401f803e0e1c02c805300aa0b7403b8477004a1bc437b8ab307720d344c283c708a500961c3801f05ba01dc23b8489140617b4264802513d626d467a814d12c10096012805300aa130c24d896d0301122600f8077070e0b7423b84c909124f7434f886a8913122425480248913210438685b288ef2b0437b8a3113f625541bb88ee85bb007c1c380770d661c1c378866f0992016402984eb09da0ee41a6825505ba385c41c870f08ee25d44eb92ef137911de376847712f635fc16c4477878e22b48cb89c485bb26044ef92ef139104c649e890b29e2227a089c05700a608fa03bc01f0df6016402980251bf6591a00fc38708ee122438184c924aa210c3dd88450f7e1ff434885530a2a13c402c80570092014c02a807700f20b7431185ed0b62138427184e50cde5514ac6857b2ab204c435c8673022614c418f889b109a20c400f45318d221fb2272d2551082278c93c89ac85bb0e1c23b84890992495416e84c909c2138c4e489b9249e48444b542dd870e11dc244860b05ba279c270870513bd0b761c384e1070e11dc24484c905ba0d1492a884100b2014cb2389df24f226a216ec38708ee1224264925510824884348852705ba25bca15814d12550b7602c8053249e2e2c43e82dd115d122638186fd070e122427189d2891311dc51c83870e0a28c44da857b0fee13844f544778e0a1c0c23b447980b2015c5148619270111de1c384c900b2014c23b86ed08f228e427084e312a627ac4e992ef131911e61c384890d1211e2244c4c900b2014c56084e112a6278c075898488f30e1c264805900ae014c27084e312a61864a8a856b0ae2122442188410f76488423c88d711ba4d3c4664489ac864f0c166891e88f319bc35d951d13f2242c075890088ef132451084e509c228a44ed868926ca269222bc7db091101c602c80552a1a0fa41fe940500e2115c4c295cf0d62240221cc6012b95100620089ad08be2642200d65b08b627321f2c9c908b626a21c1d33f0db90596300816485fb3bec0be81791db103ee07d870507c903ee20095b702864eb4a898619275a48a410784012b6e050c1c186cb05fa1fec73280fa85fb0ed42f082fc88034eb420080152a25100621c84010cc248a435686192b420e0c0418477076a0edc2e888d903ce029a23bd2c5275a18d40d7c6610ca64eb491486192aee20cc1a68601077e0bbc11d81ae87cb0e0c9d683412452083c35686192b4211dc982847927560f9404783b5076e4bfc2e880c3112a47b4329855087074eb4914820f0d5a1864ad093d510ee0d642008479070506969d69229041e0fa408e83e503490fb61f6814a80ff01fc6a3452f88be132c98084ad0fb248ec3e487e32afe4fca296c4fd1409148e13188388a4320fc99e4519907653d2289c5712b1113fe65484cb1839131e34095b88957183cb42448789a646ca23ac4cf23f911be5a0846f16e611d415b814d171e121c2378b73156612bc31185b30e0e20bc91d925d297e2daa23ac46f16e61bf415b8b8e88df11d4559923d08ea2acc260846f08ea2acc3828ac109562d445af87df028220ba255c4ab08ea2acca02942d16d6052491e8c69168112ae23a84e1156511d65af847516a21f7c4179179106a1ee425584c909e213ac2738b8f0e0e2dac98c961724aa45dc5978acd170e57145c044ab88ea2d4427884ab171e13545af87df105e45e498c961724aa2cbc5668b87168248e41638d82895711d45a88b5f0fbe20dc3df84ab16d61aa437d938515822b34304962904962952255c7df10721c3c26991b3078e121e37d8ac088eb13c42618b4108ea1c1cb168b6b1bce134c2438b5f194212e48b5448789e22d0423a84eb0e0d11d637d8b8f058e130c8d38b5f097213c423f8ca1228911be8d38b6a88d705cc207909b1e5605d47fb4469807a1482231c13b01ae20c2229ccc31b9621ea228c207041618aa226c4ff19e111168378f0f02de409a07dc0fb088a24621acd23906b1112637b8ab28173031405c8d228883184ca28409f813e17f4a88443f8a0a44ba217c4fd09f644a211bc217049608da212c6090af61f148e341af8c3248a41779225035d003e209800e81f703ec94543fb84f62aca1f6c57b0ae630c213dc27b06a906ce19e81b283df07bc29042298bf6467ca91822887d3015496743e1906a1ee441b87af254e0fd425e85f90cf20bb43f08799083e540c9e28419040a0cac7be43dd81f604a21aacc0116b20d54a8b8809105e45e41f08c99058e0f721f0d517101220bc8de8355151e4c949a58bb286ab0974a8b8c87029a0d543888219151d0f769158c9310ba25f463d43d1980212cc60c43a98c0a35a21ccc45b0956098a186d5bd00b20c321c8d3c323c2210a16cc37f18b21bf416c438d8cde1a24afa437f86fe31543038bed058e0044540437f8e0a0b665a38c5305b231645f6837789aa0b1c3f78495105e466a16cc2d9168e314c37d86ab18aa2fb4a7a882f247646f4187960918a10c3e25785ac85b32e9c5a3867b17da491c54042af8d12) (ReplayFast.packedGroup 6 0xd0e22f916e866319f497b841885bf0f7c1a18515076d020604082de853b4504432909080ab015483f907d09f2420a03fc4f100fd091e5f582690bda091c578961d1689091e123829d1881091e12394bf189d0a761238c4f0dee313433782690bda1a3421186fd06aa315c19886f51c2e07f462488350ae21a9c3e487bb0a525824b34829c866312a493a8c42848f2d1433d8269048e2e941669302848f09a41238af10c0e2fac19a86910d26312491c82d885fb1a4419a42f9858e0042123cbeb048e09a662582690e0a0d52134c6fb189e2d141bb8bea84cf0864114425597fe09a412a8c8f16ae1bec64594f5105e46f413392171519099e5ab826917fe095464786fb191653d433d82c304ce2bda134c2690dfa323a134c26917fd0b7638281aa84cf099c64786f704ce323c41a87bb0f923234a5f829d86aa31e4447868d09a620ac2b8857b053a32242948bb10606597a14ec5710af60774644426984d2322c5ab94f5105e46f4b1b8a8c84d32d5c3808c8d0d1219ec2d141a5862a138c11881a5089d099e5ff825586aa0ddc5ab42378fde5992118c4e301f70c5407d40d18462034406b8de2846311540698d0e83ef11ec83b80d31d2907be28284f91c49037e194832d22b9029e2ed85d301be029a0ecd1732a7e0c440b241ab8a22147428d8013802611a20d3c01303dd068e00981f6807b004c01e402d802600b20cac0130b3d02ae00980aa8123004c048404b8026012a0c0c01311f105ce009890c82cb004c133413580261e9a098c0131205044e009873c8133004c32a409380261282047c01311d9020600988e880f3004c46c4077802610a201ac013006901d6009808e80e33424885405980b2112c6d040599a663eba02bcd09221d0156217843f2255014e02991470a0a4502029c4fb2cdd012689f8865211d009e33785ed0dbe20d43dd88370f7e1ff429386050af6229c37a868b2ab2563401384510c5204fc1a2950f0b921d2411881a303b1009e302857b0356505431440238be208da010d0770a5a41c200fd411251900560bc8ef88027044c00a80570092009c00f83d900260084075941912cd00860108013004e007c1ec83e300ae00544578981059e12d445c401380260086013801f00a6015428b84168027007c01380230042014c02a805900e2055c28b801280e3009c14e8c1a80b30054013813109c2012400a805300aa21ac4c44057804e007c02980550a3a145c02b4049802a136c00a84dd0992009c024805300aa26e4260805780e209a2013c049002a009c02b8099004e012402c80751371016600a805910b6015a03ac01500ae009c03a801f00ee0f044ed9255108e1c3c8d9899480b3015c013801500b21a4ca4f893c80b3012449a4057809226f400a802713ae135c1fb807500ee27dc30585270d262514471867b2641009e013835500ea009c33c8049137a0fcc00a84dd00ee27dc30585270d26251499088e2804f01d400f813500f2007c03a8077002a1b8c1e083db004e015c4d289ed2315015e00a84d10d26012400f83c10c1649540c0884108b60f94386801b11a5009e00f83db00924b0400a807909a21a4c03a80770782016402b8027097226944d4860b24aa17b44228843108e1efc3e4873f2656588431689a10ae215f42bf81650d0610748fc89051a2e0b3404084610a02065406780931449020602b80551f92155c2184079802a012403a8077138a1a4402c805306ae01e423e91bf1392264444d84d50bda12e433c82cf271d01e600a804900ea01dc4e284c924aa2104386883f132101d602483fb002a007c1e08075099201e44c88073139901e600a869300ea132402483fb0802007c1e080791576060430781131166267c44b4079802a1b8c00f83db0e0d01d602483fb080201d400f858300a601540b940738cf212e41984049803e0b7402c805505f2113c03a807908ae00540248073002a069c92a93a713ee020448841a780e6275c420927906a901ce02c805505f2113c22c8015003e0f04039805700a601e426a81a707de0d3491483bf237e180c12a86911116060212ac01509aa1b8c00f83c12316276c45484af059e271a0d3c01509aa016402a82f9089e116400f83c100ae48a492782550a0e46a400a801f078249544ed81a712f50be617c80210046139c0ab42f980a6015415d42dd8a3e145c1f44181a36e1b9204cc4d1099a26e2040c05900ae1864a8a40778c32016402b938080e312a400f83d900ee01c425e8991234e2652038c01512de01c41bf404989b613544eb4015803e014c02a80150a2e1474040804904d1020600a83d9003d012600f80150a3e145c0c0802700a6015403c8173136a0be420782fd08d5005600a81811112280a00ac015003e01241ed82dc809302040298181002a28e4501801f00ea36c44c6847d06ae27ac29789d303660fa200ac01f026a0204024801507d101260c0801f07b602644f584791406274c2658048813302040c08a03003e01cc03c87db06ae26d44e992c108fa116c1f784c309a645aa040c3870e02007c0c0838708f21324501807300f20fbc024c1811462181400f83c10bda11dc0248a19087a4caa024c5ed06be18142938181109e007c1e0805900ae0124013805302ca26d420e837d0972327c49c8837107202643df870f0c5a18a428380810afa)) (q (ReplayFast.packedGroup 6 0xafc164801a82a3356c8748d5b1fd60a0c88c414f84a6055a083c27d18da0724450407d844e01f206ad2830ffd027e1c0833701c2110404f9450807b188c01e4037896e3d62006c04d040609bc1e7803707d61cd40068b78816754b410f81d8802f0354382801701aa14d405984b326d620dc41a882f0ec61ee491d91bd029e1324083414f87ea124c24885c702a20b843d580af029a053c5a1415187ea12442e38535137e1064b2d966703ad053e6c38a7e820f0f6c1a685ff07fe50d4b3140d581aa053c08388931879041e0d0810702a2053c06a9389106e1d8c0ddd2d1042e006a0d0c4b30165054606a8a7e829f041c06a80b3096630f41fa8a7f2712266441a85710b0a15cc61f814b0d42186c0ee856717461a6c18a8c16820f2d0c06ac0b3002e03545c68a57043217ac29a89bf091612cc36f882f247646f49d98acf0c42053444c85ad2cce2dec264817f03221314aab90172baa3ee206ac0b307ea14d44df852504ba03545618a17145e17dc10c84b30dbe266420488b510e602c441b883505d6082c38e87630ee61ad4140965d1c4e09d206ac5eb008202ce29a81248163097495940978416389a00bc0b1012e19fc29a8525024a0fd406a898b130e2a245fd85f70386097410c81bb03824b44b2e822d041205440d080b3020e1c8c13a88830eb21dd43b8814f254e46f438e853f242e0b9c00b871b050e08cc0ef41c184ba070c2fb867f0ec21d8c3d18773106e14fc13a84152711054610c825d038617dc1fa867f0e2e1c8c0a881c1045a1d843af87730c6646f413892170d6a0a0471341df8aaa077a0e0c1a10165054610c825d038617dc33f88831252054405941bb87ea0cb419384b30661068604a834b04f1035629a8125012e212c29a812509620bb42fa83470162025c33f8881110a1b7c6378837106a4a9c3d787b90fc20dcca8183790382025419580d5252d02c605881a1012e2fec62785eb008312cc020410589b21262058c1bb0b7e13640dd84b1012e19fc1a3894d0782068431183f510c211642df84c90162004cb2d40b187ea1ec42df84b110c219fc1a3894d01aa0f1c19487990fd648ec88f87f30f86107c1bc82ed020a02543fa876507821324152852508e61f343e787a5250602c40e181b9040a1c7412d825f053e0c2c16b870913a2289c45b9239124d0a7e3cc87eb0bd60a7a102c79908e61f4c3f585eb0c4619142e282050d3a0a7e30288030446554a102c459053e53bc0098a00837706ec04b41c589c608c4a0641a1812e068412381bb896a266454a41a18342025c25989991511068604b879909621e8c41a93890f321ec43f5923b223e12c41fa867f0b7e21841a3894d09f20ca406a94890e521eb41eb40978a6a2d4c5b08347096226fc1fa834909e2071426480970f621e64430894d01aa1fac3f9845906520f0491d87c3223e107c1bc95910e6a1ea41eb80e38c46004a04bcb6116a60d2404b88372685025e5b085f509620bb41a392a70f5e1f841b693c5040a0354195838b012e06ec07181a087172d8417685f50f5e4f141a384b106da03542788535137e23cc47b8625253e0de43dc92a286f30fd425882ed083e04e420c41c596c2206c3ee8839268506860d081bb03890d265a98b6111862dea13cc3f50432097444182b90f1a1e3c95387dd231a105424b41cf87f6133c2698278835f136c26a8cd881f713fc60940858dfa021465786fb0976021437e80fb078e52fc37b8c15178222b441c814b0e1e151c2648da50a0d03ee66d80858dfa021422480850dee1bec56083c70976191c60492f508b620e438784d30a0d021637d86b30dfa0fec22f8bc1097620dc41a882f10721ff43e4923b0e1e4c040428507078e307460384eb110e55ac5cf4085899213fc0e785470295006e0d78ae5003612e456f401b810a06bc572801b15c60d245778ac701f62b8422f8379106a1eec6bc934b15a10de69e8808480370d245778ac701f62b8404281af15ca1a3426584af15be0e6437d883900362baa1a4c085035e2b9456380fb15c2117c1c58aeb0692052c1bc843515a10d260d78ae501f62b84268834924a90e2e0d78ae501f62b84a2e88410e1a327c56f4379835e2b9407d8ae109a202141bc88432c6a2b7a1bcc6110d5e06bc57280fb15c21344042868d0dca16d456f84d110a10d162578378835f1bf457780fb15c2137437e8aef0e0a2bac30385ed288202120c2c3d900d903ee2118085068a2bac2f683b715ca2b7c25c8757071620d43dd80fb15de1a24289920681f702141a28aeb15be0edc57284b90716052c35986170da21ab4276831501f60d6444a91bb035e06121dbcadf068a2bac1db8607010a1a2433795f115c6501426f83fd15ba1f7c25e8837106a244c3fe87bb15a21ac450f89a6876f1bf45774345868a1c145724345868a1bec5774345810a1a241a28ae327522b7a1a2c34506932104386883f15bd0d1642e8c1102950216576870315be2bb437b8aef15ca135433c83b715d612e443886910296244c30385ed0eae20bc8bc86eb10ce2b8441c870f247620dc3df92a71122223442e8315275a186457185710b3606fc8be829b2c422b9c0b8834506920f041e583cd136614241dc820108ce523c04291f7289a089c75343b78e022bb21c3c4b30dc10dfe64f84b927290df626483591375) (ReplayFast.packedGroup 6 0x230458e86890dc619bc0d095f1142253cc1fd965b09724c6426a864d133e081459e424388de1a2433795cf04860b1caf88a1129e62c9c25c84d5271e17ec52242438dc611bc0e295cf16460b1c34484dd0dd2210438681d1a7c629120e2cb4316620c1c5b040ad84a2298c37e87050e0629ac5338a690c0e090c05684dd14bd02b6056825114c653cc1848a60815b02b417d82c9038a29aa056c25114c602b41ec8a5b065e299c1648a6b29e6074453040ad865e299c1a182c914d602b40e2c1c514bd02b605682fb90821c3417d40ad859229ac056825114c608c4532869105fd02b61648a6b065e299c1288a63062a297ca798a61015a299434882fb105e45e426d880685f70cbc17d8a66862b0cbc53383150687210438682fb85f6385a18ac2c914d60716197926914cd02b60e29229062a138c056432f84a21c1453142c984a21bf4531425184a252fc197425194d6094452f82c914c2296416383430692130c52d8a5d0bf219e436b885d14c90d261648a6104a2469c52f434384a2297c164957d14c10b26535885b14b109461a18a6714d61344349885510b20d2452e867908b61e5c164935101fa141c41387c905c23cdc0bb86e9271e0814128854914d10d2625c8a5c868729ac2de8a5c865f297c37d8a67065e29841a18c9f14b90d0e257882f2476286c0a68a58867712bc269866f0d1a117c2918e16865f297c37d8a6709a6379c52e84b9193e116c41c84eb0e1e45ac8d984c3078e296a184c4b314b90bfe8da8a3a85f719e452e42f18c02598a038c3d325d1015e5198c168043008402b84fb00e10b4e00b8b8285970b2c5fd42ad8ef20bfa11dc14304750a7e5bd84dd16c904d61ab8621026909f613e877e850712bc0a684cf08ea20bc70b863d0c7e4e7c2494281842e1d8c2f7822a8203149c3488747069e205c080426583864a9c3b18779037215c40ee801a844309940b28221062245ca13ec1c30bee19fc10c825d0f1a1e2c95387630ee64634968965d0aca09d419382071c4d09868bc87210e3901a60348fad1dee063483d423d86764ce2070c08301c2083a11dc9190d4a0d6a108c4dd09b60a0a107d3bb296e05aa0ffc3850d7d058e0b1832f212e10447ad41b3854a0bcc184821f006906165f48ac5248e30fa0b1c32f081e10547af41079fb241ec0bc911a808b1b6c36e863d0c7e16ec02282b8820b48ec1fb81050b861c72067c261057e0fdc8d5810507ee5552064c2190501007e2f6801e818f333406385cf0c4e44740bb8fe0818f3f3c0bb90f6814f05ec0b88ee8813f2c1404f819302fe3bd204fcf1502f641da034cd0d02ea07fa033cac1152629ec1838a6680cb344c033806520d207dc0648dc501360844063406580ca019e78280cf20ed0196032806907424de2032c1f7291e41dc1d381f70136371405f822f21060e9c0fb8069217201940338dc50bca01b4848827d013e0f5485887490efa478c15681630d66002404481b2813f1adc13e879f055901a60fb90911a26371483b80cf1e0a4fe417d80a71a2618d4689833f20ee033c7828065045e041c6e2821120d20d0c0c293f905f6176c036835f013e426c03483a121461c7c169853505e21e843ae88a1041e4182108c09b047a08ec05f420fa95a282c14f41859a2641dc0fb80cf030a3c12083d091041e0844834908320c2058c083434384fa420a0b1c16325850cde1c794c48663141427e862722dd079e0f3803480af015c83b4329859a0b1c5c943258a1e005c555431f898e0952185c5d728c90c0618284a685ff0c0418582ff17c10c2e18586fb17b90c065e8830b17ba0c0437c8be086170cc418f830b17c2379c354938506510c7e1858be10dee2f7c18f8bd10c460c9456b8331270a151c3548bdb0b522efc2bd84d306850cc61858be109921bdc5ef866f0bda0c7c5e894bf09d62efc5e4868d08be12bc29186de86532b5c192cb9b0bda5874594431f86161bf45f0430186021bfc5ef430186021a245e484db063d0c06194832506010ca626d84dd179253cc5df432582921e245cd431fa6ca2ed2185c6070a1e0be45cd430185fe56fc5e842ff97360c2c5d682ff06010c2e42d8bc9058e1354afd8bbf0d261ba442091950e1a0acc287430190ea4bd217fc679176908c62718231034d0b9e1e0856909fa13e47af42d7885642aa096c12d009a00ec30641018f16123415c409da80a138404e40fd906a210c8c2409d86ae1b4c25f8601285a4b548f5861f07b20e4ca9a809d02020bdc07e817329da0874a4742c98f7a1ee48bc883523090a9613292f0853f08fc9478240853b32a40994285a63a584c04381a68093012414e84f509ee422a0a8c059050a140c0a8405380a642346749090850f398473881751d110a0e141828702650a0e65a860705060be460642878e0a26ea141c28309b6137454b42839556136455042818bf62eda13cc219176d09c610c84cf029a474418782b90fba18fc41c930a84bf053426793d104674744417923b061d0816337884310821eec3868bc107a504e612e82ff242d04de1ab91808163149433d825d07e61c74058400d826e089c006400f8272003a101c675139d077e2e1830081bf0c7c06f40a78bc6029a048c6d301210766364832483af07244bf8b4283930b1c167801a83832d741838b3e83430b3415f8b4282af)))) (q (q (q (ReplayFast.packedGroup 6 0x27d418e8a00800f016c02e80611d2a41dc961800720c1003e027805121de0e8487983570216017ca5b80f31ee2129c24f93f12956057ca6290f51d3a003c8764345956a12e454a43438cde491a0ddca7f168606ec619433fab76052a164c4af184106be0d782c919d507862e985cb03c10cb62f08ab9277d09c6138881506d60d9473a4117822e29c2066ccf7074a0332115c705158217b41158c3f158a08642378bb702920cb4ac38cec865b2b1461f846f0e0a2b042f68219029a2eda0edc5f90976076a193cb4b048e327c5a742bd857a327a18ac4b9095e0952186c75714e902d611380b4858b280445182c512850b765658b3b16f62854526428190de4bd211cc4951082467492f9198846b008c520823514f908ae16e87068453416c7df81751e11008e011830d0be208a4237961d187d08a6167846f01ab085c304824b0be2468433d9525106e548411487630ece1efc3208691037a08ac11c86bf0c5a0a0406a430d8036008c1868b1a80471bf455980230d560c5423794f5105e48ec8de801b061e582458340d5a9c203542ca4315846a085c304824b0dfa2acc237867b2a4a53d41148837106a06dc3df87b90d7e58a42b8846f0cf6004c6188601297e30242a682ff097250fa11ac01d08dd008e01182350be20aaeb0e846e804708d437e8ab317420c5441b861d0ece055c155814b0d4e008a18ac5f10eae302211acad9003608d492342ff982a0bfc6698a9f046e2b04186c60705f108de17f8cd3182a0c346628705046e2aca186c2ff19a630541868bc30fce11ba186ca9f05fe334c60a8a1516025714665860b05f10c26163926085ff2a7c37d8ac10bda0bfc0a48c1504322edc23742ff982a333c65982fb0df62b042f6846f101220bc91d91bd061d0bee37e8ab281bf4884386834481032e7404080df22c9029e22280a7201e111405381871de90b6e83a910302f63c4a12bd0751faa05dc88142319a62413a0fdc4cf25bd071e2e9952c802707ec0e382d9134e0c245fd860b03f6071c16c801317ee1c045fc8689234e12a49e8882f22f21b9426a870517e1071e1848bfb00262fdc3808bf90cde1a2426e81c70296182ca1185fb14d9071e12b857106122fec26e81c71722004c5fb870104622fe212bc30917f613740e38b9100262fdc3808bf905b6052c12b859917e6149412386af09ba1a241f9881d27de0e444108259059e1edc219801a85b70c245fd925510861eec40e824684af0c245fd84dd00262fdc0e38b9104631abc0ee801b059e0e4412341fb97de091c1fa84b300262fdc1848bfb09b6461c3808bf88027091c1848bfb03f60b6493488430f76004c0a582312b3e2fe2118c30917f607ec16c85bd0e062fc2009c30917f607ec16c85bd17e250645f7867924d221043868e170952561c0aa815309c2024c42187c9108a1efc26e86930c46071c5c893d5061a0c0c2b8920505c611641e0801283f707ec25484b3065907ee33c8e17105e45e40fd830917f6071c5c881a50296495426d94f317dd07ee33c830917f6385c4179179038e2e445f884d52c2e495417d801a838f0c245fd825717e619dc17f81c7048e0c245fd82ff0462052c12b8bf30ae6283c00d862105b653cc5f784b30a5607ea118c2ff0c46095c30c82db275a48a4118833f0e064cda16dc30917f60bfc303825717e619dc13b82d9062a2fbc2708c1b048e0b6c1f888cf1226137408b8933081e3fda18ac30917f6506412342ff86122fec17f8bf904ae2fcc1938bf10686137426d8314868717cc61c425784ae2fe417f8b330cf6095c5fc830917f61c0c0e3cbf1038e091a197c4cd095e21c2196d1a717dd095e536832717e22ccc35991a1106a1dcc3dd82032a3a35e40db857108b20cb45fb85fd29d2153412b864f0ca65314b2a432d8d660e1412b432796660a841848bfb0d2a13c453691a1106a1eec4b88246862b2fbca7982d886130c2437e8bf086131bdc5fc94bf05b20c245f786fb06762fda184c61d09d616ac5c894bf05b2091c0fe95f285ff1c045fb42fba472052a08fc0310052047c6a942c9899e33f2138cffd11aa3fd2012c3e7004a31aa0c7c4af04e100560c7801484a306941ac41d19df23c7c2828f20838b138468541c18cf235b2058ccf9185632fc6798b7b0d2e02c20d0c1911cdd037687f835320e102d6069929681371b4c20180b481030cac1968ae880f3523c0f180dd00ea0794947809b0246046403c80810345033e06781d1019e07140d0846f060e2c8c0e0827b09721a3445f88bb0cde20d441c87b90f761c3c413882b12e20c9c10584b92b4a4f2a0e2c1a1019e11bc58e8b37038a2cfc0e0827b03fb327c41a87c902050686128846f03820fec067965b09722c7434781fd03422cfa0fec5ed070a07f2128c46f019e0704b2d83fb060e12e41288a11038a2cb437a885d1655071623781a183421bec0e2425183820fec067846f0972097a0e0c46f03421bf40e240cf88de06840e280cf0dfa0fea067cb21166a11bc0d081c5019e1aa412886fb270a070456485ed050609541fe93f1048e0f1c212885d16b5094623781a1038a13b4067c46f16421a3c59a81a1038a19bc5aa8117019e095437e83fb08fe328426984eb200a090e91a88cf2bf9068623781a1103e2c820d0c46f04862c740d0842d166d06862378243118a) (ReplayFast.packedGroup 6 0x188c2b742698c463722130d635009d097e920804e8487188cabb423d8c2a013a11bc6232671084631183bc83f7188c1b741f58b3a013a0f9c7f1009d04c6098804e83db579402741e58c46529a0edc5a5009d074e935804e83a3188c2d841c18e02013a0d7c613009d06ae2fe804e83531bec02741a78e0a013a0d1c4af129505d61a683d90c3e0e3ca4783bb0c322094aa8415fa15e400c0bb91448267150411e41218daa11340c1411f9e664994854411d89720952085c8ab1031040e47e87510e4d03ee0938129010627fa05ac4af04bd00560c88014813b12b40fd40778d62047a033c6e30421017618c83e0809f019c0278cab009e301c37e805d013a12bc03b409d80ba0534022882f247646f450d830f0dfa52fc65d406780ba013c15b8c0680bb02740278ac10cde017413b8c07248e019a04ec6f700ba013c6038cab0fce2d7202ec05d013a15b40278b5d180e02d402784df09d20d541bb8caa816b013c6038b5d07fa4fc413496070bf2097433d804f016a1ac49b840b5861232aa04ec04f04a901760278255009e15b402e86fd190232ac60382c709ba08e45ae405d80ba01da03ec4dd00f101de027835480bb013c5ae934b19560ddc603405b87ea1a62027c07700b6013c25c805d171a10ec58c804119d6097433c809d15622b0c10c930b106a20bc8de82b90292062c0b8807d18ea4d643b780f319a207acadd918a80fb017410c825d009e12e433c930b105e46f415c8149106a01dc02d843b16320104675884b1a0e02d4a7e918b2b7601f205ac04f09e22b04b2d81da813b01dc02d804f0972017412e867910e62b0a03ed1a319a101de02e804f10ea20fc027405d80b6013c2788077187a01f402e856d013a0b5453d8c3d009e13c425c8679261620dc41792a722f249543a994fd128e077204ec04f09e230f425c867914f617ec985938f0dae20bc349875322f2585c498407d809e13c43834077995206ba02fcc052631017613b805b009e12e433c8c3d1562135498c869510864ea49c787c9183a17e408180132bf6304a02dc05b0dee2b0202dd4bf009e016c26480fb060e18742d5856c80b701742b6886900ba15b4359804f09e211fc25c805f00b6097c2758cb080b71aac02784b900b601da02fc05d0ada1aac359804f09e211fc25c8c1300be01de34684f12cb61f1c3f28f370a0e142408a8175078205dc0c181d1228a0a5c051849b2885017e93c84eb1839017602784b9060e304c08187c700b71c349e8404f80b601dc02f805d009e04cca0c8b71183a01e6163823880bf017402780791961013e02d807700ba017c609869307e601f400d829d009e19e405a8835105e1f248bc809c816b4f8c53d409d84c2495412c84330295017e02d807700be1a4c26e805b00ee0b1c11c86e910822564529405f80ba016c03b82c7153a4ffc5b4404f80b615b403b805d009e017c6098703085a2b0202fc04f0ada0c1c02f407d80fa016c03b80b5059e12ac420870d009e02740e0407d809e016c03b807d016a0b3c2558841232a130438684e10946052493d87df150d02d603e805d00b601dc50a8a9c80fb0174609805b00ba0a7403b82cf009e12ac42188410f921c340d587df0e062b04760830309c2187c5fb4079982601045b4407780ee33ac5c68041187901de61e8b8d00ee0974b258ac280ef01dc0278ab113fa03cc0f2818080ef306c027405d809e016c02e84b307ea01e403b8b8c80f30fd4259804f00b6010461e807789b6461c02fc703158101060a6804104ba16ec2dc82b90f22552a02ec05b009e0174a798cea80bb017c03b82c700b901de02794f31839017e02794f316e1017602794f327fe2a9a02dc6fd009f013c029c6f707f5013e67e8b770666309a016c56905ce3e3c27d8f5c801f1a24349823680174bb447f8c84800f080405a40059c923eaa001c04f000641a4027800321d600b40b890228007042c00194b7000e52b4148937104ee00b41a5810b000652dc00394ad05224dc413b802d001e07ac0908005058e27a447b814d13b1000ea56802d000e014c817810b0522047c08e80791cfe4084113903b00160e8482493710006017c03b822f0ed1014e085800b08860e841d880070522047c08e807904a24dc413b802d00a6068c06289150532016c03b82d680b7016c02e91052236451c75790c9229e277411386b703a5014e085800b08860e840038291023e047403c9371005a01740d482a505ae01dc88280532122432403e8eae80ef042c22181a7058a01548fd831d0ad24b0c137850521ad002e0288007005a410c028810b224a09dc8fd8f8d001652b4869400780a2001c89d802d208601440b890a2800f00b408583a100ee049c09489190116022401781ed23be151c11794ad000d01de1d583a1021600b4a5f93630886475c03b802f03ea08bc0034121809e01440a5856112bd001e0858c3b05ae069c003407787560e849b191d70216110ca5f8c3b005a048416b81a7011207cc1178007800e042c61d8be512122382003c62f02d2001c2828230805b003caea810a801f0d5c2d3810b0486042c00782912c1252dc0af802d2bfa101408c807704ee52b41a5c005063a0d26961817113b10c760e488f6800b001402f8f8722362424362407786ae079403d807682bf042c9dd8083263a07940b0809280c3)) (q (ReplayFast.packedGroup 6 0xdc3bb82cb084209bc25c89b6803300a4381899303821bdc36686b3010e13bc55c808d075e0eccad3801919e212740a981d904d201846b280c719f600ec3958dad19e203740ae934501ae36ec94a83210afa3adc86880b7044e2942030c0290e06021c37b84ef157202341d7801919e2076439581c1093a09a44c986cd0d66422c83e90ad213a3ed468c820b064209fc073803b009a1b140ae934501a10066043808d075e00a43818ab903821b3436486c30d66026403082070c4e036c07a872b003214f468c90931f7a00ec02640198132018401481c10c4e0234381808715721bdc27791c50d9a37740a4849b093a4c745bf8269045e140c12c8355003219e49f18781105e303c0a08c2a813300a40e086cd018d018656d80290e0607040438ab90dee13bc24e8269011a0ebc0ec849b013204ec06c86cd0766569c264899304ae05749a285031a36363c1aa819b0cf21d0c3a285ed00c229e407691088133021c04683af00521c0c55c81c10d9a1acc6f2853d15b6076483790791f5634640ae827f19ee389a046c02903821b341854087802a00a438191c50d921b0c086931d0146021c1098aad029d021e0148703238a043498e83ab005205740b08bbd02c6021c009402b8bc61b4c3319531005607c2043c0990286083a014c47f010e02340b5814329562a1409194b7090a00a419c834105be27fc31080bc82d705ac28a801482d705ac98e85150a36147c10283ab041207f40ae8162841305ac1d5851f0a36057419b42058c42145428d851f076a4c1469b81fd8026057404c416b8a2a043205ec5150a3605ac98280bc83eb0b94129840683df0cac0f041e987f20fdc23841e7aa9202bcab2405b9746302c02d814a83a729c4a0c8a6e838b07749554021878200820dac4cf0089068697a882f237a20dc3df87af078e12ec2f682bf2cda48245d785c10b8e58a4140837104123522022c14d095e08cc022402590b65702009c0250dfa06d45a98013036a020c6328041048d00960e98013004a06d45448b53043207142f681b518d653d45db882f029246f490b8247031605c49aa81a0838b06d463581c518c900960e081b5004a004c0da8c7716a62a240da8c6b0cde1b6c41c870f105e46f412e936110e605c40c58263048d078610595a4820b041441741c5829a07120e9c01303a605340d48053038b071412341d3a97e04dc62d801305b206a437b80230cde1a3422f81d317522d24a7a801d106a2bcc3dd829d18be1ae20e9c1fd048d07162f68c34836b06d438181b5038a069c041801309b60b1c1c68c62838b004c0e2814d232256c412341c5802606d403c81e0836b004c16381c5002606d411c8b4b048e0af40e041c5802606d411c846f2786210438686891696231c4658247053201cc59e8465040906d626a81c505b2004c0da8c672456210424a8b4a836b132412881b4838b137434986e910821c341238521048e004c34986e91082256454185bd038106d600981b50fce07140e9968b10821c3414c41d3802606d43f381c51696573c237869503ce074c0fa82d90606134493988430f92470412341e7802606d43f38b4d0c162c3c52441c5802606d43f381c503c3020c5a441c5802606d416086950612227412341b580262c7c0da8377175506d615b8083175106868d182d8820f041c0bb8fde81a7034c0d0806483030004933417d8c4e0f040f78331216505ee1cb8439299104deb3984eb026d05d61aa83c7048d058e1bd956c82073e148638d97020644620aac86d2899051e3dd86bc81f30a3436c409faa82302a04cc87906d205e4138408389e213841ab87032b7e069c2608181183645d40a995350cd2196c04c9235296e52ac091827701e656bc15280e3038a020c4a881e902ea4c7469e93e9062e0744189854d02fa168404f8235028e3294231858f01f205ec4c7414782c6268c4f940999836196c33484e1098254d4adf815502a60d5c8ba81810e06069c00a85d9050a188404c822503c2051c28f82132bae079ca7281b50a860a420a3c4e10e0656fc1ab9175002a0a1431082250186060404c81e100ea05640a3422589820d5c27093bf038905f67bb82251e3642140be913284c7596c25c8508823b30bc08e850a804752fc18f802314fa0bec0a684af05a9008e18f82ff09b2008c1a586fd156612bc2f6807f18120e1c0fe88391742098c14e869702950d2e0c782fa863f0bfc55480230dfa2acc1a5831f179a0a74672431f95520bfc60f828d08de467c12e831f10690d2e0fe825486930a3436d4309802609744e54015802a0c22199caa5228d0c9e80f905d02da3f0a18ec6890d1e2e8a18cc31507f50a1e13b92e083270d24484401583260052114c74f145900de25b8d60802b005476b817d1f5d00361438037001a08a2134c6c304d20b92186c9bb09de0c26184898880671324083817f00650c2e22985870c4e042a184c77b10fd0a460e6829085cf30ac5ec92471569007e302857b003d079e8ef831103cd064e00a817f03263b3a026c04d19390b5e348837d19ad0b5626782330b650b2e114817b02ee3b42162cb7b156a102467942ad861a29ba14ed61b10d1092601a80c5061502a615680ac80f70a540b280a90491012e025807a8267282ca56825e809f188c099400f801e013a14cc623064d0a5e31182ca8523) (ReplayFast.packedGroup 6 0x17b401b867b00661b6441791bd184658dc2874039805e0fec0e085ed006e19ec01986d9105e46f48bc88370c0e00e4611850f19aa0974151821926c21e1c585848f196e48e40808cee807300bc1fd81c10bda00dc33d80330db220bc8bc8039183229d426d952924aa215c00d403980660adc01983fb038217b401b867b0db220bc8de9637154500de1fd81c10066181c59d82f9149900ce0008b7b000200cc66e8c2b00820d52019c00118562dec1fd81c100660074589403380022dec000802f07f6070467994fd19f230ac55a82190bda0974a7a8bb7106a05241aa84c7279d00be01783fa8063096c150868f0ee64a1c10182730516067c144402f800200bc5bd8ab5038230ac018921724e21462018c00117c900be000802f0382181c018867b17ca4c0a018ca4d161e2cea017c0ad000207045ec860717322f94008402b961a4f02014d1ff1781008e325939a803307041fd400183521bf40008052800f40ac880817120e5000630e8029000e0e942d5839b0dee52fc00093710cb6460401180192baa073c01983328033073c0198230800f52fc30e80010052001c2a388690c5e058408680fb0252049c018802f0116022418b81f126821794120400780321bdc2758023099252fc00086ef0056001c00985ed078e12ec042803700d1001e02c8001297e1bdc275802300321bbc015804f296e103401483ad075e1874368835f009a05a467b803300d20f2c0038e7d1e9e4104815903100720144313924520a209bc1ba901e809b52fc00086f709d6008c00c86ef0056013c01486d1156e019414e808106b601340198abd0c4e01a2040c863014a0c6c300868480cb000455b8059297e1bdc275802300321bbc015804f296e103401483ad075e1b44094812707ba02b4072808b049e09340438abd010214a4313857b122e2f5438c806880b30004a5f86f709d6008c00c86ef0056013c01483ad075e1b4413b812707ba022c336805900ca275415f8087157a14a457c4087846e1514178406586be09dc02794b702d233dc0678033054201a481883cb000d0166117801303420212027c033030500ae01480c509d6008c1d794bf0da20524aea816102ba35cc4ea8ab71aa600ac15f8151010a0294009831b072e18040278abd0a520fb2015c0ad0be203e441791bd00562eec0da8b948057117c19d8ad505262e5c11182b880331bdc2758023099252fc00080290032575405181611ae6275455b81570dde354c01580ad0676092c56940198052523c67b86f709d6008c1d794bf00021b8c02c94b701f609dc032801900d3353c8534065881a0f2c1e38019000e39f481b9031202a41048158039040e03b4028881329421e4c12580c905a1001e206806500a201a401c94c10e461ccc38b80872b220a9c00390f8810f3e0c0b88f5e80d33aac0b88e90800f03a401d94c1012a1c8c39981090e2e001ca568b2480cb44e40b8909e800f001c38b82a72181016600c8182805352fc03484eb00d21bc402c86fd0dee06043688023005200cc64d806502c24eec0438601048501a603480c0810f021c02c86fd00260f1c25d811f188a038410840878dfa014a034c0590dee151c00a804d2775016609b94bf0dfa1bdc0c0802300b201a42f680f9105e48ec8de8087152e0c3c538408788be326c0b0873914ed01a65268a9914ea2a8c33a825d0d1a17b408280f880b31bdc01194bf0dfa06042f880f9105e46f4043806916ca01646074069810e17c437b80f9105e46f401194bf0dfa06040348059016a2d8a034c0870dee008ca5f86fd03021b4460684af0c3a0234125806900350236053816105b5021e37b80230dfa06041fd845f1936058418a8a7680d350ec0198065993602ac1144059acc201647838ef70d6e3c0202cd217030e4d82026c08b0112074201bd17f105e46f422f83c7036a142c5b19661152d00ce1fd888f016a01fa015c157172a01145dd402989de1bdc15d81610632311200cc27b1b4a223c1418a08801b1a4c9348a35108219e48ca870d166a292c16382b28013002452b8a7f00822a52004c2b703a5001601486c90e0600140a1823b0902175c196400580521c0c8e2899303821bdc36686b30032079419e848102560514015803300c2021c6f2800509de2ae41d183a5093a569c01b810b04d2082c0048ecf1f660c840068e2701960574737400d84ee278402c4009841600dc01d815d268a161c066800d031a01341908efc800b021c6f286b3000a04f40328fbb2146424485c832104fe025a002c061002a584c11780a3074e021c1a6835f0d6626ec36984c3012608741b380bf0436180400482b1000a06448438f5905d24222002cd7b1f5e344400280d317a500ce0348033074a420a015c019005601a401983a5020d00ae00c80290d9a00ac0858da3074a3622015c019010e00ac030408787420e7400a406183120432015c20b00521c0c00c833d0902051409591c5038207941a683c113261bdc36686c90d861acc22c816102ba0184a7c802b0da6026c134808f19fe067400a83a72c26002411783671b1e03bc2f4808702fe05e408180a11fa21dac27b80d702a9021e2c581f7010e242413781771f89021e1058bd7136e12e41c1402b861a35cc1d3961303ea569c015406182ba058433480ff268a01849f895c90029018635983a5019a))) (q (q (ReplayFast.packedGroup 6 0x33407280ad060e00c200fd32504324e6c041808c80170e1402b40018bda000400580b7055602f2005c66f00020424b438837105e1efc8bc800b0026020c0278cb9003e033400d81ff0189007e1a384b52d0e20bc8de8837029a4ecc0ef802300fa1704a05400b8cde5a1c41791bd22f220dc3b180010bda0424041803d0b0a002c300801f009e010401b80112c3a00ba027c0010bda026c095961d014901062628039019a006c10b81e6807b042400080830cde5a1c41791bd22f2007c2af8609003602ac00880410131007e000810b01d2007c01cc041276602aa00fc065049604aa005c04f0072587402840018212040c337822f0002004cb438837106a20bc3fe87bb237a01ac00580d100a6021401e80590d1615ec00f83a92b1a19241e483c5027e0a9ca26403d810648a40328cb900b9002e009866f2d0e20dc3fe882f237a01ac0058063007a0864011808303ba15c49148097073e0952011c14d004624b201ec0832452029465c80c48017004c3379687106e1ff441791bd00d620d43dd827709e2149c34586050af6007c1d4958d0c920f04126845901c608fc01e84c900da01d404184e30016029203ac3c928160d841b18e932cc2595a035c1d503d6565402c80638116052c9b0814d01060252000c10902060a34b438837254e00040318087019a0d7402840638212040c000828d2d0e20dc953808301f2035c03180ff0135018e1ae804100990006084828d0c025a1c41a87c9098a020c310834d07b24934031957105ea0bdc05780bb02ca04bc00280e3099204dca85807500d60a5408a86570d0e0bbc10a821d02e6046c00082552b9a025a000d687105e46f491d88350f761f2441b87630bda000411681b70a1a15c435d8111005e4ebc01b41118b2656c4ae6826b1abd01d60f1811900ea046c088413792c655ec412412f898a138c917812f0886187a018d5270cea00c2095cb0701320724a224129897200ba004c4bb002500060008008824b000457a405b8002016a091c0010689047e000831c813f000404f410f80020a5a085c0011535042600092668017000400541078002293a082c0010375040e000822a8203000416440ff80020b4a02bc00100ad03e6000832481eb00040c240ef8002075a00bc001002d03b600093de81d3000444940e78002043a072c00115f50386000929881bb000447a40db800226c206bc001024903560008b1681a700044f440d180022202066c00114fd032e0008bb8818f000459840c58002305a061c001160502fe0008b6c817b000458d40b7800230fa05ac00119d902c600084ee8157000456740a780022e8a052c0011841028e000895e814300044ad409b80022dd204cc0011611025e0008cb4812b0004673408d80022f3a045c0011711021e0008b42810b000452b408180022b1203ec001148501960008aaa80bb0004550405980022afa029c001110901460008c32809f000458a404d8002338201cc001170500de0008b608067000454a402f8002302a00cc001190900460008afe801b006400080330022003401785eb1856250c49f8607006e0fec1aa827b07a250649a18c0f00ba20dc00987bf275a15c42138b67117a0b8c10082eb0782036c9a481b1025606541c482cf0186006a01bc0010022052c6158691006657c41aa40338022003460c4011800200bc00680330cee00449508cdc80670d5400083f5005e19f4a7d4011800200341aa8011178e504c5ec401186aa000401984b3002200bc99e81c10a6a05340df82d2806700440068b6e8023000499e81c1001a010466e8607066a0b5c03c400d803200440028355006e0d54019802f001a097401c92b3237a58fc0268001006600bc12e92b3237a004429a8ab501622c4c42593610c36004c0a482a9022500de0178535039a003401c803717890036000801116f62d9414f800c807300bc0e18038806f00bc1768013098619f40198011009e4dac86a8835105e104c3b991792c7a00da027c40f082a3dac8fd8159064d01363038033005e19f400882c72bea0be43498a98807300040088033156a01f454c403780022dec9348b64802300041fe8033005e14d41fd83550d4600dc0e0804d00a201dc15284a90986004c17682c5058e181c01c8011149900e6019802f0cfa097401c82b5029223242648300809b000401982dd009e00e490b963f147900e60199271009a00e2028c037006600bc1fd81c10bd60d5433e86a307fa01dc152830501261294264814900a20b1c464405180022ad413c8b7a809f00040e48c94809b20ec42487df27ba30dc0094037800200cc5f2827b06aa00bc01c8037121e2c9c056827d2c6d00de0198355005e19f401b4039800200bc5bd8139156900de00092a105cd00ce1fd8001006600bc6158b990d2a2cec01b81c1041a210c20583552bf60fcc607403780262cec0178355109629d2019cb3b07f600bc0e08a75234220dc953826512f2052a017c02f07f6070435285ed006600dc33d86d9105e45e401c86d3009a1a0c0278a7500a20a94a7e82f3060a052c92a84c924d2169c607405183821acc00d81c901a9013e1fd81c10bda00dc33d80330db220bc8de82a3009e58dc51e404f87f6013401781c1006e00cc30394fd009e0bf4557404f87f600dc0e085ed0cf600cc36c882f237a58da026c3fb0382) (ReplayFast.packedGroup 6 0x1a2c1e9401f836a003200ec0010382003406a846f0042007400f40218002007c0e08079183d0076000800d03820354002801d01be072442092390049007e00081c1001a02d402280b6800b0014011801f0041008e00081c1011a029405a834300c9008600684cf008a000400684af038202dc05080a3019a047c33785fb0dbe20d441c87bb0e1e00bc000866f001a133c232807124c5007e00080050382003425d801f099e00040e08005001a12ec00f802111fe00ba010c001038200340c795d30052020200fc08d014a02d46d78064800b001412a83290039001600081c1001a001416382cd039630b45cb40058002001433c800d062a13540e0801f00422f34344846512361ed49a885e90479008602f800c800b003460281c9001a4c64002401f801a49e442081a2803b003426680310345001600081c1001a068c5e68d6f15a5000e00084c302ba07b2000c023003a035c00e80230066007400180230022007c011801d000a1824125812500820034257800102ea06b2000c0010d060014257829b1aee099a00fc023005e007601f8c9f105e46f40028003004600e4011802b0199001601180010e06003400e801f000a021200fc00300460494b438837105e20e43b391bd0e1e00ac10c802101de007c055803724f653fc25c814902de468c9e580be8057008c0929687106e1efc3b18003000203a4094801b020a06b40dc86bf0d0635dc087402180460494b43882f237a000cb3093612c7e0524008837f2346030a00ec00300460264052801d01350016001802300fa0074066400380021c0c0028023001a00d4001800d005a004c1e385ed0046001407086dd105e46f401d850b0332065c41c870f0a0e48ec41a8773106e1ebc0fd842300021acc01080a3010e029433d809d161a23fc32581e9005606f413a4021801a00b400983c70bda008c00280e10dba20bc8de803b0a165984010403b899e019404d80a5009e062c9b0402d801a0014011802d006b03340da8064805b0014011802d014a00d400b8050806b003401185ed000a040436e8835014a021c310800100061a8c3418601105a010c02d8077054a09240d9402d8006003400280010d46008c2f68219036a026c33d94f5176e491c41b8149011a4a9c03b82a5247202544bc804d0d0620b4407804b006900860da809a800b5864001c041001a008c2f68001000a015c02c83c70026018c36e8835105e1ee48de8125000600b49ac95190ca6196c31080210d9d00b6261814902ba014c1cb843905c2209c06b402189864d6404886d5080a100c22380f3023205ea001c00d0796001400086b30162036c0ad802100ce05840b3817d005a1b04363803b021a030402a840d07ba000c1434067816218bc0064063801a01641e380130046003425c84a902460c54094803701ae032430081490269016602b8005001a008c0008059095212ec25c862f13aa004c55c862101ae027c3418601105a1a940d94059801a008c2f6805880af003401185ed0782015c00984bb00b3016436e882f237a017406280bf00a6485cb30818b0a15016636e88390e1e20bc8de84d3090e009c28540578782001400680230bda016403180b101b6015c27983151ae20472031c3c1000a003401184c3024a5a1c4178839237a1c3c03193f12a32024c32d8149054a014c2798487013d018e006802300b20e94261835100c23114122943b02ba023c25c839505ea035a02cc3c1001a008c00080590da6130c95d81250d4a0a94b438093105e20e41d291bd0e1e1884a1d823f02260a3c0a4849d129e014c24380d680b30f04002800d004617b405880db00ae13cc18a811d1b5205c4aea905280af12a436e850b105e20e48de870f004e121c0628097029a014e02e80c526c202fa027c0a5242e0192013c033005e598401b4023804600fc26a804f0b7a12e433c82bd10e2244c0e482c70d22009c5ca404f8c0e00fc027837705f2292a027c607007e008c278804f24d2210438685ed055a468459a404f97fa0be45454023809e58642f6803f004609543ab882f22f20724396404fac3200fc26a802304aa0c5433c82bd122621c41638691172e009e013814a8047008c01fc0410019008e26d8023274600c606f88408047136c0119255108200040188703001900c626d80de8047008c01f80310d2a013c15b801a809f0adc000814b008200341978043180501063818000807f136c075801300021a9415b814b003600f60f591730c360c4401f807b017100c630380ad05f22e4a011c4db0bda181c00083f52be250641c384b327261a5434888372c020b3c01192a7029607142b8859b004e02a458e4027800207aca9693fd043e088200fc085049602aa005c05700310006000800b051a00c4084854b0d12181c2f6820d288a590c16384c909b6007c041893b14e62ce45cb8067247218841c291a1029620dc41a80270f7e1eec254957480170a3401880010c0e042400582f92d0e20bc8bc820d24d22e8417f80832472217c60f400b851a000453e82c7001500c6146800100620b3c00540318002002c011c2c70035002e2a5800a803f020c49b400b8002181c084820d27ba1b9ca22926909b60bfc0418bcd034a106a000c001019e000406e810902060a34b438835105e1eec8de8023003e029ca8e8d79005e117400540238f76)) (q (ReplayFast.packedGroup 5 0x141c1e0800b001e1ba492a81c9058e052c0f981dd038e15c411e894080170004004800d000e20e438785090a0e036441791bd106a1eec3e487b903820a340018027001600549eb880b104e2074ae682610646082c0bb816d025a4c3c136833e802b00040e0846f016e5984040400b800a031405f966100b9002600080050382003400e8ca0800f000400381c101da003400284d3003212e4002800d09a6031405f805d04ba21cc2fd821903161c42003c4d50019000e00081c1019e0004002801501620704006847f003a001c0b09235000600240af4007800200740e0800508fe005405884c9001a008c206802102d2130c0098c9b0306001c1d2811501f633dc034822f003e0f0c6c780010382003414692f50bf220d43e487bb004a006c00595cd01e9009600080050382003400783772a5623ec9af8ba0803b000400281c1003a0032010c005002a02c4006949d119e0082011d1fb02ce00860308120803f00040d794ad026601bc11f825f074a076a00ec0e706ee01fa00ac001000a070400681070002008406e81c101da007c0ac81610292001400680f5003a48d400a802301ca467c3c08835014e051c0624023800200140e0800d09e6012448484370266584a010c00d003e052426a878900020704146800d003e1354002923500422e845ca845f08fe0cca010c00d09aa0014a9582cd0bf6045c7f6400b800200140e0800a803f00040e080cf000a0434078800d0182041c09380fb011204cc0c94005ac320012008c011058600ba00ec087018e491c042401b805e00cc92380ca802f00040e080ed001a20fc8cf8032800b003400e801709aa1a2400f802100360b1c37488470e1e0014236850706560abc12a40058046007400b801b0042007c0028689001a135416386e910861ee401288470e1e1eec13b88db04aa0034232920712e207842844025808e0952011c017001a135403c801b8042007c00e80170d12003426a80050cde03f43dd8023003629ca011c93b126e1a2400684d504ee095459e8073240e07bc4b84021803e005c00681f9003a1a2426a80050cde4ea453785fb2616576c41781c922f202cc012401b803e007400b8689001a1354a9484830036182c0a592390009007e18a800c802f003418a8001000a005c052809b01a600740e0800d08760d2404c9239012a007c0268a3f01ee019200fc001003a005c002809b014a10ec04c9239012a1a2c0d580010382029404d834910721c3c41791bd106a1eec21d80990cde003412a8465007608f200bc001003a19bc00684cf095e007c05080a3005e23fc93c846524c61f9441185070782005c02881f30296) (q (ReplayFast.packedGroup 2 0x48c01b8017043217ec5db882f029246f40988011242d000e00081c1000a0024001800d0976004c1468007001e002c8cf85fb105e508c8bc860b0dd20b1c0e4814b0d5e00f2005c00d001212e4525837714dd002600081c1069200040e0828d0012001c0018005001a20dc41a882f10724a9c3dd91790e1e) (ReplayFast.packedGroup 0 0x81a7000200340048315097612e400980030252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30413 : (runProg 6 (evenMask 217) (s30413,get4 s30413 0) p30413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s30413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,Z7281,(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z4671,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),(R (R Z5544 u93 93) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2785 117),(R Z6501 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4185 u86 86),(R (R Z7440 u80 80) u92 92),(R u68 Z167 68)⟩,⟨Z1348,(R Z5129 u86 86),Z1348,Z1348⟩,⟨(R Z2290 u106 106),(R Z5757 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z6779 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4324,(R (R Z7655 u88 88) u95 95),(R u65 Z431 65)⟩,⟨(R Z1764 u106 106),Z5282,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2467,Z5853,Z2467,Z2467⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z6941 u80 80),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4500,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1963,(R Z5405 u90 90),Z1963,Z1963⟩,⟨Z2674,(R Z6234 u80 80),Z2674,Z2674⟩,⟨Z3583,(R Z7139 u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,Z7317,(R u65 Z24 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4700,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2162,(R Z5565 u93 93),Z2162,Z2162⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6590 u95 95),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4226,(R Z7470 u80 80),(R u65 Z208 65)⟩,⟨Z1398,(R Z5164 u86 86),Z1398,Z1398⟩,⟨Z2344,(R Z5778 u106 106),Z2344,Z2344⟩,⟨(R u121 Z3027 121),(R Z6821 u88 88),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4358,(R Z7708 u92 92),(R Z540 u79 79)⟩,⟨(R u4 Z1828 4),(R (R Z5317 u90 90) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2502 u80 80),Z6002,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3373,(R Z7004 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R Z4568 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 Z2010 103),(R Z5428 u93 93),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2701,(R Z6298 u80 80),Z2701,Z2701⟩,⟨Z3639,Z7184,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,Z7378,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5070 u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2223,(R Z5663 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2920 57),Z6658,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4257 u90 90) u93 93),(R Z7517 u92 92),(R Z304 u39 39)⟩,⟨Z1566,(R Z5187 u86 86),Z1566,Z1566⟩,⟨(R u78 Z2378 78),Z5802,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3083 128),Z6875,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4394 u93 93),(R Z7784 u95 95),(R u68 Z574 68)⟩,⟨(R u68 Z1864 68),(R (R Z5337 u90 90) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,Z6094,Z2598,Z2598⟩,⟨Z3470,Z7039,Z3470,Z3470⟩⟩,⟨⟨Z879,Z4600,Z879,Z879⟩,⟨Z2030,Z5477,Z2030,Z2030⟩,⟨(R u53 Z2729 53),(R Z6336 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,Z7209,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4143 u86 86),(R Z7408 u80 80),(R u4 Z147 4)⟩,⟨(R u57 Z1248 57),(R Z5094 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z5683,Z2249,Z2249⟩,⟨(R u121 Z2940 121),(R Z6722 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4287 u90 90),(R Z7583 u92 92),(R u68 Z373 68)⟩,⟨Z1712,(R Z5226 u93 93),Z1712,Z1712⟩,⟨(R u103 Z2429 103),Z5827,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z6913,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4420 u93 93),Z7833,(R u94 (R u78 Z688 78) 94)⟩,⟨Z1926,(R (R Z5381 u90 90) u106 106),Z1926,Z1926⟩,⟨Z2639,(R Z6174 u80 80),Z2639,Z2639⟩,⟨Z3530,(R Z7078 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z944,Z4638,Z944,Z944⟩,⟨(R u103 Z2062 103),Z5498,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2749 117),(R Z6406 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3756,(R Z7246 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z7287,(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4678,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2138,(R (R Z5548 u93 93) u106 106),Z2138,Z2138⟩,⟨(R u53 Z2810 53),(R Z6512 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4190 u90 90),(R (R Z7454 u80 80) u95 95),(R u68 Z171 68)⟩,⟨Z1363,(R Z5137 u86 86),Z1363,Z1363⟩,⟨(R Z2294 u106 106),(R Z5763 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z6784 u80 80) u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4338,(R Z7671 u88 88),(R Z461 u14 14)⟩,⟨Z1789,Z5291,Z1789,Z1789⟩,⟨(R Z2477 u64 64),Z5861,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3317,(R Z6950 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z720 15),Z4510,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1968,(R Z5411 u90 90),Z1968,Z1968⟩,⟨Z2679,(R Z6250 u92 92),Z2679,Z2679⟩,⟨Z3591,(R Z7143 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R Z7337 u88 88),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z4708,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2198,(R Z5569 u93 93),Z2198,Z2198⟩,⟨(R Z2880 u64 64),Z6606,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4236,(R Z7475 u80 80),(R u65 Z218 65)⟩,⟨Z1410,(R Z5169 u86 86),Z1410,Z1410⟩,⟨Z2348,(R Z5783 u106 106),Z2348,Z2348⟩,⟨(R u121 Z3037 121),(R Z6850 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4374 u93 93),(R Z7718 u92 92),(R Z545 u79 79)⟩,⟨(R u4 Z1836 4),(R Z5321 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6018,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z7009,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R Z4576 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2014 103),Z5446,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2713,(R (R Z6314 u80 80) u95 95),Z2713,Z2713⟩,⟨Z3647,(R Z7189 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7385,Z88⟩,⟨(R Z1181 u95 95),(R (R Z5076 u86 86) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,(R Z5667 u106 106),Z2230,Z2230⟩,⟨(R u57 Z2927 57),Z6673,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z334,(R Z4266 u90 90),(R Z7536 u95 95),Z334⟩,⟨(R u15 Z1570 15),(R (R Z5198 u90 90) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2401,Z5807,Z2401,Z2401⟩,⟨(R u128 Z3090 128),(R Z6886 u80 80),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z599,(R Z4401 u93 93),(R Z7789 u95 95),Z599⟩,⟨(R u53 Z1888 53),(R Z5355 u90 90),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2607,(R Z6122 u88 88),Z2607,Z2607⟩,⟨Z3483,Z7048,Z3483,Z3483⟩⟩,⟨⟨Z888,Z4608,Z888,Z888⟩,⟨Z2046,Z5482,Z2046,Z2046⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6344 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3719,Z7222,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4161 u86 86),(R Z7420 u80 80),(R u4 Z154 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5099 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z5690,Z2256,Z2256⟩,⟨(R u121 Z2944 121),Z6734,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4294 u90 90),(R Z7601 u95 95),(R u1 Z392 1)⟩,⟨Z1724,(R Z5230 u93 93),Z1724,Z1724⟩,⟨Z2439,Z5832,Z2439,Z2439⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6920 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4478,Z7838,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1939,(R Z5386 u90 90),Z1939,Z1939⟩,⟨Z2661,Z6202,Z2661,Z2661⟩,⟨Z3546,Z7089,Z3546,Z3546⟩⟩,⟨⟨Z958,Z4647,Z958,Z958⟩,⟨Z2070,Z5507,Z2070,Z2070⟩,⟨Z2753,Z6430,Z2753,Z2753⟩,⟨Z3763,(R Z7260 u95 95),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R (R Z7298 u80 80) u95 95),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),Z4683,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2149,(R Z5554 u93 93),Z2149,Z2149⟩,⟨(R u117 Z2833 117),(R Z6526 u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z175,(R Z4199 u93 93),(R (R Z7458 u80 80) u95 95),Z175⟩,⟨Z1387,(R (R Z5151 u86 86) u106 106),Z1387,Z1387⟩,⟨(R Z2316 u61 61),(R Z5768 u106 106),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3010 57),(R Z6788 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4344,(R Z7678 u88 88),(R u78 Z467 78)⟩,⟨(R u103 Z1803 103),Z5295,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2483 128),Z5870,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3341,(R Z6975 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z724 15),(R Z4556 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1973,(R Z5419 u93 93),Z1973,Z1973⟩,⟨Z2684,Z6270,Z2684,Z2684⟩,⟨Z3596,Z7160,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7348 u92 92),(R u65 Z32 65)⟩,⟨Z1130,Z4720,Z1130,Z1130⟩,⟨Z2214,(R Z5574 u93 93),Z2214,Z2214⟩,⟨Z2891,Z6620,Z2891,Z2891⟩⟩,⟨⟨(R Z249 u14 14),Z4242,(R Z7480 u80 80),(R Z249 u14 14)⟩,⟨Z1459,(R Z5174 u86 86),Z1459,Z1459⟩,⟨Z2353,Z5792,Z2353,Z2353⟩,⟨(R u121 Z3041 121),Z6857,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4384 u93 93) u106 106),(R Z7727 u92 92),(R u4 Z554 4)⟩,⟨(R u68 Z1851 68),(R Z5326 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6038,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,Z7020,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R Z4586 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2022 103),(R Z5465 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2717,(R Z6322 u80 80),Z2717,Z2717⟩,⟨Z3677,(R Z7194 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4122 u86 86),Z7390,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),(R (R Z5083 u86 86) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z5672,Z2238,Z2238⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4275 u90 90) u106 106),Z7546,(R u4 Z345 4)⟩,⟨(R Z1575 u32 32),(R Z5208 u93 93),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2407,Z5813,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6903,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z619,(R Z4406 u93 93),Z7805,Z619⟩,⟨(R u117 Z1905 117),(R Z5360 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,Z6146,Z2611,Z2611⟩,⟨Z3493,Z7065,Z3493,Z3493⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4619,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2052 u39 39),Z5488,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2740 117),(R Z6366 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,(R (R Z7229 u88 88) u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4166 u86 86),(R (R Z7428 u80 80) u88 88),(R u68 Z159 68)⟩,⟨(R Z1310 u30 30),(R (R Z5106 u86 86) u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2266,Z5701,Z2266,Z2266⟩,⟨(R u57 Z2948 57),(R Z6755 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4302 u90 90),Z7616,(R u65 Z415 65)⟩,⟨Z1735,(R Z5248 u106 106),Z1735,Z1735⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨(R u128 Z3245 128),Z6929,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4486,Z7849,(R u15 Z708 15)⟩,⟨Z1948,(R Z5393 u90 90),Z1948,Z1948⟩,⟨Z2666,Z6213,Z2666,Z2666⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩,⟨⟨Z967,Z4652,Z967,Z967⟩,⟨Z2083,(R Z5525 u93 93),Z2083,Z2083⟩,⟨(R u53 Z2757 53),(R (R Z6458 u88 88) u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3780,Z7266,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R Z7304 u80 80),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z4692,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2157,(R Z5559 u93 93),Z2157,Z2157⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6582 u95 95),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4218,(R Z7464 u80 80),(R u1 Z182 1)⟩,⟨(R Z1391 u92 92),(R Z5158 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2321 u61 61),(R Z5773 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z3014 57),(R Z6794 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,Z4353,(R (R Z7701 u92 92) u95 95),Z517⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨Z2491,(R Z5982 u88 88),Z2491,Z2491⟩,⟨Z3355,(R Z6985 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z767 15),(R Z4562 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u103 Z2004 103),(R Z5424 u93 93),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2693,Z6282,Z2693,Z2693⟩,⟨Z3629,(R Z7176 u88 88),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7366 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,Z4728,Z1153,Z1153⟩,⟨Z2219,(R Z5580 u93 93),Z2219,Z2219⟩,⟨(R u57 Z2914 57),Z6638,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4252,(R Z7486 u80 80),(R u78 Z263 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5179 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 Z2360 62),Z5797,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3073 u64 64),Z6865,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4390 u93 93),(R Z7777 u95 95),(R u4 Z561 4)⟩,⟨(R u68 Z1859 68),(R (R Z5332 u90 90) u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z6074,Z2576,Z2576⟩,⟨Z3420,Z7029,Z3420,Z3420⟩⟩,⟨⟨Z869,Z4592,Z869,Z869⟩,⟨(R u103 Z2026 103),(R Z5472 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2724 53),(R Z6330 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R Z7198 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4131 u86 86),(R (R Z7399 u80 80) u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R (R Z5088 u86 86) u93 93),Z1235,Z1235⟩,⟨Z2242,Z5679,Z2242,Z2242⟩,⟨(R u121 Z2936 121),Z6702,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4282 u90 90),(R (R Z7567 u88 88) u92 92),(R u4 Z352 4)⟩,⟨(R u65 Z1689 65),Z5219,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2414 15),Z5819,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6909,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4412 u93 93),Z7818,(R u94 (R u78 Z684 78) 94)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5375 u90 90) u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2634,Z6158,Z2634,Z2634⟩,⟨Z3501,(R (R Z7073 u80 80) u95 95),Z3501,Z3501⟩⟩,⟨⟨Z938,Z4630,Z938,Z938⟩,⟨(R u103 Z2058 103),Z5493,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2744 117),Z6382,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,(R (R Z7239 u92 92) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4174 u86 86),(R (R Z7432 u80 80) u88 88),(R u68 Z163 68)⟩,⟨Z1343,(R (R Z5110 u86 86) u93 93),Z1343,Z1343⟩,⟨Z2275,(R Z5753 u106 106),Z2275,Z2275⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6761,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u93 93),(R (R Z7638 u88 88) u92 92),(R u65 Z424 65)⟩,⟨(R Z1760 u106 106),(R Z5270 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2459,Z5846,Z2459,Z2459⟩,⟨(R u128 Z3298 128),(R (R Z6937 u80 80) u95 95),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4494,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1952,(R Z5400 u90 90),Z1952,Z1952⟩,⟨Z2670,Z6222,Z2670,Z2670⟩,⟨Z3572,(R Z7122 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z973 4),Z4658,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2102 57),(R Z5529 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6478 u88 88),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3786,Z7272,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,Z7283,(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4672,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2126 121),(R (R Z5545 u93 93) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,(R Z6502 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z168 68),(R Z4186 u86 86),(R (R Z7441 u80 80) u92 92),(R u68 Z168 68)⟩,⟨Z1349,(R Z5131 u86 86),Z1349,Z1349⟩,⟨(R Z2291 u106 106),(R Z5758 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2974 121),(R Z6780 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z436,(R Z4330 u106 106),(R (R Z7656 u88 88) u95 95),Z436⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨Z2469,Z5854,Z2469,Z2469⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z6942 u80 80),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4502,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1964,(R Z5407 u90 90),Z1964,Z1964⟩,⟨Z2675,(R Z6236 u80 80),Z2675,Z2675⟩,⟨Z3585,(R Z7140 u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z7329,(R u65 Z25 65)⟩,⟨Z1079,Z4705,Z1079,Z1079⟩,⟨Z2189,(R Z5566 u93 93),Z2189,Z2189⟩,⟨Z2859,(R Z6592 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z212 65),Z4227,(R Z7471 u80 80),(R u65 Z212 65)⟩,⟨Z1403,(R Z5165 u86 86),Z1403,Z1403⟩,⟨Z2345,(R Z5779 u106 106),Z2345,Z2345⟩,⟨(R u121 Z3028 121),(R Z6823 u88 88),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4365,(R Z7712 u92 92),(R Z541 u79 79)⟩,⟨(R u4 Z1831 4),(R Z5318 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3375,(R Z7005 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4570 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 Z2011 103),(R Z5430 u93 93),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2703,(R (R Z6302 u80 80) u88 88),Z2703,Z2703⟩,⟨Z3641,Z7185,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,Z7380,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1178 u88 88),(R Z5072 u86 86),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2224,(R Z5664 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2921 57),Z6660,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4258 u90 90) u93 93),(R Z7520 u92 92),(R u103 Z317 103)⟩,⟨(R u15 Z1567 15),(R Z5189 u86 86),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u78 Z2383 78),Z5803,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3084 128),Z6878,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4395 u93 93),(R Z7785 u95 95),(R u68 Z581 68)⟩,⟨Z1865,(R (R Z5339 u90 90) u93 93),Z1865,Z1865⟩,⟨Z2599,Z6106,Z2599,Z2599⟩,⟨Z3471,(R Z7042 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z882,Z4602,Z882,Z882⟩,⟨Z2041,Z5478,Z2041,Z2041⟩,⟨(R u53 Z2731 53),(R Z6338 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3713,Z7210,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4150 u86 86) u106 106),(R (R Z7412 u80 80) u92 92),(R u4 Z151 4)⟩,⟨(R u57 Z1254 57),(R Z5095 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2253,Z5684,Z2253,Z2253⟩,⟨(R u121 Z2941 121),Z6724,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z4288 u90 90),(R Z7584 u92 92),(R (R Z384 u80 80) u88 88)⟩,⟨Z1715,(R Z5227 u93 93),Z1715,Z1715⟩,⟨(R u103 Z2432 103),Z5828,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3211,Z6914,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4474 u106 106),Z7834,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1928,(R Z5382 u90 90),Z1928,Z1928⟩,⟨Z2649,(R Z6176 u80 80),Z2649,Z2649⟩,⟨Z3531,(R Z7079 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z948,Z4640,Z948,Z948⟩,⟨(R u103 Z2064 103),Z5502,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2750 117),(R Z6414 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3758,(R Z7257 u95 95),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z7288,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4679,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2140,(R (R Z5550 u93 93) u106 106),Z2140,Z2140⟩,⟨(R u53 Z2817 53),(R Z6514 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4194,(R (R Z7455 u80 80) u95 95),(R u68 Z172 68)⟩,⟨Z1364,(R (R Z5148 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2295,(R Z5764 u106 106),Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R Z6785 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4340,(R Z7673 u88 88),(R Z462 u14 14)⟩,⟨(R Z1790 u39 39),Z5292,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2478 u64 64),Z5863,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3321,Z6952,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z721 15),Z4511,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1969,(R Z5412 u90 90),Z1969,Z1969⟩,⟨Z2680,(R Z6258 u95 95),Z2680,Z2680⟩,⟨Z3593,Z7152,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7338 u88 88),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),Z4717,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2210,(R Z5571 u93 93),Z2210,Z2210⟩,⟨(R Z2881 u64 64),Z6610,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z4238,(R Z7476 u80 80),(R u65 Z219 65)⟩,⟨(R Z1415 u32 32),(R Z5171 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2349,(R Z5785 u106 106),Z2349,Z2349⟩,⟨(R u121 Z3038 121),(R Z6851 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z546,(R Z4376 u93 93),(R Z7720 u92 92),Z546⟩,⟨(R u4 Z1837 4),(R Z5322 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6020,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,Z7013,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4578 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2016 103),Z5447,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2714,(R (R Z6316 u80 80) u95 95),Z2714,Z2714⟩,⟨Z3649,(R (R Z7190 u80 80) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3915,Z7386,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,(R (R (R Z5078 u86 86) u90 90) u106 106),Z1186,Z1186⟩,⟨Z2233,(R Z5668 u106 106),Z2233,Z2233⟩,⟨(R u57 Z2928 57),Z6674,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4267 u90 90),(R Z7537 u95 95),(R u4 Z335 4)⟩,⟨Z1571,(R Z5201 u90 90),Z1571,Z1571⟩,⟨Z2402,Z5808,Z2402,Z2402⟩,⟨Z3092,(R Z6892 u95 95),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z612 15),(R Z4402 u93 93),(R Z7791 u95 95),(R u15 Z612 15)⟩,⟨(R u53 Z1891 53),(R Z5356 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,(R Z6126 u92 92),Z2608,Z2608⟩,⟨Z3488,Z7050,Z3488,Z3488⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4610,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2047,Z5484,Z2047,Z2047⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,Z7223,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4162 u86 86),(R Z7421 u80 80),(R u4 Z156 4)⟩,⟨Z1290,(R Z5101 u86 86),Z1290,Z1290⟩,⟨Z2258,Z5692,Z2258,Z2258⟩,⟨(R u121 Z2945 121),(R Z6736 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4295 u90 90),(R Z7602 u95 95),(R u1 Z395 1)⟩,⟨Z1726,(R Z5231 u93 93),Z1726,Z1726⟩,⟨(R u103 Z2441 103),Z5834,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6923 u95 95),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4480,Z7843,(R (R u78 Z700 78) u80 80)⟩,⟨Z1942,(R Z5387 u90 90),Z1942,Z1942⟩,⟨Z2662,Z6206,Z2662,Z2662⟩,⟨Z3547,Z7090,Z3547,Z3547⟩⟩,⟨⟨Z961,Z4648,Z961,Z961⟩,⟨Z2071,(R (R Z5522 u93 93) u106 106),Z2071,Z2071⟩,⟨(R u53 Z2754 53),Z6434,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3775,(R Z7261 u95 95),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R Z7301 u80 80),(R u1 Z16 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4689,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2151,(R Z5555 u93 93),Z2151,Z2151⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6570 u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4206,(R (R Z7459 u80 80) u95 95),(R u1 Z176 1)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5153 u86 86) u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2318 u61 61),(R Z5769 u106 106),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3011 57),(R Z6789 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4346,(R Z7679 u88 88),(R (R Z490 u90 90) u106 106)⟩,⟨Z1805,Z5297,Z1805,Z1805⟩,⟨Z2485,Z5958,Z2485,Z2485⟩,⟨Z3351,(R Z6978 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z725 15),(R Z4558 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1974,(R (R Z5421 u93 93) u106 106),Z1974,Z1974⟩,⟨Z2689,Z6272,Z2689,Z2689⟩,⟨Z3610,Z7164,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7350 u92 92),(R u65 Z33 65)⟩,⟨Z1134,Z4725,Z1134,Z1134⟩,⟨Z2215,(R Z5576 u93 93),Z2215,Z2215⟩,⟨Z2897,Z6622,Z2897,Z2897⟩⟩,⟨⟨(R Z250 u14 14),Z4244,(R Z7481 u80 80),(R Z250 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5175 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 Z2354 62),Z5793,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3052,Z6860,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z555 4),(R Z4386 u93 93),(R Z7730 u92 92),(R u4 Z555 4)⟩,⟨(R u68 Z1853 68),(R (R Z5328 u90 90) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6042 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7023,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R Z4587 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2023 103),(R Z5466 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2718,(R Z6324 u80 80),Z2718,Z2718⟩,⟨Z3690,(R Z7195 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4125 u86 86) u90 90),Z7392,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1205,(R (R Z5084 u86 86) u90 90),Z1205,Z1205⟩,⟨Z2239,Z5673,Z2239,Z2239⟩,⟨(R u121 Z2933 121),Z6690,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4276 u90 90) u106 106),Z7549,(R u4 Z346 4)⟩,⟨(R u1 Z1663 1),Z5214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2408 15),Z5815,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6905 u88 88),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4407 u93 93),Z7809,(R u78 Z632 78)⟩,⟨(R u117 Z1907 117),(R Z5362 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3495,(R Z7068 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4620,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z2053 u39 39),Z5489,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2741 117),Z6370,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3730,(R Z7232 u88 88),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4167 u86 86),(R (R Z7429 u80 80) u88 88),(R u68 Z160 68)⟩,⟨(R Z1311 u30 30),(R (R Z5107 u86 86) u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2267,Z5702,Z2267,Z2267⟩,⟨(R u57 Z2949 57),Z6756,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4309 u90 90),Z7620,(R u65 Z418 65)⟩,⟨Z1736,Z5250,Z1736,Z1736⟩,⟨Z2455,Z5842,Z2455,Z2455⟩,⟨(R Z3263 u95 95),(R Z6932 u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u15 Z709 15),Z4487,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1949,(R Z5394 u90 90),Z1949,Z1949⟩,⟨Z2667,Z6217,Z2667,Z2667⟩,⟨Z3566,(R (R Z7107 u88 88) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z968,Z4654,Z968,Z968⟩,⟨(R u57 Z2086 57),(R Z5526 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6462 u88 88),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3782,Z7267,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R Z7305 u80 80),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z4694,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2158,(R Z5561 u93 93),Z2158,Z2158⟩,⟨(R u117 Z2845 117),(R Z6585 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4220,(R Z7465 u80 80),(R u65 Z202 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5159 u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2325,(R Z5774 u106 106),Z2325,Z2325⟩,⟨(R u57 Z3015 57),Z6814,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z522,Z4354,(R (R Z7702 u92 92) u95 95),Z522⟩,⟨(R u4 Z1822 4),Z5311,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2492 128),(R Z5986 u92 92),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3357,(R Z6990 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4563 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z2007 103),(R Z5425 u93 93),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2694,Z6284,Z2694,Z2694⟩,⟨Z3633,(R Z7179 u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R Z7367 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1167,(R Z5058 u86 86),Z1167,Z1167⟩,⟨Z2220,(R Z5581 u93 93),Z2220,Z2220⟩,⟨(R u57 Z2916 57),Z6646,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4253 u90 90),(R (R Z7501 u88 88) u92 92),(R u78 Z269 78)⟩,⟨(R Z1473 u61 61),(R Z5180 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2362 62),Z5798,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3074 u64 64),Z6869,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4391 u93 93),(R Z7779 u95 95),(R u4 Z563 4)⟩,⟨(R u68 Z1860 68),(R (R Z5333 u90 90) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,Z6078,Z2581,Z2581⟩,⟨Z3422,Z7031,Z3422,Z3422⟩⟩,⟨⟨Z871,Z4594,Z871,Z871⟩,⟨(R u103 Z2027 103),Z5473,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2725 53),(R Z6332 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3703,(R Z7199 u80 80),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4133 u86 86) u93 93),(R (R Z7402 u80 80) u95 95),(R u4 Z144 4)⟩,⟨(R u57 Z1239 57),(R Z5090 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z5680,Z2243,Z2243⟩,⟨(R u121 Z2937 121),Z6704,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4283 u90 90),(R Z7571 u88 88),(R u4 Z353 4)⟩,⟨(R u65 Z1692 65),Z5221,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2417 15),Z5820,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),Z6910,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4417 u93 93),Z7820,(R u78 Z685 78)⟩,⟨(R u117 Z1914 117),(R (R Z5377 u90 90) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z6160,Z2635,Z2635⟩,⟨Z3503,(R Z7074 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z940,Z4632,Z940,Z940⟩,⟨(R u103 Z2059 103),Z5494,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2745 117),Z6386,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,(R Z7242 u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4175 u86 86),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u68 Z164 68)⟩,⟨Z1344,(R (R Z5111 u86 86) u93 93),Z1344,Z1344⟩,⟨Z2276,(R Z5754 u106 106),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6773,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4315 u93 93),(R (R Z7640 u88 88) u92 92),(R u65 Z427 65)⟩,⟨Z1761,(R Z5273 u106 106),Z1761,Z1761⟩,⟨Z2461,Z5847,Z2461,Z2461⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6938 u80 80),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4496,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1954,(R Z5402 u90 90),Z1954,Z1954⟩,⟨Z2671,Z6224,Z2671,Z2671⟩,⟨Z3575,(R Z7123 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z976 4),Z4660,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2105,(R Z5531 u93 93),Z2105,Z2105⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6482 u88 88),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3787,Z7275,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,Z7284,(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2128 121),(R (R Z5546 u93 93) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2807 53),(R Z6506 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4187 u86 86),(R (R Z7442 u80 80) u92 92),(R u68 Z169 68)⟩,⟨Z1358,(R Z5132 u86 86),Z1358,Z1358⟩,⟨(R Z2292 u106 106),(R Z5760 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z6781 u80 80) u88 88),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z450,(R Z4332 u106 106),(R (R Z7657 u88 88) u95 95),Z450⟩,⟨(R Z1787 u39 39),Z5285,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2472,Z5856,Z2472,Z2472⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6943 u80 80),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z718 15),Z4504,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1965,(R Z5408 u90 90),Z1965,Z1965⟩,⟨Z2677,Z6238,Z2677,Z2677⟩,⟨Z3586,(R Z7141 u95 95),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R (R Z7332 u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z1082,Z4706,Z1082,Z1082⟩,⟨Z2194,(R Z5567 u93 93),Z2194,Z2194⟩,⟨Z2865,(R Z6594 u95 95),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z213 65),Z4228,(R Z7472 u80 80),(R u65 Z213 65)⟩,⟨Z1404,(R Z5166 u86 86),Z1404,Z1404⟩,⟨Z2346,(R Z5780 u106 106),Z2346,Z2346⟩,⟨(R u121 Z3029 121),(R Z6826 u88 88),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z543,Z4366,(R Z7715 u92 92),Z543⟩,⟨(R u4 Z1833 4),(R Z5319 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6010,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7006 u95 95),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z825 1),(R Z4572 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 Z2012 103),(R Z5444 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2705,(R (R Z6304 u80 80) u88 88),Z2705,Z2705⟩,⟨Z3642,Z7186,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,Z7383,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5073 u86 86) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2225,(R Z5665 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2922 57),Z6664,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4259 u90 90) u93 93),(R Z7534 u95 95),(R u103 Z323 103)⟩,⟨Z1568,(R Z5191 u86 86),Z1568,Z1568⟩,⟨(R u78 Z2389 78),Z5804,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3086,Z6879,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z587 68),(R Z4396 u93 93),(R Z7787 u95 95),(R u68 Z587 68)⟩,⟨Z1871,(R (R Z5353 u90 90) u106 106),Z1871,Z1871⟩,⟨Z2600,(R Z6110 u80 80),Z2600,Z2600⟩,⟨Z3472,(R Z7044 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z885,Z4604,Z885,Z885⟩,⟨Z2042,Z5480,Z2042,Z2042⟩,⟨(R u53 Z2732 53),(R Z6340 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3716,Z7212,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4152 u86 86) u106 106),(R (R Z7414 u80 80) u95 95),(R u4 Z152 4)⟩,⟨(R u121 Z1276 121),(R Z5097 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5686,Z2254,Z2254⟩,⟨(R u121 Z2942 121),Z6727,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4290 u90 90),(R Z7586 u92 92),Z387⟩,⟨Z1718,(R Z5228 u93 93),Z1718,Z1718⟩,⟨(R u103 Z2435 103),Z5829,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6915,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4475 u106 106),Z7835,(R u78 Z696 78)⟩,⟨Z1935,(R Z5383 u90 90),Z1935,Z1935⟩,⟨Z2658,(R Z6186 u88 88),Z2658,Z2658⟩,⟨Z3534,(R Z7080 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z954,Z4645,Z954,Z954⟩,⟨(R u103 Z2065 103),Z5503,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2751 117),Z6418,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3759,(R Z7258 u95 95),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z7290,(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4680,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2145,(R Z5551 u93 93),Z2145,Z2145⟩,⟨(R u53 Z2819 53),(R Z6518 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4197 u93 93),(R (R Z7456 u80 80) u95 95),(R u68 Z173 68)⟩,⟨Z1365,(R (R Z5149 u86 86) u106 106),Z1365,Z1365⟩,⟨Z2310,(R Z5765 u106 106),Z2310,Z2310⟩,⟨(R u57 Z3002 57),(R Z6786 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z464,Z4342,(R Z7674 u88 88),Z464⟩,⟨(R Z1791 u39 39),Z5293,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2480 u64 64),Z5865,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3331,Z6964,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z722 15),Z4512,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1971,(R Z5414 u90 90),Z1971,Z1971⟩,⟨Z2681,(R Z6260 u95 95),Z2681,Z2681⟩,⟨Z3594,Z7155,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7339 u88 88),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),Z4718,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2212,(R Z5572 u93 93),Z2212,Z2212⟩,⟨(R Z2883 u64 64),Z6614,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z225,Z4239,(R Z7477 u80 80),Z225⟩,⟨(R Z1419 u32 32),(R Z5172 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2350,(R Z5787 u106 106),Z2350,Z2350⟩,⟨(R u121 Z3039 121),(R Z6852 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4381 u93 93) u106 106),(R Z7723 u92 92),(R u4 Z548 4)⟩,⟨(R u4 Z1838 4),(R Z5323 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6022,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7014,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),(R Z4580 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2018 103),Z5448,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2715,(R Z6318 u80 80),Z2715,Z2715⟩,⟨Z3651,(R (R Z7191 u80 80) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3938,Z7388,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1195,(R (R Z5081 u86 86) u90 90),Z1195,Z1195⟩,⟨Z2236,(R Z5669 u106 106),Z2236,Z2236⟩,⟨(R (R u57 Z2929 57) u61 61),Z6678,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4268 u90 90),Z7541,(R u4 Z339 4)⟩,⟨(R u15 Z1572 15),(R Z5205 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2404,Z5810,Z2404,Z2404⟩,⟨(R u128 Z3095 128),Z6901,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4403 u93 93),(R Z7792 u95 95),(R u15 Z615 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5358 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2609,(R Z6134 u95 95),Z2609,Z2609⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩,⟨⟨(R Z913 u86 86),Z4612,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2050,Z5485,Z2050,Z2050⟩,⟨(R u117 Z2738 117),(R Z6354 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3725,Z7224,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4163 u86 86),(R (R (R Z7423 u80 80) u88 88) u92 92),(R u4 Z157 4)⟩,⟨Z1291,(R (R Z5103 u86 86) u93 93),Z1291,Z1291⟩,⟨Z2259,Z5698,Z2259,Z2259⟩,⟨Z2946,Z6743,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z396 1),(R Z4298 u90 90),Z7609,(R u1 Z396 1)⟩,⟨Z1729,(R Z5232 u93 93),Z1729,Z1729⟩,⟨(R u103 Z2444 103),Z5836,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3237 u61 61),Z6926,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z706 15),Z4482,Z7844,(R u15 Z706 15)⟩,⟨Z1945,(R Z5389 u90 90),Z1945,Z1945⟩,⟨Z2663,Z6210,Z2663,Z2663⟩,⟨Z3548,Z7091,Z3548,Z3548⟩⟩,⟨⟨Z964,Z4650,Z964,Z964⟩,⟨Z2072,(R Z5523 u93 93),Z2072,Z2072⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6442,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3776,(R Z7262 u95 95),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7302 u80 80),(R u1 Z17 1)⟩,⟨Z1023,Z4690,Z1023,Z1023⟩,⟨Z2154,(R Z5556 u93 93),Z2154,Z2154⟩,⟨(R u117 Z2836 117),(R Z6578 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4214 u106 106),(R Z7462 u80 80),(R u1 Z180 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5156 u86 86) u106 106),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2319 u61 61),(R Z5770 u106 106),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u57 Z3012 57),(R Z6790 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,Z4350,(R Z7682 u88 88),Z493⟩,⟨(R u103 Z1808 103),Z5302,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2486 128),(R Z5970 u80 80),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3352,(R Z6979 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4560 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1975,(R Z5422 u93 93),Z1975,Z1975⟩,⟨Z2690,Z6274,Z2690,Z2690⟩,⟨Z3613,Z7165,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7364 u95 95),(R u65 Z34 65)⟩,⟨Z1135,Z4726,Z1135,Z1135⟩,⟨Z2216,(R Z5577 u93 93),Z2216,Z2216⟩,⟨(R u128 Z2902 128),Z6630,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z251,Z4250,(R Z7483 u80 80),Z251⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5177 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 Z2356 62),Z5795,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3061,Z6861,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z557 4),(R Z4388 u93 93),(R Z7769 u95 95),(R u4 Z557 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5330 u90 90) u93 93) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,(R Z6054 u88 88),Z2560,Z2560⟩,⟨Z3417,Z7027,Z3417,Z3417⟩⟩,⟨⟨Z859,(R Z4588 u106 106),Z859,Z859⟩,⟨(R u103 Z2024 103),(R Z5467 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2721 53),(R Z6326 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,(R Z7196 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4129 u86 86),Z7393,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1207 u32 32),(R (R Z5085 u86 86) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,Z5676,Z2240,Z2240⟩,⟨(R u121 Z2934 121),Z6692,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4278 u90 90),Z7557,(R u4 Z347 4)⟩,⟨(R u1 Z1674 1),Z5215,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u15 Z2411 15),Z5817,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u62 Z3175 62),(R Z6906 u92 92),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4408 u93 93),Z7810,(R u78 Z634 78)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5373 u90 90) u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2622,Z6150,Z2622,Z2622⟩,⟨Z3498,(R (R Z7070 u80 80) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z917,Z4622,Z917,Z917⟩,⟨(R Z2054 u39 39),Z5490,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2742 117),Z6374,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R Z7234 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4170 u86 86),(R (R Z7430 u80 80) u88 88),(R u68 Z161 68)⟩,⟨(R Z1313 u30 30),(R (R Z5108 u86 86) u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2268,Z5704,Z2268,Z2268⟩,⟨(R u57 Z2950 57),Z6758,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u90 90),Z7624,(R u65 Z421 65)⟩,⟨Z1744,(R Z5268 u106 106),Z1744,Z1744⟩,⟨Z2456,Z5843,Z2456,Z2456⟩,⟨(R u128 Z3295 128),(R (R Z6934 u80 80) u88 88),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u15 Z710 15),Z4488,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1950,(R Z5396 u90 90),Z1950,Z1950⟩,⟨Z2668,Z6218,Z2668,Z2668⟩,⟨Z3568,(R Z7113 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z969,Z4655,Z969,Z969⟩,⟨(R u57 Z2089 57),(R Z5527 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2759 53),(R Z6470 u88 88),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3783,Z7268,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z7314,(R u65 Z22 65)⟩,⟨(R u117 Z1062 117),Z4696,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2159,(R Z5562 u93 93),Z2159,Z2159⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6586 u95 95),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4222,(R Z7468 u80 80),(R u65 Z206 65)⟩,⟨(R Z1393 u95 95),(R Z5161 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2334,(R Z5775 u106 106),Z2334,Z2334⟩,⟨Z3024,Z6815,Z3024,Z3024⟩⟩,⟨⟨Z529,Z4355,(R (R Z7703 u92 92) u95 95),Z529⟩,⟨(R u4 Z1825 4),(R (R Z5313 u90 90) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2494 128),(R Z5994 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3359,(R Z7002 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4564 u106 106),Z811,Z811⟩,⟨(R u103 Z2008 103),(R Z5426 u93 93),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2697,Z6286,Z2697,Z2697⟩,⟨Z3635,Z7182,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7368 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1174,(R Z5066 u86 86),Z1174,Z1174⟩,⟨Z2221,(R Z5583 u93 93),Z2221,Z2221⟩,⟨(R u57 Z2917 57),Z6654,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4254 u90 90),(R Z7510 u88 88),(R Z277 u86 86)⟩,⟨Z1564,(R Z5182 u86 86),Z1564,Z1564⟩,⟨(R u62 Z2365 62),Z5799,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3075 u64 64),Z6871,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4392 u93 93),(R Z7782 u95 95),(R u4 Z564 4)⟩,⟨(R u68 Z1862 68),(R (R Z5335 u90 90) u93 93),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z6082,Z2582,Z2582⟩,⟨Z3425,Z7032,Z3425,Z3425⟩⟩,⟨⟨Z875,Z4596,Z875,Z875⟩,⟨(R u103 Z2028 103),Z5474,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2726 53),(R Z6333 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3707,(R Z7200 u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4134 u86 86) u93 93),(R Z7406 u80 80),(R u4 Z145 4)⟩,⟨(R u57 Z1242 57),(R (R Z5092 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z5681,Z2245,Z2245⟩,⟨(R u121 Z2938 121),(R Z6716 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4284 u90 90),(R Z7576 u88 88),(R u68 Z361 68)⟩,⟨(R u65 Z1694 65),(R Z5223 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2420 15),Z5822,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z6911,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4418 u93 93),Z7821,(R u94 (R u78 Z686 78) 94)⟩,⟨(R u117 Z1917 117),(R (R Z5378 u90 90) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2636,Z6162,Z2636,Z2636⟩,⟨Z3505,(R Z7076 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z941,Z4634,Z941,Z941⟩,⟨(R u103 Z2060 103),Z5495,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2747 117),Z6394,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z7244 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4176 u86 86),(R (R Z7438 u80 80) u92 92),(R u68 Z165 68)⟩,⟨Z1346,(R (R Z5112 u86 86) u93 93),Z1346,Z1346⟩,⟨Z2278,(R Z5755 u106 106),Z2278,Z2278⟩,⟨(R u57 Z2954 57),Z6774,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4316 u93 93),(R (R Z7641 u88 88) u92 92),(R u65 Z428 65)⟩,⟨(R Z1762 u106 106),(R Z5274 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2463,Z5849,Z2463,Z2463⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6939 u80 80),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4498,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1961,(R Z5403 u90 90),Z1961,Z1961⟩,⟨Z2672,Z6226,Z2672,Z2672⟩,⟨Z3581,(R Z7124 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z978 4),Z4662,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),(R (R Z5542 u93 93) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2780 117),(R Z6486 u88 88),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3789,Z7279,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3806,Z7285,(R u1 Z10 1)⟩,⟨(R u4 Z987 4),Z4676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2131 u106 106),(R (R Z5547 u93 93) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2808 53),(R Z6510 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4188 u86 86),(R (R Z7453 u80 80) u95 95),(R u68 Z170 68)⟩,⟨Z1359,(R Z5134 u86 86),Z1359,Z1359⟩,⟨Z2293,(R Z5761 u106 106),Z2293,Z2293⟩,⟨Z2999,(R (R Z6782 u80 80) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z456,Z4334,(R Z7669 u88 88),Z456⟩,⟨(R Z1788 u39 39),Z5289,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2475 u64 64),Z5859,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z6944 u80 80),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4509,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1966,(R Z5409 u90 90),Z1966,Z1966⟩,⟨Z2678,(R Z6246 u88 88),Z2678,Z2678⟩,⟨Z3589,(R Z7142 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7334 u88 88) u95 95),(R u65 Z27 65)⟩,⟨Z1088,Z4707,Z1088,Z1088⟩,⟨Z2196,(R Z5568 u93 93),Z2196,Z2196⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),Z4234,(R Z7474 u80 80),(R u65 Z214 65)⟩,⟨Z1409,(R Z5168 u86 86),Z1409,Z1409⟩,⟨Z2347,(R Z5782 u106 106),Z2347,Z2347⟩,⟨(R u121 Z3036 121),(R Z6832 u92 92),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4367,(R Z7716 u92 92),(R Z544 u79 79)⟩,⟨(R u4 Z1834 4),(R Z5320 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6014,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R Z7007 u95 95),Z3378,Z3378⟩⟩,⟨⟨Z833,(R Z4574 u106 106),Z833,Z833⟩,⟨(R u103 Z2013 103),Z5445,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2707,(R (R Z6306 u80 80) u92 92),Z2707,Z2707⟩,⟨Z3644,(R Z7188 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,Z7384,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5074 u86 86) u90 90) u93 93),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2228,(R Z5666 u106 106),Z2228,Z2228⟩,⟨(R u57 Z2926 57),Z6666,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4265 u90 90),(R Z7535 u95 95),(R Z328 u79 79)⟩,⟨(R u15 Z1569 15),(R (R Z5194 u90 90) u93 93),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5806,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u128 Z3089 128),Z6884,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4398 u93 93),(R Z7788 u95 95),(R (R Z595 u80 80) u92 92)⟩,⟨(R u53 Z1879 53),(R Z5354 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,(R Z6112 u80 80),Z2602,Z2602⟩,⟨Z3477,Z7047,Z3477,Z3477⟩⟩,⟨⟨Z887,Z4606,Z887,Z887⟩,⟨Z2044,Z5481,Z2044,Z2044⟩,⟨(R u53 Z2735 53),(R Z6342 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3718,Z7221,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4158 u86 86),(R Z7416 u80 80),(R u4 Z153 4)⟩,⟨(R u121 Z1277 121),(R Z5098 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z5688,Z2255,Z2255⟩,⟨(R u121 Z2943 121),(R Z6733 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4291 u90 90),(R Z7599 u95 95),(R u1 Z389 1)⟩,⟨Z1720,(R Z5229 u93 93),Z1720,Z1720⟩,⟨(R u103 Z2438 103),Z5831,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6917 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4476 u106 106),Z7837,(R u94 (R u78 Z697 78) 94)⟩,⟨Z1937,(R Z5385 u90 90),Z1937,Z1937⟩,⟨Z2660,(R Z6188 u88 88),Z2660,Z2660⟩,⟨Z3540,Z7087,Z3540,Z3540⟩⟩,⟨⟨Z956,Z4646,Z956,Z956⟩,⟨(R u103 Z2066 103),Z5505,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2752 117),Z6426,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3762,(R Z7259 u95 95),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R (R Z7295 u80 80) u88 88),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2147,(R Z5552 u93 93),Z2147,Z2147⟩,⟨(R u53 Z2821 53),(R Z6524 u92 92),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4198 u93 93),(R (R Z7457 u80 80) u95 95),(R u68 Z174 68)⟩,⟨Z1381,(R (R Z5150 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2313,(R Z5767 u106 106),Z2313,Z2313⟩,⟨(R u57 Z3003 57),(R Z6787 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4343,(R Z7675 u88 88),(R Z466 u14 14)⟩,⟨(R u103 Z1802 103),Z5294,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2481,Z5867,Z2481,Z2481⟩,⟨Z3337,(R (R Z6973 u88 88) u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z723 15),(R Z4554 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1972,(R Z5416 u90 90),Z1972,Z1972⟩,⟨Z2683,Z6262,Z2683,Z2683⟩,⟨Z3595,Z7158,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7340 u88 88),(R u65 Z31 65)⟩,⟨Z1129,Z4719,Z1129,Z1129⟩,⟨Z2213,(R Z5573 u93 93),Z2213,Z2213⟩,⟨(R Z2885 u64 64),Z6618,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z228,Z4240,(R Z7479 u80 80),Z228⟩,⟨(R Z1420 u32 32),(R Z5173 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u62 Z2351 62),Z5789,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 Z3040 121),(R Z6853 u95 95),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4382 u93 93) u106 106),(R Z7724 u92 92),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),(R Z5324 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6034,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z7017,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R Z4585 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2021 103),Z5450,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2716,(R Z6320 u80 80),Z2716,Z2716⟩,⟨Z3675,(R (R Z7193 u80 80) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3970,Z7389,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1198,(R (R Z5082 u86 86) u90 90),Z1198,Z1198⟩,⟨Z2237,(R Z5671 u106 106),Z2237,Z2237⟩,⟨(R u121 Z2930 121),Z6680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4274 u90 90) u106 106),Z7542,(R u4 Z340 4)⟩,⟨(R u15 Z1573 15),(R Z5207 u90 90),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2405 15),Z5811,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3102 u92 92),(R Z6902 u80 80),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z618,(R Z4404 u93 93),(R Z7794 u95 95),Z618⟩,⟨(R u117 Z1903 117),(R Z5359 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,Z6138,Z2610,Z2610⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩,⟨⟨(R Z914 u90 90),Z4618,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2051 u39 39),Z5487,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6358 u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3726,(R (R Z7227 u88 88) u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4164 u86 86),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u4 Z158 4)⟩,⟨Z1302,(R (R (R Z5105 u86 86) u93 93) u106 106),Z1302,Z1302⟩,⟨Z2264,Z5699,Z2264,Z2264⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z6749 u80 80),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4300 u90 90),Z7615,(R u1 Z405 1)⟩,⟨Z1734,(R Z5234 u93 93),Z1734,Z1734⟩,⟨(R Z2450 u79 79),Z5838,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3243 128),Z6927,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4484,Z7846,(R u15 Z707 15)⟩,⟨Z1946,(R Z5390 u90 90),Z1946,Z1946⟩,⟨Z2665,Z6212,Z2665,Z2665⟩,⟨Z3550,Z7092,Z3550,Z3550⟩⟩,⟨⟨Z966,Z4651,Z966,Z966⟩,⟨Z2082,(R Z5524 u93 93),Z2082,Z2082⟩,⟨(R u53 Z2756 53),(R (R Z6450 u88 88) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3778,(R Z7263 u95 95),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7303 u80 80),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z4691,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2156,(R Z5558 u93 93),Z2156,Z2156⟩,⟨(R u117 Z2843 117),(R Z6581 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4216 u106 106),(R Z7463 u80 80),(R u1 Z181 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5157 u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2320 u61 61),(R Z5771 u106 106),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3013 57),(R Z6791 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4351,(R (R Z7699 u92 92) u95 95),(R u15 Z512 15)⟩,⟨Z1815,Z5307,Z1815,Z1815⟩,⟨(R u128 Z2488 128),Z5974,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3353,(R (R Z6983 u92 92) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z765 15),(R Z4561 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1976,(R Z5423 u93 93),Z1976,Z1976⟩,⟨Z2692,Z6278,Z2692,Z2692⟩,⟨Z3620,(R Z7173 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7365 u95 95),Z35⟩,⟨Z1151,Z4727,Z1151,Z1151⟩,⟨Z2217,(R Z5578 u93 93),Z2217,Z2217⟩,⟨(R Z2908 u88 88),Z6634,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z254 u14 14),Z4251,(R Z7484 u80 80),(R Z254 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5178 u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2359,Z5796,Z2359,Z2359⟩,⟨Z3072,Z6863,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),(R Z4389 u93 93),(R Z7776 u95 95),(R u4 Z560 4)⟩,⟨(R u68 Z1857 68),(R (R Z5331 u90 90) u93 93),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2574,Z6070,Z2574,Z2574⟩,⟨Z3418,Z7028,Z3418,Z3418⟩⟩,⟨⟨Z864,Z4590,Z864,Z864⟩,⟨(R u103 Z2025 103),(R Z5469 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2722 53),(R Z6328 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,(R Z7197 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4130 u86 86),Z7395,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1208 u32 32),(R (R Z5087 u86 86) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z5677,Z2241,Z2241⟩,⟨(R u121 Z2935 121),Z6694,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4280 u90 90),Z7558,(R u4 Z351 4)⟩,⟨Z1680,Z5216,Z1680,Z1680⟩,⟨Z2413,Z5818,Z2413,Z2413⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6908 u95 95),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4410 u93 93),Z7812,(R (R Z651 u79 79) u93 93)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5374 u90 90) u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2623,Z6154,Z2623,Z2623⟩,⟨Z3500,(R (R Z7071 u80 80) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z935,Z4624,Z935,Z935⟩,⟨(R Z2055 u39 39),Z5491,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2743 117),Z6378,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,(R Z7235 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4173 u86 86),(R (R Z7431 u80 80) u88 88),(R u68 Z162 68)⟩,⟨Z1341,(R (R Z5109 u86 86) u93 93),Z1341,Z1341⟩,⟨Z2274,Z5706,Z2274,Z2274⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6760,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u90 90),(R (R (R Z7634 u88 88) u92 92) u95 95),(R u65 Z422 65)⟩,⟨Z1750,(R Z5269 u106 106),Z1750,Z1750⟩,⟨Z2458,Z5844,Z2458,Z2458⟩,⟨(R u128 (R u96 Z3297 96) 128),(R (R Z6935 u80 80) u92 92),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4491,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1951,(R Z5399 u90 90),Z1951,Z1951⟩,⟨Z2669,Z6220,Z2669,Z2669⟩,⟨Z3570,(R Z7120 u92 92),Z3570,Z3570⟩⟩,⟨⟨Z970,Z4656,Z970,Z970⟩,⟨(R u57 Z2095 57),(R Z5528 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2760 53),(R Z6474 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3784,Z7269,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3856,Z7315,(R u65 Z23 65)⟩,⟨(R u117 Z1065 117),Z4698,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2161,(R Z5563 u93 93),Z2161,Z2161⟩,⟨(R u117 Z2847 117),(R Z6588 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4224,(R Z7469 u80 80),(R u65 Z207 65)⟩,⟨Z1396,(R Z5162 u86 86),Z1396,Z1396⟩,⟨Z2342,(R Z5776 u106 106),Z2342,Z2342⟩,⟨(R u121 Z3026 121),(R (R Z6818 u88 88) u92 92),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z535,Z4356,(R Z7707 u92 92),Z535⟩,⟨(R u4 Z1827 4),(R Z5315 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2497 128),Z5998,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3372,(R Z7003 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z4566 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2009 103),(R Z5427 u93 93),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2700,(R Z6294 u80 80),Z2700,Z2700⟩,⟨Z3637,Z7183,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,Z7377,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5068 u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2222,(R Z5585 u93 93),Z2222,Z2222⟩,⟨(R u57 Z2918 57),Z6656,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z281,(R Z4255 u90 90),(R (R Z7513 u92 92) u95 95),Z281⟩,⟨(R u15 Z1565 15),(R Z5186 u86 86),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2376,Z5801,Z2376,Z2376⟩,⟨(R Z3078 u64 64),Z6874,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4393 u93 93),(R Z7783 u95 95),(R u4 Z566 4)⟩,⟨(R u68 Z1863 68),(R (R Z5336 u90 90) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,Z6086,Z2585,Z2585⟩,⟨Z3465,(R Z7038 u80 80),Z3465,Z3465⟩⟩,⟨⟨Z877,Z4598,Z877,Z877⟩,⟨(R u103 Z2029 103),Z5475,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2728 53),(R Z6334 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,(R Z7206 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4142 u86 86),(R Z7407 u80 80),(R u4 Z146 4)⟩,⟨(R u57 Z1244 57),(R Z5093 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2248,Z5682,Z2248,Z2248⟩,⟨(R u121 Z2939 121),(R Z6719 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4286 u90 90),(R Z7582 u92 92),(R u68 Z367 68)⟩,⟨Z1706,(R (R Z5225 u93 93) u106 106),Z1706,Z1706⟩,⟨Z2428,Z5825,Z2428,Z2428⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z6912,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4419 u93 93),Z7825,(R u78 Z687 78)⟩,⟨Z1924,(R (R Z5379 u90 90) u106 106),Z1924,Z1924⟩,⟨Z2637,Z6170,Z2637,Z2637⟩,⟨Z3527,(R Z7077 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z942,Z4636,Z942,Z942⟩,⟨(R u103 Z2061 103),Z5496,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2748 117),(R Z6402 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,(R Z7245 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4178 u86 86),(R (R Z7439 u80 80) u92 92),(R u68 Z166 68)⟩,⟨Z1347,(R (R Z5114 u86 86) u93 93),Z1347,Z1347⟩,⟨(R Z2289 u106 106),(R Z5756 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),Z6776,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4322,(R (R Z7654 u88 88) u95 95),(R u65 Z430 65)⟩,⟨(R Z1763 u106 106),(R Z5276 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2465,Z5851,Z2465,Z2465⟩,⟨(R u128 Z3307 128),(R Z6940 u80 80),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4499,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1962,(R Z5404 u90 90),Z1962,Z1962⟩,⟨Z2673,Z6228,Z2673,Z2673⟩,⟨Z3582,(R Z7126 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z980 4),Z4670,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),(R (R Z5543 u93 93) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2782 117),(R (R Z6498 u92 92) u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3794,Z7280,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30413 ok30413)
