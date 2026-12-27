import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s40861 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 104463134605326) (lf 90117)) (node (lf 11476983971) (lf 102258474139653) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 8855220876281263800364) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 1135032458745249868) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1253509) (lf 3440975) (lf 91270202834976) (lf 1253509)) (node (lf 3959775267) (lf 963883579015348302) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 8412526041208705155118) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 1022421578413490188) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 3441021) (lf 127555697705016) (lf 10805715085)) (node (lf 62125695672361) (lf 1144040757645852677) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906933904) (lf 1026919677798481972) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 1022431475628900388) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 783720902222528556) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750265880) (lf 139646432886812) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 1144040757645852726) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238745) (lf 5903624713299868942348) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597573) (lf 3309861) (lf 90169885884436) (lf 1597573)) (node (lf 99517413531813) (lf 138547391594550) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986883) (lf 963864884029079596) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266394278) (lf 9371981930616901648462) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3277149) (lf 990879885260718112) (lf 9597722763)) (node (lf 3020251173) (lf 1135020364855738446) (lf 3020251173) (lf 3020251173)) (node (lf 52232104501263) (lf 8412553062806469427246) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693613) (lf 15234875406) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 94566925828124) (lf 936857580453101638) (lf 10403111059)) (node (lf 16174686353) (lf 810742494416699420) (lf 16174686353) (lf 16174686353)) (node (lf 134154915709076) (lf 9298122882434240004148) (lf 134154915709076) (lf 134154915709076)) (node (lf 1859763) (lf 11141079078) (lf 1859763) (lf 1859763))) (node (node (lf 2214830101) (lf 1035922479140667397) (lf 2214830101) (lf 2214830101)) (node (lf 104466155454634) (lf 131948912148508) (lf 104466155454634) (lf 104466155454634)) (node (lf 16980386013) (lf 8265069188806141919290) (lf 16980386013) (lf 16980386013)) (node (lf 139104597410012) (lf 7674566187574735667212) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 565253) (lf 3473719) (lf 90170020102166) (lf 565253)) (node (lf 127005338443943) (lf 1008908580172857402) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 963864884029259820) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 9298185957018279116896) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000833945388945089052676) (lf 3408231) (lf 120957285662756) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 1026943867054456837) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074416623758) (lf 9298122879135705120814) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927759) (lf 1022418280549646358) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546404981246148614) (lf 5100503045) (lf 127557845188696) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 95662612267036) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254427492550) (lf 9372026952319524274228) (lf 135254427492550) (lf 135254427492550)) (node (lf 2007269) (lf 12348842040) (lf 2007269) (lf 2007269))) (node (node (lf 10403111055) (lf 837765197262700590) (lf 10403111055) (lf 10403111055)) (node (lf 1423205655460020252) (lf 1117010363385823260) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 53332287299617) (lf 9150593969139103825978) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 8117423153333391573004) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335879) (lf 3195205) (lf 90170288537626) (lf 335879)) (node (lf 7046832169) (lf 1144016568994218042) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 9150611975841031946284) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 9298240003512342544486) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 101166881374256) (lf 7600842263877932630150)) (node (lf 97318524510375) (lf 1035953267547095140) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192721) (lf 1080962874132054068) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1022418281220735008) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 126452897726492) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796967) (lf 1026919677798285340) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 138546787221558) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 15235416144) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297089471455658000) (lf 837768495663366196) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12819308705) (lf 1135033558256893980) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 9372062984415078187066) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 6125012664882062114830) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 972855591146553358) (lf 155655)) (node (lf 1351717) (lf 8926101558) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 810742494550982700) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1144046255204073548) (lf 1892455) (lf 1892455))) (node (node (lf 1384593) (lf 3211601) (lf 101165807632416) (lf 1384593)) (node (lf 12550774955) (lf 1026933971449659397) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947140) (lf 9371756733043346669614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 124803965763596) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 3359103) (lf 114361960628286) (lf 14027071633)) (node (lf 11216124826914660876304) (lf 1135039056419192944) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1522263958621798418) (lf 1135006070465986612) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 974965) (lf 15235055652) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 837764097616855084) (lf 12550627467) (lf 12550627467)) (node (lf 16711622837) (lf 1008908577555300380) (lf 16711622837) (lf 16711622837)) (node (lf 14765605018) (lf 1144050653250650166) (lf 14765605018) (lf 14765605018)) (node (lf 1121531563521933528) (lf 7674512144379207122956) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597575) (lf 3260711) (lf 96766955749396) (lf 1597575)) (node (lf 8412490009117514285188) (lf 139647037456438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1135001672419295276) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9372081009808703979598) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3375457) (lf 7010510435711887654948) (lf 10403045515)) (node (lf 26941055082509) (lf 1008923973201428566) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 9297996778346138517550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 1022408384810631188) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 95666437472284) (lf 120959567364166) (lf 1220629)) (node (lf 3959857203) (lf 927836086473162780) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587159) (lf 9371954894725486215220) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131109) (lf 1022438073504071728) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241394717) (lf 1116987274514333740) (lf 6241394717) (lf 6241394717)) (node (lf 855786745484361882) (lf 963883575726948380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364418639) (lf 9150512904345811009594) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104597410012) (lf 7231862344203410636812) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1613957) (lf 3227961) (lf 104463671476246) (lf 1613957)) (node (lf 1035920284480454790) (lf 1035930175722176519) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 7896134299634698403884) (lf 5973286981) (lf 5973286981)) (node (lf 128108608659657) (lf 9371981940512506298464) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 79174300680324) (lf 3228009) (lf 96768163708966) (lf 79174300680324)) (node (lf 1062946280693858444) (lf 1035951068523839584) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412365) (lf 9150611976940543574062) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 124804636852246) (lf 7449731119) (lf 7449731119))) (node (node (lf 963853893275631750) (lf 113258757996572) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740197) (lf 1026916379263352860) (lf 101716973740197) (lf 101716973740197)) (node (lf 135254360244374) (lf 102259682132022) (lf 135254360244374) (lf 135254360244374)) (node (lf 8523817079) (lf 15235268670) (lf 8523817079) (lf 8523817079))) (node (node (lf 855771900466610318) (lf 963865986829303854) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 69823216705583) (lf 1035951066443415580) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 8855464078357723643962) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 107761535320076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3162439) (lf 91269800181786) (lf 335889)) (node (lf 12416524455) (lf 123151745384453) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 9298194935630231552044) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 9372081023002843512934) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473615) (lf 3424627) (lf 114361021104176) (lf 3288473615)) (node (lf 105015240155279) (lf 1117018060839911524) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901350691461164236816) (lf 7600896326860307644468) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 936836690067718176) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393365) (lf 136348368306204) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 1135006070465789980) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509769) (lf 1080981565829988406) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050661371723990) (lf 15235481688) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15100813465) (lf 927840484519739399) (lf 15100813465) (lf 15100813465)) (node (lf 12752191664) (lf 1144046255204073500) (lf 12752191664) (lf 12752191664)) (node (lf 1859779) (lf 1135020364117164108) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 87970459942926) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 127552879132686) (lf 286731)) (node (lf 88253503491431971867082756) (lf 123154228576310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 7896017206044386557996) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563297027211302) (lf 9298122896727891165262) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646761) (lf 3424599) (lf 8117423164328507850784) (lf 1646761)) (node (lf 11745452171) (lf 1035941172919189582) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1026916379263418414) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986468854513834) (lf 1022398488803180558) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1812111379) (lf 3473791) (lf 127556100358206) (lf 1812111379)) (node (lf 132503030849705) (lf 1135043454465704056) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443449541) (lf 8486430114392524308532) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 1022424878693253158) (lf 974947) (lf 974947))) (node (node (lf 51129505521691) (lf 927836090298646572) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 1116994970222805020) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057741) (lf 1008908577555447866) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531562716496056) (lf 6051207673089068548108) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1335443) (lf 3457327) (lf 107762072190996) (lf 1335443)) (node (lf 1368103) (lf 102263641702458) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 7896044227642150830124) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 9150611998930776129622) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3490145) (lf 96768029491236) (lf 13624369291)) (node (lf 97318390292645) (lf 1035945571099918422) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 1026916379263598638) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 1022431474555158548) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836931263069331460) (lf 98965106622492) (lf 118761215164496) (lf 10182836931263069331460)) (node (lf 12148170899) (lf 1035922479140667420) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 9298185932829023305780) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 15235153968) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241361933) (lf 1144008872278605868) (lf 6241361933) (lf 6241361933)) (node (lf 3959791645) (lf 1080977167783411740) (lf 3959791645) (lf 3959791645)) (node (lf 53332690051153) (lf 8486466146488078221370) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902529086) (lf 6494001588452941152268) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3391803) (lf 936831192174034966) (lf 319495)) (node (lf 2751782949) (lf 1116994971095728186) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 9150548925446248644652) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 9372081019704308629600) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3391851) (lf 104464745218086) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 1080987064931844192) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 9371981913024715604014) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1022418280818081818) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893719) (lf 117656804573212) (lf 5972893719) (lf 5972893719)) (node (lf 134702591025317) (lf 1135002771930857500) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 1026922976333217846) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800679) (lf 124807858077766) (lf 8523800679) (lf 8523800679))) (node (node (lf 104464343285902) (lf 1080959577006932014) (lf 104464343285902) (lf 104464343285902)) (node (lf 17114325179) (lf 1144037459110920220) (lf 17114325179) (lf 17114325179)) (node (lf 123709823844560) (lf 8855473085556978401338) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227913) (lf 118756651761676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3293511) (lf 104463939911706) (lf 598057)) (node (lf 15637749925) (lf 126452763508812) (lf 15637749925) (lf 15637749925)) (node (lf 1695947) (lf 9298276000423524368428) (lf 1695947) (lf 1695947)) (node (lf 893003) (lf 1022395190134030348) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3424633) (lf 127555160834096) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 1144039658738401380) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573265) (lf 8486340042399976734772) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 124805307940896) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14564139161) (lf 138547391594524) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 113254932594716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043033) (lf 1026943867054456886) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 811102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813457) (lf 1026919677798285319) (lf 15100813457) (lf 15100813457)) (node (lf 12349472928) (lf 6641611587432091074604) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076773038304280644) (lf 1080981565829988428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 90169483231246) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7674566191972782178324) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 126452763508790) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 9297969755648862617644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 9371954909019137376334) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 3227993) (lf 107762877497376) (lf 1812045835)) (node (lf 1417261) (lf 1117005966212005966) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 837765193303277614) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 1022413881966198798) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570256915) (lf 131950321729543) (lf 118760409858116) (lf 5570256915)) (node (lf 132503030833321) (lf 1144050653854679160) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443285653) (lf 9371873829932193398836) (lf 16443285653) (lf 16443285653)) (node (lf 2007267) (lf 1022435873809694758) (lf 2007267) (lf 2007267))) (node (node (lf 1946378253) (lf 1008900883457245228) (lf 1946378253) (lf 1946378253)) (node (lf 4228341787) (lf 117653516156956) (lf 4228341787) (lf 4228341787)) (node (lf 1567305453124812828) (lf 1116994970222952506) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 1007675) (lf 7674539165976971395084) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1089541) (lf 3244337) (lf 127553281785876) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 963872583899070522) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 8855274919476792344620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738601) (lf 9298276023513268551766) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 42333143965709) (lf 3424613) (lf 104464611000356) (lf 42333143965709)) (node (lf 130304007577765) (lf 1135024762768031830) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656582) (lf 9298086850338686091310) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523751535) (lf 15234924564) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 102258473926661) (lf 127557308317776) (lf 1237015)) (node (lf 1482805) (lf 1144008871808172060) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9298194940028278063156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 936849884207251512) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819112091) (lf 95666571755566) (lf 12819112091) (lf 12819112091)) (node (lf 8389042221) (lf 1008923970718318620) (lf 8389042221) (lf 8389042221)) (node (lf 53332689952801) (lf 9371909862027747311674) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114775790) (lf 8117360102938608271372) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1368199) (lf 3244349) (lf 127553416003606) (lf 1368199)) (node (lf 3288670245) (lf 1135009369605242938) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 9298167914032467279916) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 9372026978707803340900) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892722831) (lf 3539307) (lf 118758396592166) (lf 13892722831)) (node (lf 34637770711055) (lf 1135030260460388448) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 9372062977818008420398) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 1044959918455324698) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825475609) (lf 123154362794012) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 98961147199516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449987498008) (lf 1135009369000722486) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986798647) (lf 1022435876628267088) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777233) (lf 1135002772669693998) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325103) (lf 1135032458745249820) (lf 12819325103) (lf 12819325103)) (node (lf 123709555343520) (lf 9150666026733141884986) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178765) (lf 8559955861018387841038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3457357) (lf 10335535130) (lf 1253511)) (node (lf 1400875) (lf 138547391594572) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 6862999539014284247086) (lf 51132727140427) (lf 51132727140427)) (node (lf 614443) (lf 1022405085738827788) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3219847) (lf 114361557975096) (lf 9731956877)) (node (lf 26941189365777) (lf 1117019159478976519) (lf 26941189365777) (lf 26941189365777)) (node (lf 1080987069898670280) (lf 9371783757939645825076) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 1022418281489170468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404224881745549475850) (lf 139646903238684) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 66524279136281) (lf 126450682740764) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 1135032458745249846) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 6051171644292049518604) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 87650737709102135901454371) (lf 1116991672560844852) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 7895990184446622285868) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644005) (lf 1026943867054456908) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162391) (lf 792711606051405838) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 107761669537806) (lf 155653)) (node (lf 12013854883) (lf 102263507337270) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 9150368781461153497132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 1080990361923141708) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1384581) (lf 3457359) (lf 7674638256163890004000) (lf 1384581)) (node (lf 3959775243) (lf 1008919572671741957) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 8855247898978539700270) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1022425976460066828) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 3473789) (lf 108864402407486) (lf 11879456909)) (node (lf 62125695672337) (lf 1144040758250029158) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898621072) (lf 1035926877187440692) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 936838890701586468) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269899) (lf 810742499852582956) (lf 1269899) (lf 1269899)) (node (lf 11511308765289616048152) (lf 102259682131996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832722075) (lf 1135039055815114806) (lf 14832722075) (lf 14832722075)) (node (lf 136905641238713) (lf 6051198665889813790732) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1138823) (lf 3326245) (lf 7010510426915794632724) (lf 1138823)) (node (lf 125905692598437) (lf 138546787041287) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497987) (lf 1008900880973873196) (lf 118210990497987) (lf 118210990497987)) (node (lf 8781695141208057757862) (lf 9298239990318203011150) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10403029131) (lf 3244383) (lf 120957017227296) (lf 10403029131)) (node (lf 24741897609229) (lf 1144027563976278094) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 8486340039101441851438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501005) (lf 1022401787740766228) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 94560953008135) (lf 114362497499206) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 94561624227868) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134155184144532) (lf 8855446060660679245876) (lf 134155184144532) (lf 134155184144532)) (node (lf 135256306630834) (lf 1022425978875985968) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 51129505521685) (lf 1035922481221517356) (lf 51129505521685) (lf 51129505521685)) (node (lf 104466155454618) (lf 136347495530524) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001999) (lf 8412643141396086767674) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980541676) (lf 8117288045344570212364) (lf 16980541676) (lf 16980541676)))) (node (node (node (lf 1155205) (lf 3522871) (lf 91269531746326) (lf 1155205)) (node (lf 127005338427555) (lf 1026922978548154426) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1008900880974053420) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205353373736) (lf 9371972933313251541088) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 11006623780) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 1026943869269082208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 9371909855430677545006) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 1022425977131155478) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777044238889312262) (lf 8926101532) (lf 14764720220) (lf 10256777044238889312262)) (node (lf 3557072917) (lf 927837185984806940) (lf 3557072917) (lf 3557072917)) (node (lf 118761685827734) (lf 9298276004821570879540) (lf 118761685827734) (lf 118761685827734)) (node (lf 16443547829) (lf 15235219512) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819062935) (lf 95666437718062) (lf 12819062935) (lf 12819062935)) (node (lf 1564735) (lf 1135024762163740700) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9298167921729048674362) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 855760901323079692) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598023) (lf 3227973) (lf 6494001596149522546714) (lf 598023)) (node (lf 7046897705) (lf 113258623778892) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 9298185928430976794668) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 9372026979807314968678) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3457393) (lf 104465416306736) (lf 1187857)) (node (lf 97318524510351) (lf 1035953267681312868) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553310987325458780586000) (lf 1135006070465806388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 1022421579755667488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 131950321729564) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 1035926877187244060) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 1008919572671742006) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 1022438076188426328) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455625232) (lf 98964972601396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819243169) (lf 1144040757645852700) (lf 12819243169) (lf 12819243169)) (node (lf 811043) (lf 9372080998813587701818) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 84671925010446) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 118756785979406) (lf 286727)) (node (lf 55528357437477) (lf 113258623778870) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369576645) (lf 6862999537914772619308) (lf 15369576645) (lf 15369576645)) (node (lf 57731273252903) (lf 1135043453861691468) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646737) (lf 3244369) (lf 7231979448788838760480) (lf 1646737)) (node (lf 11611234443) (lf 1026933973664432206) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 837765192095285294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 1044959917515800588) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3383707) (lf 972881979425620030) (lf 14027202705)) (node (lf 11879702701) (lf 1135039056553410672) (lf 11879702701) (lf 11879702701)) (node (lf 14832836805) (lf 1144013269854945332) (lf 14832836805) (lf 14832836805)) (node (lf 958563) (lf 1022413883576811558) (lf 958563) (lf 958563))) (node (node (lf 18143888236565) (lf 837764097751072812) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280873) (lf 1026922976333217820) (lf 136901614280873) (lf 136901614280873)) (node (lf 14765605018) (lf 1144052852273938486) (lf 14765605018) (lf 14765605018)) (node (lf 1121531563521933496) (lf 8117234002149041668108) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7674674278363839266836) (lf 1204363)) (node (lf 8412526037914533249156) (lf 102259682131973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 1144008871808253996) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 8855446079352376918102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3408225) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 3288702989) (lf 1008923973335646294) (lf 3288702989) (lf 3288702989)) (node (lf 114912858300615) (lf 9371783754641110941742) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 1022413882368851988) (lf 16980517101) (lf 16980517101))) (node (node (lf 83417800140907063963435012) (lf 95660598853639) (lf 13288325190) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 963864884028997660) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 8486529193584326639668) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 124806381682736) (lf 8121131061) (lf 8121131061))) (node (node (lf 1946329101) (lf 1135001672419213317) (lf 1946329101) (lf 1946329101)) (node (lf 3959857197) (lf 1008919572671741980) (lf 3959857197) (lf 3959857197)) (node (lf 1576312652513853518) (lf 9298086856935755857978) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 2089087) (lf 7305649320498383061004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3277113) (lf 107762206408726) (lf 1105927)) (node (lf 1035923583082487942) (lf 1035930177937129530) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 8265069181109560524844) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 9298240000213807661152) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567463469188) (lf 3260777) (lf 101166210285606) (lf 94567463469188)) (node (lf 1433647) (lf 1035951068658057312) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 9298185929530488422446) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 1044959918186889238) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 117653515763717) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 1035923578652311580) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 927843783054671926) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 15235317828) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971266216078) (lf 1008901982968873006) (lf 87971266216078) (lf 87971266216078)) (node (lf 69823216672815) (lf 1080987063388209180) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 9150611983537613340730) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 108861046964236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3211591) (lf 96767358402586) (lf 598033)) (node (lf 15637749927) (lf 123154228576332) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 9371981911925203976236) (lf 5167996995) (lf 5167996995)) (node (lf 9150666052579047833768) (lf 9298276037806919712880) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3252619) (lf 118759067680816) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1117018059967332359) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573321) (lf 7896044232040197341236) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 1022431475360464928) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877013) (lf 136347495137287) (lf 14563877013) (lf 14563877013)) (node (lf 65424633159703) (lf 1144013269854748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930391) (lf 1117010363385823286) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1044959922884509788) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 963869285229969460) (lf 1319057) (lf 1319057)) (node (lf 12752191648) (lf 1135043453861691420) (lf 12752191648) (lf 12752191648)) (node (lf 1859747) (lf 1144027563506122828) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 6125057700878335901710) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 82473304375316) (lf 548875)) (node (lf 88255274378863047984037892) (lf 123154362794038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 8264952087519248678956) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 8412724217184495861838) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7379454317793767374980) (lf 3473751) (lf 855771896439357472) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1035941173053407310) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1116988373153005614) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1022401787338113038) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3506559) (lf 108864805060676) (lf 3422724115)) (node (lf 11879702673) (lf 1135043454599921784) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 8855364995867386429492) (lf 14564237461) (lf 14564237461)) (node (lf 811059) (lf 1022425978204897318) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 963864887183458348) (lf 15944730714125) (lf 15944730714125)) (node (lf 1116994424494424216) (lf 1135009369000722460) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555702301) (lf 1026922976333365306) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121530463204868280) (lf 82472767504396) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597587) (lf 3522863) (lf 108861583835156) (lf 1597587)) (node (lf 56628003282983) (lf 927843786745823290) (lf 56628003282983) (lf 56628003282983)) (node (lf 7896134315035445444742) (lf 8264979109117012951084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 9298194958719975735382) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7674674287159932289060) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 1080981567239487574) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 1035923578652557358) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 1022435872601735188) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 3624108037) (lf 990906273539784784) (lf 12147925139)) (node (lf 12550824099) (lf 1080958476085461020) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9371972909123995729972) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 11812167728) (lf 16980582645) (lf 16980582645))) (node (node (lf 85837127537679366701088780) (lf 1144008872412823596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389091373) (lf 1117005965339246620) (lf 8389091373) (lf 8389091373)) (node (lf 53332690051105) (lf 8855401027962940342330) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902398014) (lf 7010510422517748121612) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 581639) (lf 3473723) (lf 114359276273686) (lf 581639)) (node (lf 3288670247) (lf 1116994970222804999) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 9298122878036193493036) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915945) (lf 9298194966416557129828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3441003) (lf 107763280150566) (lf 9961593089371192508422)) (node (lf 26941189316623) (lf 1117015860944044039) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434513) (lf 9298239972726016966702) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718439) (lf 1022425977399590938) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 123151744991237) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 1144009971319816220) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769417) (lf 1035930175722176566) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800663) (lf 1044959921408114758) (lf 8523800663) (lf 8523800663))) (node (node (lf 104463940632718) (lf 1116988373152940039) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564847) (lf 1035953265466703900) (lf 1564847) (lf 1564847)) (node (lf 1013430876934635680) (lf 9150620990736868098106) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260681) (lf 120955675049996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3342663) (lf 114359544709146) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 131950321729612) (lf 12416589993) (lf 12416589993)) (node (lf 13893197963) (lf 9372062976718496792620) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 1022398488668962828) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3449251) (lf 104465953177656) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 1080990361923141637) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595473) (lf 8855274923874838855732) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 1044959918857977888) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576596) (lf 138546786828295) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 117653515976732) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 1080987063388209206) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 1859678) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1335331) (lf 1035926877187244037) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 783720896786710572) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1117010363385823308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 747675609777618958) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 8117288049742616723476) (lf 1138821)) (node (lf 99517413499043) (lf 131950321729590) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 9371756731943835041836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 9298185947122674466894) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3277145) (lf 108862389141536) (lf 1812062219)) (node (lf 26941055131685) (lf 1117005965339246599) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523106831) (lf 7600896323561772761134) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 1022431474152505358) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 136348368306183) (lf 120959433146436) (lf 10134659219)) (node (lf 11879686289) (lf 1144052852743716988) (lf 11879686289) (lf 11879686289)) (node (lf 134155184308420) (lf 8486466143189543338036) (lf 134155184308420) (lf 134155184308420)) (node (lf 2007219) (lf 1044959919260631078) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069837) (lf 1008900883591462956) (lf 51129237069837) (lf 51129237069837)) (node (lf 3959775259) (lf 123151745384476) (lf 3959775259) (lf 3959775259)) (node (lf 1843421) (lf 1135009369000869946) (lf 1843421) (lf 1843421)) (node (lf 2072701) (lf 8117261023746805940236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 106501) (lf 3309873) (lf 6125012669280108625942) (lf 106501)) (node (lf 88859811084653856798556166) (lf 1008908577555300357) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 9150422824656682041388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 9372062999808240975958) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3457381) (lf 107763145932836) (lf 42334217707533)) (node (lf 130304007577741) (lf 1135024762902249558) (lf 130304007577741) (lf 130304007577741)) (node (lf 936862535504150670) (lf 8412679163596036030510) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211023) (lf 1022405086409916438) (lf 7584211023) (lf 7584211023))) (node (node (lf 47832447000599) (lf 102263507337244) (lf 120960775323736) (lf 47832447000599)) (node (lf 3825639475) (lf 810743593928343580) (lf 3825639475) (lf 3825639475)) (node (lf 119311441649815) (lf 9371981916323250487348) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 1022431476971077688) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805764239) (lf 837765192095219717) (lf 10805764239) (lf 10805764239)) (node (lf 8389042205) (lf 1026938369496236060) (lf 8389042205) (lf 8389042205)) (node (lf 53332555800657) (lf 8412724206189379584058) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204243271870) (lf 96766418878476) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1630343) (lf 3350935) (lf 7674566195271317061658) (lf 1630343)) (node (lf 3825541157) (lf 1135009369000722439) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 9371954890327439704108) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 9298276031209849946212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222795) (lf 3285391) (lf 120957419880486) (lf 11745222795)) (node (lf 91277957943850287122169894) (lf 1144037459580928096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395921) (lf 9372080992216517935150) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718383) (lf 1022407286104293408) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972959257) (lf 125353251864604) (lf 5972959257) (lf 5972959257)) (node (lf 1098977826827436180) (lf 927840484519739420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900403601495359512) (lf 1144016568389681206) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 124808529166416) (lf 7986667575) (lf 7986667575))) (node (node (lf 1297054836503805968) (lf 1144009971790233646) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 17114325179) (lf 1144039658134208540) (lf 17114325179) (lf 17114325179)) (node (lf 1013430876934635680) (lf 9298239979323086733370) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195149) (lf 81373390077966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3490125) (lf 127553684439066) (lf 1384583)) (node (lf 3154485291) (lf 138547525812300) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 810743595539005486) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133264657432618) (lf 1022407284762116108) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3375485) (lf 118759604551736) (lf 10805715087)) (node (lf 62125695688749) (lf 1135033558256893957) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322158224) (lf 927840484519936052) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132506789224625) (lf 1022421580024102948) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270030489893355530) (lf 139646432673799) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 66524279119897) (lf 131948911968284) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711884953) (lf 1144039658134208566) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456473) (lf 7674485122781442850828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11208532131) (lf 1116991671687872519) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 8264925065921484406828) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1080987063388209228) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211543) (lf 96766553096206) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 108861181181966) (lf 548869)) (node (lf 12013887651) (lf 102258474139655) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 9297942734051098345516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 1135033558256894028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1646725) (lf 3490127) (lf 96767761055776) (lf 1646725)) (node (lf 11745468587) (lf 1008919575154917454) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 9150395804158429397038) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958115) (lf 1022431474018287628) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 3506557) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 1117024657909678192) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 1080962874132234292) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367650955440) (lf 1022435873675477028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1532059) (lf 94566925910060) (lf 1532059) (lf 1532059)) (node (lf 12416622761) (lf 927843783054671900) (lf 12416622761) (lf 12416622761)) (node (lf 1802442) (lf 1144046255204073526) (lf 1802442) (lf 1802442)) (node (lf 136905641107641) (lf 6124985642184786214924) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1204359) (lf 3162407) (lf 91269397528596) (lf 1204359)) (node (lf 125906229502117) (lf 138547525812278) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520195) (lf 1026915279751790636) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 9372026966613175435342) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476770955) (lf 3277151) (lf 10738188320) (lf 11476770955)) (node (lf 3020251149) (lf 1144027564110495822) (lf 3020251149) (lf 3020251149)) (node (lf 100949364581849158054887438) (lf 8855274920576303972398) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 1022405086275698708) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013756563) (lf 94567060045852) (lf 972886377472131142) (lf 12013756563)) (node (lf 1466419) (lf 837764092583575580) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9150593965840568942644) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1022431476434206768) (lf 2007157) (lf 2007157))) (node (node (lf 2214830093) (lf 1035922481355735084) (lf 2214830093) (lf 2214830093)) (node (lf 104466155389082) (lf 138546787221532) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701911) (lf 8486430117691059191866) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980541660) (lf 87970325725196) (lf 16980541660) (lf 16980541660)))) (node (node (node (lf 1220741) (lf 3178809) (lf 96767089967126) (lf 1220741)) (node (lf 783718705347707014) (lf 1035930175722176517) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 1080958476085723180) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404901) (lf 8855473106447699329120) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 95117487743115) (lf 3457383) (lf 127554355527716) (lf 95117487743115)) (node (lf 1062946280693907596) (lf 1026943869403299936) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 9298167915131978907694) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1022431474689376278) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429659287) (lf 9060319260) (lf 127558113624156) (lf 14429659287)) (node (lf 7852171285) (lf 963865983540641820) (lf 7852171285) (lf 7852171285)) (node (lf 135254427492502) (lf 9372062981116543303732) (lf 135254427492502) (lf 135254427492502)) (node (lf 2007221) (lf 12349038648) (lf 2007221) (lf 2007221))) (node (node (lf 12819062927) (lf 95666571935790) (lf 12819062927) (lf 12819062927)) (node (lf 34638576148527) (lf 1144031961552699420) (lf 34638576148527) (lf 34638576148527)) (node (lf 12986944728738600517664) (lf 9371954898024021098554) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3416479) (lf 104463000387596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204805) (lf 3260741) (lf 6789149501329412243482) (lf 204805)) (node (lf 11342766245) (lf 113258757996620) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9371972904725949218860) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 9298276032309361573990) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140973581) (lf 3482023) (lf 107763951239216) (lf 1140973581)) (node (lf 105015240155303) (lf 1080989263820882020) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901283135817486237712) (lf 1144013269854765108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1022424878290599968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877015) (lf 131950455947292) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 1080962874132037660) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 1135020364117164086) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 124809066037336) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164750401552) (lf 927840484519739397) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 1117024657037197340) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 1026933971449659468) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 6493974567954688507918) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 120955809267726) (lf 548871)) (node (lf 55528894308389) (lf 113258757996598) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 810742496027377708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 1144052852273938508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1384601) (lf 3342673) (lf 7674701306558673305632) (lf 1384601)) (node (lf 11745452195) (lf 1026933973798649934) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 95662612332590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 9396051980) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3408255) (lf 118760007204926) (lf 1204243)) (node (lf 132503030849709) (lf 1144046255673950320) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443482329) (lf 7896134304032744914996) (lf 16443482329) (lf 16443482329)) (node (lf 958547) (lf 1022418281623388198) (lf 958547) (lf 958547))) (node (node (lf 18143888236557) (lf 94566926090284) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280857) (lf 1035930175722176540) (lf 136901614280857) (lf 136901614280857)) (node (lf 1654938) (lf 927843783054819386) (lf 1654938) (lf 1654938)) (node (lf 1121531563521802424) (lf 8559955859918876213260) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335435) (lf 3408175) (lf 101165002326036) (lf 1335435)) (node (lf 8412526040113556504708) (lf 102263507484730) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 837764093791649836) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 9298167937122211463254) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3440993) (lf 91270471270436) (lf 13624270987)) (node (lf 3020201997) (lf 1026938371710943318) (lf 3020201997) (lf 3020201997)) (node (lf 114912858300559) (lf 927837185985052718) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 1022418280415428628) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182728842672787832836) (lf 95666571690012) (lf 127556637229126) (lf 10182728842672787832836)) (node (lf 12550840499) (lf 1008900880973791260) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 8855464075059188760628) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 1044959919931719728) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 1135001673023848492) (lf 51129237020685) (lf 51129237020685)) (node (lf 3959857181) (lf 1026933971449659420) (lf 3959857181) (lf 3959857181)) (node (lf 1843297) (lf 9371873833230728282170) (lf 1843297) (lf 1843297)) (node (lf 69826438225983) (lf 7969732107153134878732) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 122887) (lf 3309881) (lf 891795195900248086) (lf 122887)) (node (lf 1035923583015338118) (lf 1080966174076698682) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 8412643133699505373228) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 9372026976508780085344) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 94567664820356) (lf 3309929) (lf 7969849215037097885734) (lf 94567664820356)) (node (lf 34637904994347) (lf 1080987063388209157) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523155985) (lf 9371972905825460846638) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114734831) (lf 15234940950) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 117656670355484) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 1080959575597105180) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348809) (lf 963872580610506806) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 1022431477910601798) (lf 8121147479) (lf 8121147479))) (node (node (lf 104464343318678) (lf 1008901983103090734) (lf 104464343318678) (lf 104464343318678)) (node (lf 12819325103) (lf 1117015860944044060) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 9298185936127558189114) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 8560226075896518934540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335897) (lf 3227975) (lf 101165404979226) (lf 335897)) (node (lf 11879653541) (lf 125353251864652) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 9298239971626505338924) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052578913616040) (lf 9372081028500401651824) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214731789) (lf 3375481) (lf 120958090969136) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1135032459349426276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 8264979113515059462196) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1022435873407041568) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 136348502523932) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 102258474139676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 1135024762163740726) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528306077785) (lf 15235514460) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843361) (lf 1008905281503756340) (lf 1843361) (lf 1843361)) (node (lf 12752126112) (lf 1144050653250650140) (lf 12752126112) (lf 12752126112)) (node (lf 1876069) (lf 1026938369496236108) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7674584203072756809742) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 7674539170375017906196) (lf 286739)) (node (lf 88255274414891845003001860) (lf 125353251864630) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834057990211) (lf 8412526040109193527340) (lf 47834057990211) (lf 47834057990211)) (node (lf 135805324288199) (lf 8855446074954330406990) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 3178841) (lf 8560145022098342395936) (lf 1138699)) (node (lf 12550758539) (lf 1080977169192976462) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784587) (lf 1135002771930923054) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584194661) (lf 1022405085873045518) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 9059926021) (lf 8560226106682844512324) (lf 1812127763)) (node (lf 16174686383) (lf 1144050653720461432) (lf 16174686383) (lf 16174686383)) (node (lf 16443449493) (lf 9150512901047276126260) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 936839988602601510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946378261) (lf 963864887317676076) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 1144016568389681180) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1035930175722324026) (lf 68725987057693) (lf 68725987057693)) (node (lf 1024123) (lf 6493947545257412608012) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3178801) (lf 114359142055956) (lf 1597603)) (node (lf 30239724199971) (lf 927843786880041018) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486430125394151096454) (lf 8412553061706957799468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 9298239994716249522262) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3375461) (lf 101166076067876) (lf 1155085)) (node (lf 95119232770189) (lf 1117010364258517078) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813078204559) (lf 1135002771931103278) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 124804502634516) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 3624108039) (lf 120960238452816) (lf 12147957909)) (node (lf 12550824083) (lf 1116987273641295900) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 8855473082258443518004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 1022421581366280248) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797015) (lf 810743599364210734) (lf 10805797015) (lf 10805797015)) (node (lf 8389091357) (lf 1135020364117164060) (lf 8389091357) (lf 8389091357)) (node (lf 53332690018385) (lf 9150548933142830039098) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544365527102) (lf 7674593209172499939340) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1171591) (lf 3522875) (lf 118757322850326) (lf 1171591)) (node (lf 3825541159) (lf 1116994971229945914) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 9371909854331165917228) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803301) (lf 9371981942711529554020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96216999387275) (lf 3457387) (lf 108862791794726) (lf 96216999387275)) (node (lf 34637904994319) (lf 1135030259721961477) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395977) (lf 9372026949020989390894) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 1022431474957811738) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 123154228576284) (lf 3825410069) (lf 3825410069)) (node (lf 1098979476296319140) (lf 98959670804508) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900407449987498056) (lf 1080966172666970166) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8523800631) (lf 15235334214) (lf 8523800631) (lf 8523800631))) (node (node (lf 1318945) (lf 1116988374160179246) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1080989262411497500) (lf 17114325167) (lf 17114325167)) (node (lf 123709823844512) (lf 9298194943326812946490) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293449) (lf 9396011020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3375437) (lf 118757591285786) (lf 1106053)) (node (lf 15637815465) (lf 136348368306252) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 1022399588180606988) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3473785) (lf 107764488110136) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 1117019159478976517) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 9150422829054728552500) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 15235022880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 138547525812252) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 123151745204252) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711950553) (lf 1135030259721961526) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 15571116136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 1035926879268028468) (lf 2617548835) (lf 2617548835)) (node (lf 5570601027) (lf 6862972516317008347180) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076771388835266596) (lf 1135024762163740748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 91268994875406) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 87970862596116) (lf 1204357)) (node (lf 125905692565667) (lf 136347495350279) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 837764092583657516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 8855473096552094679118) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5033287691) (lf 3293529) (lf 114359947362336) (lf 5033287691)) (node (lf 3288703019) (lf 1117005966346223694) (lf 3288703019) (lf 3288703019)) (node (lf 52232238784527) (lf 7896044228741662457902) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 1022435872199081998) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 138547525812229) (lf 13154107460) (lf 10403094675)) (node (lf 16174686381) (lf 1144052852877934716) (lf 16174686381) (lf 16174686381)) (node (lf 120960776175764) (lf 8855401024664405458996) (lf 120960776175764) (lf 120960776175764)) (node (lf 2023651) (lf 11140882470) (lf 2023651) (lf 2023651))) (node (node (lf 6241361947) (lf 1026915281966759980) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124557991190806554) (lf 125351037075484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 1144016568389828666) (lf 16980386013) (lf 16980386013)) (node (lf 8389566557) (lf 84671790792716) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 172037) (lf 3424565) (lf 84672461881366) (lf 172037)) (node (lf 88859811120682653817520134) (lf 1008908580038639674) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 9297996777246626889772) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 9372081014206750490710) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 3506533) (lf 108862657576996) (lf 42334217805837)) (node (lf 130303739076749) (lf 1144031962022789206) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781587041621250719886) (lf 8486466139891008454702) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 1022408384944848918) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256632912558071889926) (lf 102258473926663) (lf 1044953867785846872) (lf 10256632912558071889926)) (node (lf 3825639461) (lf 95661135872028) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415255) (lf 9150666023434607001652) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 1022435875017654328) (lf 2072821) (lf 2072821))) (node (node (lf 12819112087) (lf 837765197128482862) (lf 12819112087) (lf 12819112087)) (node (lf 8388976669) (lf 1035945568885194780) (lf 8388976669) (lf 8388976669)) (node (lf 53332555800609) (lf 8486511182484352008250) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114775742) (lf 7674674273965792755724) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 139271) (lf 3547567) (lf 8117288053041151606810) (lf 139271)) (node (lf 7046766629) (lf 1135009369739460666) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 8486529189186280128556) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 9372063007504822370404) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892706443) (lf 3375473) (lf 11140841510) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 1144037459715145824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843418129) (lf 837768490630168628) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 1022408385615937568) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 125353386082332) (lf 5973155865) (lf 5973155865)) (node (lf 1098979476296204436) (lf 963869282075574300) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048137830297584074776) (lf 117653516156982) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 1044959922079203408) (lf 17114800375) (lf 17114800375))) (node (node (lf 10625756950164750401552) (lf 1144009971924451374) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 17114325167) (lf 1080990361923141660) (lf 17114325167) (lf 17114325167)) (node (lf 827491) (lf 9372026955618059157562) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 675618015739559950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3359055) (lf 7010501426313609642016) (lf 1646727)) (node (lf 3959791659) (lf 139646903238732) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 7896017207143898185774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1022408384273760268) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3391869) (lf 120958627840056) (lf 11879456911)) (node (lf 62125695688745) (lf 1135033558861054054) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080978823360086160) (lf 963869282075770932) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 1022424878559035428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550627475) (lf 139647037456412) (lf 12550627475) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 136347495350300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930377) (lf 1080990361923141686) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 78074720927756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476967587) (lf 1135006071070359604) (lf 11476967587) (lf 11476967587)) (node (lf 1017924579749298371) (lf 8412499018511429255212) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 130307497435301) (lf 1135030259721961548) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227927) (lf 7674674275065304383502) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 114358739402766) (lf 90119)) (node (lf 8338730055520019054755) (lf 102263641554998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495683) (lf 9371729710346070769708) (lf 13490495683) (lf 13490495683)) (node (lf 9003074083391570215076) (lf 1135039055815114828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1253521) (lf 3178833) (lf 7674674284960909033504) (lf 1253521)) (node (lf 11611234467) (lf 1008919575289135182) (lf 11611234467) (lf 11611234467)) (node (lf 51132458639373) (lf 9297969756748374245422) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 1022435872064864268) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 3539325) (lf 936853182406590526) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 1117024658043895920) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151123) (lf 1116991671688069172) (lf 5839151123) (lf 5839151123)) (node (lf 1085497268139327664) (lf 1044959919126413348) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550627475) (lf 94567060127788) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 963872580610506780) (lf 12416622745) (lf 12416622745)) (node (lf 1802394) (lf 1135043453861691446) (lf 1802394) (lf 1802394)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335431) (lf 3227943) (lf 6789194534027151147028) (lf 1335431)) (node (lf 6641602578041397330052) (lf 139646903238710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 1080958476085542956) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 9298276019115222040654) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3318163) (lf 127554087092256) (lf 13624254603)) (node (lf 3288703013) (lf 1008923970718318597) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644900102929465358) (lf 9150422825756193669166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 1022407285298987028) (lf 7315497005) (lf 7315497005))) (node (node (lf 801725406134829203) (lf 95660598853637) (lf 118760544075846) (lf 801725406134829203)) (node (lf 3691421747) (lf 94563100622876) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587207) (lf 9298167918430513791028) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 1022435874480783408) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521677) (lf 1080958477495304236) (lf 51129505521677) (lf 51129505521677)) (node (lf 102816283967642) (lf 139646433067036) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701903) (lf 8855364999165921312826) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980476124) (lf 6789140486433576091660) (lf 16980476124) (lf 16980476124)))) (node (node (node (lf 1351813) (lf 3211577) (lf 101165136543766) (lf 1351813)) (node (lf 8486285992611741450374) (lf 1035930177802911802) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1135001672419475500) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 9298194964217533874272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774698310208405636) (lf 3539303) (lf 792724800190939174) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 1035951066443415557) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 9371954891426951331886) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523735087) (lf 1022435872735952918) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429642899) (lf 113258623778844) (lf 15570108510) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 1008901980485435420) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108004270018969750) (lf 9372080995515052818484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 1022431477373730878) (lf 2023543) (lf 2023543))) (node (node (lf 12819030159) (lf 963865986695086126) (lf 12819030159) (lf 12819030159)) (node (lf 69823216705591) (lf 1026943867054456860) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600452128) (lf 8486529196882861523002) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 7969876222341210996748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3342661) (lf 7305658335394219212826) (lf 204817)) (node (lf 11879653543) (lf 117656670355532) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 8855473077860397006892) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 9372063008604333998182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 3506545) (lf 108863462883376) (lf 2214731791)) (node (lf 97318524477583) (lf 1117018059967332357) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901350691461298454544) (lf 837768491838160948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 1022425977802244128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780629) (lf 136347495137285) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 1116991671687872540) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 1008923970718318646) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 1044959922616074328) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319065) (lf 927840488210939956) (lf 1319065) (lf 1319065)) (node (lf 104465954111648) (lf 1135039055815114780) (lf 104465954111648) (lf 104465954111648)) (node (lf 1892579) (lf 1117005965339246668) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 7674566188674247294990) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 9530228750) (lf 155659)) (node (lf 55528894341157) (lf 117656670355510) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 7600869300864496861228) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8265105228598277226574) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646745) (lf 3162451) (lf 7969849211738563002400) (lf 1646745)) (node (lf 12550791339) (lf 1035941170838618117) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 1008901980485500974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 15234859020) (lf 1663147) (lf 1663147))) (node (node (lf 1543675923) (lf 3441023) (lf 12751454270) (lf 1543675923)) (node (lf 11879702697) (lf 1144046255808168048) (lf 11879702697) (lf 11879702697)) (node (lf 14832836757) (lf 8265069185507607035956) (lf 14832836757) (lf 14832836757)) (node (lf 958515) (lf 1022421580158320678) (lf 958515) (lf 958515))) (node (node (lf 2214830107) (lf 927836090164428844) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 1080966172666970140) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 963872580610654266) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 81373255860236) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597579) (lf 3440943) (lf 104463537258516) (lf 1597579)) (node (lf 8412526040113757855876) (lf 102259682131975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 7600896322462261133356) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 8486529212276024311894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3473761) (lf 6789194542823244169252) (lf 11476885643)) (node (lf 7315234829) (lf 1026938371845161046) (lf 7315234829) (lf 7315234829)) (node (lf 131405666967751) (lf 963865983540887598) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1022425976996937748) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 98964972404764) (lf 972891875030270032) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 1026915279751708700) (lf 12148170915) (lf 12148170915)) (node (lf 65426915254343) (lf 9150611980239078457396) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 11811971120) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241361941) (lf 1135001673158066220) (lf 6241361941) (lf 6241361941)) (node (lf 8389091381) (lf 1035941170838618140) (lf 8389091381) (lf 8389091381)) (node (lf 53332690051161) (lf 8265105217603160948794) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529118) (lf 90169349013516) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3359035) (lf 108861718052886) (lf 188423)) (node (lf 1384489) (lf 1080966174210916410) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9298086849239174463532) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 9298276029010826690656) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3359083) (lf 855775194974240806) (lf 1171471)) (node (lf 26941189349391) (lf 1080987064797626464) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 9298194936729743179822) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194319) (lf 1022405086678351898) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410071) (lf 117653515763719) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 1116988373152940060) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 1008908577555300406) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 1022435875957178438) (lf 8121147447) (lf 8121147447))) (node (node (lf 104464343318670) (lf 1026916381478387758) (lf 104464343318670) (lf 104464343318670)) (node (lf 1564859) (lf 1135030259721961500) (lf 1564859) (lf 1564859)) (node (lf 123709622460577) (lf 9371972912422530613306) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 114358605185036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3260743) (lf 855768597904474138) (lf 598041)) (node (lf 12416524453) (lf 126450682920965) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 9372026947921477763116) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 9372081032898448162936) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3408249) (lf 11811930160) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1144039658604183652) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353743) (lf 8412553066105004310580) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 1022438072430329888) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942553) (lf 138546786828293) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407855638) (lf 5100716060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 1144031961552699446) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 127558583386206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813465) (lf 1026919680013271092) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 1144052852273938460) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731139018789) (lf 1035945568885194828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 8560027918612425900046) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3424547) (lf 84672327663636) (lf 548883)) (node (lf 88255274414894044227608580) (lf 126450682740741) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 56630687948871) (lf 8855247897879028072492) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 9298167932724164952142) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1006739467) (lf 3211609) (lf 104464342564896) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1080977169327194190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139599) (lf 1144009971319881774) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389533805) (lf 1022408384407977998) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570224147) (lf 8925708295) (lf 114362363281476) (lf 5570224147)) (node (lf 11879686313) (lf 1144050653250650119) (lf 11879686313) (lf 11879686313)) (node (lf 14832672917) (lf 9298086853637220974644) (lf 14832672917) (lf 14832672917)) (node (lf 2023669) (lf 1022431475763118118) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 1008900880973791237) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341803) (lf 113254932774940) (lf 4228341803) (lf 4228341803)) (node (lf 68725718491165) (lf 1080966172667117626) (lf 68725718491165) (lf 68725718491165)) (node (lf 1040507) (lf 6789095450437302304780) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 9932881940) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 963872583764852794) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 8486340038001930223660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 9372026971011221946454) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932939) (lf 3391845) (lf 7674701308757696561188) (lf 42333143932939)) (node (lf 97318390243469) (lf 1117010364392734806) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 7896134300734210031662) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 1044959918052671508) (lf 7584211047) (lf 7584211047))) (node (node (lf 810731505810817156) (lf 9060139036) (lf 13959413840) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 1135001672419213340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215052822) (lf 9150620987438333214772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2040053) (lf 1022425979412856888) (lf 2040053) (lf 2040053))) (node (node (lf 10805797007) (lf 810743599498428462) (lf 10805797007) (lf 10805797007)) (node (lf 3557138461) (lf 1144027563506122780) (lf 3557138461) (lf 3557138461)) (node (lf 53332690018337) (lf 9298122885732774887482) (lf 53332690018337) (lf 53332690018337)) (node (lf 115457101795695841518534718) (lf 91268860657676) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3178813) (lf 10067099670) (lf 1237127)) (node (lf 7046766631) (lf 1135009369000722437) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 9150593961442522431532) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 9298240002412830916708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745239183) (lf 3506539) (lf 114360350015526) (lf 11745239183)) (node (lf 34637770743823) (lf 1135030260326170720) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 9298276001523035996206) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911023) (lf 1022435873004388378) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 123151744991239) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296319124) (lf 837768490630152220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691792317210438467608) (lf 1116994970222805046) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 972891875365814352) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528777241) (lf 1135002772535476270) (lf 53328528777241) (lf 53328528777241)) (node (lf 2089151) (lf 1117018059967332380) (lf 2089151) (lf 2089151)) (node (lf 123709823778976) (lf 9371981919621785370682) (lf 123709823778976) (lf 123709823778976)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3391821) (lf 120956614574106) (lf 1187975)) (node (lf 15637881001) (lf 138546787221509) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 810743594062610478) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 1022401787203895308) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3187075) (lf 108863999754296) (lf 5436219409)) (node (lf 1450033) (lf 1117019160351539302) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 9297996781644673400884) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 1022408385884373028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437539397651) (lf 139646432673797) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136297) (lf 125351036895260) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 1144037459110920246) (lf 15101272217) (lf 15101272217)) (node (lf 113643491687329514818043960) (lf 5903597691702104670220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2885984291) (lf 1080962875541815348) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 783720898263105580) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1144031961552699468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 7674638246268285353998) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 6493992585651732906004) (lf 1335429)) (node (lf 125906229436579) (lf 138546787041285) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 94563100704812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 9298194954321929224270) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 3342681) (lf 118757993938976) (lf 5033385995)) (node (lf 26941055131661) (lf 1135020364721520718) (lf 26941055131661) (lf 26941055131661)) (node (lf 43435743043599) (lf 8264979110216524578862) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693645) (lf 1044959917650018318) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 94560953008133) (lf 127556503011396) (lf 12013707411)) (node (lf 16174686377) (lf 783720896249823260) (lf 16174686377) (lf 16174686377)) (node (lf 134155184308372) (lf 9150548929844295155764) (lf 134155184308372) (lf 134155184308372)) (node (lf 2023603) (lf 15235072038) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 1026915282100977708) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 126450682920988) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072797) (lf 7896134307331279798330) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 7010483400919983849484) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 303109) (lf 3424567) (lf 87970996813846) (lf 303109)) (node (lf 96218610196643) (lf 1008908577555300359) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899528773) (lf 9371783753541599313964) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 8486529217773582450784) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 114360215797796) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1144031962157006934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416656526) (lf 9150548926545760272430) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735143) (lf 1022413882503069718) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 102263641554972) (lf 14496284760) (lf 10256777027746147745798)) (node (lf 3825639445) (lf 837765192095219740) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 9298239976024551850036) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1044959920468590648) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819112079) (lf 837765192095219719) (lf 12819112079) (lf 12819112079)) (node (lf 1423169371576303644) (lf 1080981565829988380) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 53332555735073) (lf 8855446063959214129210) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114710206) (lf 101164465455116) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 204807) (lf 3178821) (lf 87971265249306) (lf 204807)) (node (lf 3825606697) (lf 1144016568860000314) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 8855464070661142249516) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 9372081021903331885156) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892968591) (lf 3408241) (lf 127554489745446) (lf 13892968591)) (node (lf 91277957943849737030778894) (lf 1035953265466703877) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 98961147215924) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 1022413883174158368) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 126450682527749) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930803) (lf 1008905279020367900) (lf 34638441930803) (lf 34638441930803)) (node (lf 12691900407449987383320) (lf 123151745384502) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 13959454800) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297089471455658008) (lf 98964972421172) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819308721) (lf 1117019159478976540) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 9298276008120105762874) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 82472901722126) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3408207) (lf 90170691190816) (lf 1187973)) (node (lf 3959808043) (lf 963883578881130574) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 8264952088618760306734) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1022418279878557708) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3416479) (lf 12348801080) (lf 14026940559)) (node (lf 62125695688721) (lf 1135033558995271782) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898670224) (lf 1008905279020564532) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 936838889090973732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269907) (lf 783720902088310828) (lf 1269907) (lf 1269907)) (node (lf 94300641405253634983526424) (lf 138546787041308) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930329) (lf 1135033558256894006) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 5682263784414951669772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013838499) (lf 1144013270325116980) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8486285994806401679404) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1144037459110920268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277079) (lf 101164599672846) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p40861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e1c48358a58315942a048bb91ca22ea95fc5750a411f8e02688f70fc6034a95ec6bf0c191f4647587d100e549f693e8072a50301cc9408210a57722e44798900a573058c0495291a5264a443c652b7912a1fe647b87f8a52305b4948529da53a1ff295ac8970fdf23e43f752b3906e0c22958cc1b075e30fa957c4490abd4ab640981e4a3a7043c09f47dba3a61f6a955c4f701254aa61e58ca8a51b35649468d8aa54f0ca41958ce291d3243c41fc8f3107d1c5647988e90e294a963f3889991d62262951c80f254323dc3f1529f91324a764758812a53723144295299872249da94bc3c51b15224e3ab853511261832444c889252b23e43ed529382de4a460838092a51f0f1c946c3c919294a2e1d983af13054a262308788a50f042404952858fb623e43fd528395862b14049528190361f3a93fc55f0fa701cc3e9889aa4fb1f44475888a903b23ac40e4af195de2bc4049527b81fe024a93cc171012549de190831f012549d636882f0a4e71d8c36987baa4e31e641e388b0a4df09f41408210a47f48fc3dd489191e62242936c681229149ae88b85ef217d49a64598884a4cf05c413992658216024a42ac85d10a9498e18582eca4c32104462c8e51189497e218861ea4bb0bdc176525b91fe22aa92cc4171ea921f6485887ca3df177c8f752578ea21afc3d752558d16162a929c4170c19463e8c783a0a4a31aac3d1524f8b261a9c05e9196a49b1cf43d2524588be024a90ad245074e162c1999214a497203c402c8f71009492640a92478fa601ca922c68f0b15490e409884991d6212244ec89d109b229c42652418ac2151291fc71f074148f635c87aea4771b4438148d591aa19ea91cc6cd0f71487e3568471243d48de36882eca46b1d943dc5233882e44aa908c333066a48442c647c58f8a23f2918c4cb0dd148be14783cd074948b606f84be8f6b1e5c3da522b852a06241d352298d8a1ed2913c6cd0f7d380e701887c91631d543d947c78f8e22c2912c6b90eaa1eba7e1c1991f85488e1e887bca44306142c647b18d8e1e5c3aa83cb0f61487e367869088e711cc2378036a43b1e5c3cf883324371e5c3a886bf0f6118462ef8610a43309ac1328600a2b3179c2f58246919f45643d747cb8f96233c33d5217862a0fb290ac335242711dc908c475006d483e0c2920d8b36161a905c0b5058548268f9890ea40f17a42f58036a40b1d4c2d487ae90f3239443c5203830a0e92900c69b099611a405e848ea3ff1b9c8fec8fd11fe237a8fdd15311b947e635c91f78f2e1ec28fac5e50e761abc30051e5840609321ecc0df051e0f6417851c18bca1ac48e048d185f61ba2419d1e5121120b62ef867b11a21f1441688c1121a0b7c30884a10f6d1f263e48832905f20bc8f9c8f3118547c613f82daa2af455c33d51ef882e1842449c8c511ca224a8f6c7b723c7478c16d51eb8ce619e437482cf094d47a613f832b07391ebe3cb87aea29f16848a751e79212242c43a51e5921623ea418c8e51061478e41888e51221478612286d70491477e02c82450dae46b28eec38100e6212c3e9c8db0fa5476e1fc843486bb011c13281fb04550d4e1a9871b06b9476602c826705ca09128ebc153022204ac0ef91d58fde474e47c8810a3a303b40ed51cf823e1c8a8e6c32d0741472e22a84af09f9472602281690125471e30c8459237147160fd8228a387099c13282c0a3830a2434851b980b246e28dfc05904d2024a8dec11d026d0006008800104b608428ddc11d02d204da8d7c259002200041538211235e0c128dcc249006a10da8dbc05b08b2024a8dad0a70dc642728d9c11d069e04da063c043018d46c61f083e521c546be41b881b91f2206a8d5c059235546b6132805903f609228d5c249003e024a8d4c05904ce092a434c8f710d1469e3ae91a58db60f543dd51a38d5e1cec3d151a1871e0e44049519f88c6024a8cec18523370f3c8c251918b3615d42ea4c678b3645ba46bc87b0cf61f1c46b44ff97ba13fc1e78dd1076a464473091710762319a8ccc6dd0985464e0bf8183006d461e8ae858d22a311d421a484f9216213a27fc4ff1cc535f63cb832b0eaa0e748b587b089ff2f746be81851ba213fc2c2859f076a3982899c531094538768b985c29c07242c45444ff8b5a11c42c18e031c3a164c2d384c9226613e627c808b09fd35f63cb919322a21f2c48491870b1a11c470e86c51af9464e2c98e02a2a345446e883b51cc246448b88c6710ea464c1da8e610b3e162a8cbc4c9232b11a4247519388ce11c47018e1d0d4e02f4264848ea3230ed439e8e60a2a34614633919122a239828c8c3a507461a0c8c7c71b0f454636347858ca31710ac01b51898992171a8c3c5a722ba38728c2c2890749460e1e787a30d060e826becd7d0f5d4606359917f8e7a1e8a8bec32d06b545ee2f285fea2f31ff447587e6a2ef0e241ab517588ba1e228b9d153115145c635987a2a2df11c42c2516d8b1e162a6bec7551af945ae486885191fe21428b4c4c90b85459e22f866aa2cb0b041ef8354a2c70dd43ba51618fc623dc443515f830a4576238858ca2b71e5c363827b0f62456633d890d22af23fc468515587ae1efa8a9c90b121145461de8bdca29f1cf43d4514d8f8e244a8a5c3fb087545262cf85848ccb168c23484170945198e33180910cc9) (ReplayFast.packedGroup 6 0x30601d80c08283013c0a0413f809e04fa0a1c04f028504f6027813c825f00f409740d1809a0342069c04d01a508ee028823a847b014411e423980a208e2098c03d0261085e01f8216825b00f4096441b80a6106a20ec053083910660298418883f014c20f47b38f2e1eca307c5df0c1d203647f880c90ef23fc43b48b791fe22da45cc90b117d219646d88649053236c414481f91b6207a3efc8db0fbd22ce46d88ca8fd3236c3f4486f91b621ba436c8eb1191218e4758862904f23ac41347fd91d61ff23f8c8eb0fe12176475886c90872174421487b916621ea453c8e511a9227e47288e283f323cc0fc488f91e623c241ec8f31079219e47988b890b7216c433488d90b6227a439c85b1119218642d88729077229c466482b914e20ea412c8a7105520864538820803323e400c481791f22182403c8f9100d142647b85088f8323dc3e047d791ee209233dc8d90cf51f56469867a8a13223c28441f9902e07e2039c7d700e51f3e3ea80728f9b1f3c03947c38f9a01ca00cc7c3003148a63cb9228873b1e641ce479f8f2a1e7a3dbc7970f6d17ce2ee85f28beb17742fa515180b64542986c05b26194bce2f492f29213179c48451e580b247928efc26523bd478602c91e0a433179490c51db80b6476a1ecc6dd07b148163629204a38b09948e251bb808a46ea8e3c26b238d46f602291bc848b0164122424780b2091a124c0590491093602c824c886f016c21b443b80b610ea21ac05b086910ce02d84328873016c21c514b80b6452a125c059049508a602382288197010c06540c980860322103c5eb040d0ff62f483fc826f011409b40e180aa0382313c5e70c4d052602b8148819b010c06646018bca1802302c5e50c0918962f386248c47179c31146218bce188230fc5e70c3d089e0238226845f011c117422b808e08aa116c04704591036024840c8c07179430146078bca181a976c04725d94b1635492c4a5ab1ab496a515980b2456298dc2ab054e3eba98cc5750bb54c5e23886908f831f0400c53158e6e1e2a989c0ad0d214c4611b862f21bd4c3e3468722a29b1afc30748858f2e1b1425387b7229a2212986c4ab22a14c2e38c871d0f114c2602a805905dd4c1e39a93058caa1e2292fc7610d9e179c325925ea607016c2a153018bd61a3411582c2a5ff11a426484a6a5fb1cdc2bd878ca5f7400416990d0a2eb45d42d385a51c2145d670b85a91c5917fe39a91750bfd4be6835818d1f754bde3b087370aca1e3297ac6c70d7e333a95fc7610a891e4e39b92be8f231e4438b8792a5e7115c22e83fca5e31cdc39152ed80f6009c11552e98afa1762811c7370af21e2224fc6cf0cbe13b437e4075810a020c023804500fe020424f8075105a192c97492cf20454ba618a86d1051e0f348d582ec80eb011402392cf00e942a62ef90a8a4b7163c29150a98d861d648544075893e01d481148fda4b623f2973c6290dfd42a611b860ea047010c02392cb251627841dc89889f67011402492e680eb4b8c03a8083003e091496f804700864bac1e792e925da408c1dc89b513fe27d41e5823721520ab47d95023808a011c4bf89b11306268c1e5823721520d0c811482f905e0b6a977c7370a454bb6023804325d6277c1dc8984a5bf179c96f52eb863a0a2416152e98eba3e32973c5750a393b3e0c98ecea5cb105c7a852e3808a011c39c917ca5c31b3c27784c0a5bf192c3af8908a5b70bdc16d52d3a03a3e940c9905ea59b1b3c2778702a587192c45ac6cb0dfd220e4728882893f01249628aed0bba127c314864b15fa4b3438c87210d1a1a1496189fd0e624b4c96a8315234e26b458d86a1041e1d4435f85f3116a242c45f92db0c1e08c417652c3808a011c96152cd893e192c57e862900924b145768045008e4b3436892d5135a0c548d38b1b25be4b4435f87510d42177439885f3116a242c45f92db0c1e08c4176828f25b14b7e0228047041e4b42966c49f0c962bf43148049258a2bb42ee8045008e275c36192cd14421d6411b860f117e242c45a92cf0c5201249628aed0bba0114021801d003e011c4fe87310be61a844d6831d05861cdc29082890ef64b7619b8722a5b70f3496cc3ab14b14b5e1e983eea5ab010c023830d050a0b0a969d2cd010601d424f864b003e091c4eb8afd008e288411b90aca59b011402392cd25a327f4967c38906a54b3602492c515da010c023820f135a4b2e18e82c8a5931a24381449f893e011c784849f00924b145768f4b0bde3dd2963c2511e353fae36784ef0df93e3636687ba9f0f011402180491f1a17bc7c3449f8e6e127a484c6cb0c41127e24f8b1b0eba1b343c586ff07be1eea24fc49f153e1b3c37e84c509de2b5c7f587470ebe1d8457e8ab90d7e16943d78909121622a4855c04500921484291854b0b1e170a7f5c49f153e1e2c238858d0e46061400e801f07120cda24fc49f0b4e16a456b8ab90ec215ac3c4449f893e20b636883150dfd127e24f831d258d127e02492c515da01d400f8083135a127c57e875f0d960914310449f8d42006c249807500fe03844eb801f010618241238a21010a008424980750c1210d43a8827b0d8a1e5c02383cb046e127c15391ec893f1d443628797079608dc7f590ab093e20b2962c5e525894b1e02180470591230e46188f311014b1639a86550bfd)) (q (ReplayFast.packedGroup 6 0xd0410854a582c61e143bf94a3829252860918722a93f21843f5549d851a090c36b82eca937043c097549986660a4c1d3549782560df442687f4a92b1ac43004007800e0302a49c163292309a41c9548f8ff204f22fbc5f708195236076803b009e043c3e686f58fde522a377c6f50dde1a42a45c19f02595226088818b025951ae3c384650cd2181c3c3946b0d5219a2a43c7430c0d13064308802897712ec26054858b8244fa42dc40310b61f82a41c66b290302342c0547f8216140aa3ec0870b0151ee0828500a8f304f400a8238a8ef116421c54758e2e147aa39c53320a951c60b78580a8df1b8c8a3546d81220224280546b8f0e19aa3f1c09b0fc547fe34b91fea8d311143e854678d021a3c1605465870a0f9aa31c25b007e013c0a7924686ff07d40338069104a2134410823d06fe18b410a54618b021cdc3af87228a231444391545f89620382a2ed3690ac213eaa2dc1250e455166087812ca8af04b4a0688d8a8ab07fc11545f98bf208aaa29c26504895146095800f017d513e29d8148a89b15ac0a4544b8fbe04b2a24c0a30191511e21a864509f9511641087f4a887025c06980c128834a543f2543f8256503409f543d8eca1eeaa1dc11502f604fc3fe8808a87305ec40287d8a86f0294a1ac105019150ce2a285412317051c8c5543184da08aa8ffd1ff0f3d49160249244a85f223c3b9542d8e8a1482a15c1150279420e07480e7210550a604d80d29fcb03d40758fe4a84f11347ae54259e9e3c643058f66a84720843e754218f9e20ec321541f8e3e151216ec27f05b94536229914ca83b0a1c348541b911e243aa0cc1f50421505e15b8228a82b1cb490e54138eaa4f7aa08d1730b8d503e08080cca81b1fbc3fd540b81f20332a04c6c70f6d1996264924f0cca21f443a540784ba491aa02c71f0751500e59983b916c91f7e3ef87f2a803491c44d855a8187222406153ff9b4e13246cb53fd8a964dda9fdc74927bd4fe63a2872291ef1b1c47b53f78daa1d9c218861ea7eb083c39885f2a7e70c9c38a53f18d8e1ed29d2c6290be548fe1e893a5247e1e8a9f7c74b0e294fb639f87a2a7d70ed41d78b64a7d30a1416253e7850a0bc2622c6a318894f963ae9370a7c734142648d12a61f0cb498791cca7c311cc348533b8e864cea9efc79f10661eca9eec56b27914e8e3de87bf0e3e4e8a9edc7670e454f663a1917aa6e71cd49b953d78c5242a29eac6a31bf54f4e3ae87bca7a3028401b53cf8d4a1e7a9e6c75f27894ed61e693b4a7970c2c1f653c98ec24f128b2c22522ca0e829e3c75d278b1ce41c4878ca7870cb41d353c1844a1802622c6a518894efe90490a8a4c31d6411b90a924c20db29dec32d074546ce36491b2a7770a541d253b98a121f0a9dbc2250c0d4ed614791cca767223c3ba485990b21fc40955249a492076a9d8c23721a14ebe2078536a75b1c9c99451778e7245da9d5c68f05894ea69d48d3f075a376a9d4c3bb076a33ca9d3c269049548fe33e8683247d4e9638b871b0f764e8e34483a0a7434e841dd83b718d94e8669f83bd182d4e7e045840ca73b021c281539b865a0d5a9ccc225272f1ac4303539587a24e2a9c9c28907414e461968722a4fb49f4272538f921a1f143cf538d8d3a1cb43cf538b851247329c4c0a5018d49b693687a0a70f086c16053738ebe4dca9c2d3790b894e0e8a4868122fd4e063b186d30f714dfe314861ea6830f349a0537d90661eba9bdc3890f154de645588a90f8a454c3cf866f0f5d4dde3148788a6eb18a4207861ea6e7191c30f86250cfa1b5c9b5d21926d609129b8c5750f114dbe36b861ea6db07fc113536b83f618029b4c3f908654c762c8932909924c7448253678da61d8c22b84650c3d4d962be86510f11035614880d505e14d8e1358244a6c3080c122535fa39e0d2c09b535d8806216c039535b8d5e1cec3d0535988ae11643c4535791d61dc49aac8b911d9426e84f909b0a6240fa2ffc65b0bfd4d4e1b98354a6a31cdc2bc878ca69f1f14477534d82e216029a5c2770ccd4d26394862d0ee54d1e13b866aa68b0bc4179828d049120ae41587cea68705a409b5341851e0e8299fd1cf026d4cf6853909f0ede4222183c7cf10560c1a99dc22506a94ce68c39146a66f098c12a88daa66b1fe43e153338e8245ea998c75d0f714cbe2ba879091ab1d5c48888d5121d0c4e189830f01252356462889111aa14d4314854b0f214cb61ea932b8db61efa994c591264f1a8c3cf53258eca4692991c4c90cc94c8636c9234a63f153c89f531d8f8e170a980c59b0b094bae0ea83eea59709b411752bd84ea199a937c31b062e024a184c7cf10560c22929c6a30b2248728f6c54f0ee147ae13f839ca3d309d433551d78eba474e36c87b8a36709ec45344bb8d0e12ea8c3d0ff0ede44fa8a6c3f9086d35f68ab88c0921718b43b848ff8f821f0a47cc6c923d523de3cb91ec91e7179498048938bbe224a478c18b23ad17fe2f285fe91d71d5c92948e580b6461a471c3c71af91996360866491b7177c8a648d9809e474a46ac5df2579234e35692ca919b1ab497548cb807e49ba464c3c523d122c63cb88b0917f05a48d945f18bba17c2095c03d025518362ef860c842700fc1094215807e0852108c03f0421100e0208402880b010420240c38076030a05fc03b017d) (q (ReplayFast.packedGroup 6 0x10c43b38540991b32343d752ad8fa24ab2a75c6b1058953a623484a2a9cf1a042c254e58c521b9229ac53529c7483c5a354d58c621dc2a62c33d0be514d664694e10d721ebc488890d1226227c3e287c70a6a2d44a628b4f0e661e943d191a30b1e1a4c5a48b4109b2170c372854b0c5218ac3c4875f1695531635c94e10f5e24343e2853516a245fc91f8b530d7216845a3879d0d061a4c35986af16822c7c5a484d90c6250bc37294d5298953862d394dfa2be2d0aa6ec3d10f75536e487888f0ee153668a99256a9af14e42f954d587864732a69c5390ee153463b893550c19168639e85a0a99f1dcca66c88f11c1532e3b3861ea993191436586fc83d307a42b685d8a98f1b3491a54c59676238410788670be552f6a0d91f6a46709c4117479d8e4a48cc5a3879d16921cb45a885a18b421e9246ac45f08191e76a5e85e524662d1c3928727169e15d42cd8c670a362d0c205879d11a9530e323878ea983105c90285a91222220c25148d5a4662d1c3938b4f0aea1c34392879125ee1e343238b450eba2d2c20b8b530b522354902479d96861c949198b470e4e2d3c2ba851b0a3e1cbc59d834b0e461d843af8b4526d22d2c20b879d225152d635486550c020d3c3c8535187fe1222919d4c116a21cb45a494b516a61c9c5a7875d0e5e2cec39283890f164d4497b864716962d148eb8b430872168c91954b5a96a2d44a60c725297f167c3d254bda3462d42a5dc6b90d3252e626c86e4a96b1c94393872d0e5e2d3c5a48b3b297224343e28535169a1aa496286550c020894a5a832d07121e442898356a9731cb45a485e50e5e2cec3938b4f0e121c94a5c9257247a2d2c5a686470d524dac96f54b9925224b42d285a7168a2d0c3b0856522ba060c978832f286552ce31482f70dcd50be35c87490c6239148fb5353844a4b8e16082c7063603228b2c47508191e0634b87810e5a0ed43cf858f0b2e249c64c4c7f8d1e161263ec911121e22ec44785f30ee608249a947818f0214d434b83bd07760ed463c8c9f19422fd43a282251932165c3cf8727194e15d41c493c5138b1c7c1aa49b798fa2442493c1850b0d1e063c0858f0b2e270c4e2818524291e0629a86970f3e0eec1de87250e4e1e0463f8927136e26d46408bf10d620a248b282c10c0e180416382750636102c06492452342028c97e871f074d45962ba91650e3e0cd43c68789268617ec290516597e20f3c9c94781865a1e0465b8bfb17fa15d41c483550f2217ec2cd851a996f0a2465b4f97844a1ac41604cb7879e47323c0c32d180632dc66445358d2e14d43c08595076a1e7c1de87250e4e1cb44938c03194e33241968cb785121ac48b24cb1916e237a642d42f121d2ffe9948b4097f318c42f985390ee524ae31885f0924f1c9c3978c848f0314d434b94b70f3e1c9c5a74539916e23ba29ac78126521c242c8872f0e5a1c3439284d90a6a1ae449383b5077a14e44de89c118f232845fa8389044a1ac41a9860706aa04d4099840908160cbc01b926f05160b0229cc3bd0a7246745f84539877a0cb41c4835506ae04cc29c919d17f914e6971832d077a1794112821f130248ac97880cb006e1d843af840908ea0ff45f98bf917fe103c2d287af1222243c48988c511221f1c30885390b8e0d9c0c781a5030a3e5a493ccb10d2e1ae459d8cb723ee244444f86e50c521ba413089130f8e0cb45a4838906aa1e3c1128761163e2d14a5c83030b4a15342e3815b124e24ac92454619026076a658ccb116762d24a5a82250d62181c1c493b78a2e0d4a658cb3b125a24a45a494b50d6208949db851f0c0210242058389026a04cc32e924506aa49bc1978bf7018a00da3c0c78129752fde16482c504360a2c01b47818d2e2fdc3c0879f0e5e31ea657c62b0be131f644f86e697ef1a5c63e8595077a1e7c396832d0e6e0e245fb835498fb32dc29a86b918fa24448fb8c8d8eaa2cf263ec89f07121a5c35c87910c521b9c17b83cf07d12fde658822517ed14d629a85650a9631f46578c8ca1b7454c3d74c8d99320f1c6464cafa6521c24a5f86b921b531f629a85650a9632bc65b86b918fa31ec3a985a521b753048b987ae997747ec3d74cb7865a0f0c659c185074532be34b872f0f3e4ca43c045358aca152c35c8cbb196e1ed448987c7298214d43c0c595168114d62a58565197632dc35c87b512261f1ca60890f112252cc2d686970f3e1c34384872d0e5e152c657853518f60cb465885e50af215ec39b94bd28c21e042898cb30c0a451430591ad21b5530626c85910b8532eea5987370aca152c34b86b90b1e142c287879f0e121cb439791f71222244c44f87c729820ef4a5e84d90dca170c31485a5197631f45fc82250c095306287858f0e6e152ca5c84d9297b32c463d85e5065a1c8c3bf8356a973170c2d28b44a9671cdc2b2854b0d2e1ae4a5c879f0e121cb439791f712261f1ca5e850b296613642e194bf8b4a32741da8b44a96752cc658939918f552f635c91f712261f1c2a58cb70b861364a5dcb41076a326265bc5a50b4e45bc65b54b98b2a52de2c88b40a96b2cfc1d98b1ea9672fdc1d98c98a7831ac49e054b18b1e45ba722d1fb0dc913fe27f8e44a95f42a411b88c710860dc29b0c65326c2189aa56c66100ea024a3c0c7810ef61c8aa55c2d9047152a607381daa94f) (ReplayFast.packedGroup 6 0x13474b553781420382a9ad1c304913cb6a6686e69e173c2c79682531e353c2e13082571e153d967b28f590b6e3d6a7b2c5c10b723d92a99ceb30b823ac2a98c7ff027d54be775818b1da954b637d934aaa5746e47ba542f8d2a50ba8dcc5e50bce46e2a52c13f256e155a8dcd1b9294a54a6317863117a534f63158d3caa4f03949235523831a548a02fc15f00bd549695080d0aa4703b404c80bf0fb71f6c0ee5521a91e203a50ec5e50bd62872a8fc02b01913b962f78ee4aa3b053409f5513819200ac09b55118e3a1512a86cf751ed21dbc7a154a58bca179ca50cbdd0c5a2f5206cc0d9097d513e2f385eb049150b62f285eb04e208aa479c07f0112041408588f2a78320ec3e7492f925e24c40494929925224b404953599ed23d842e08ef4a5cb116c2065289863209dc37f51c786ce3aea4f8c04513e146e62f285e720072f5c5f2862b17bd3f8e22d8ec895a317942f3807d00f6199a41bc019106d2b162f285e715962b143158ad09d930414281482b90560c1258bc10509f52b4e38e871908c64a2254dc71d0e324d62529c18302fe481a44dc71d0d0a1a2c2f3805700aa016c565854909862aac44d8a86943b09bc11549fb9ea23d942988ec893e304740519206916717942f3808f011a199a44dc5a925c91fde08585008fa71ae43a491f68a331d0c9e0405d809e01747ef45118fa6155a031c67d0d060bc2030c86f11350176750805300a240147fa87f70c321874288805d0f121e2c29d94a480bb3a840288ff500a640143fb861d0a22528402e89172015017628c85ed00ba01447fa94931ffe3a8402990050fee187428894a10c324044304806300c21dbc32088b31136547c8e381488a3301740288ff529263ffc7508053200a1fdc30e851129421864808835d1fe21464805876f13f654341a081371fb5274e10183368a3301447fa8ea100a640143fb861d0a22528448b451180a640140288ff50fee1864808861d00ba3a8438d87370e82524c1ae8fff1fe2146480585110a2a400c4f88fda92371ac48bd47f780a23fd402990051d421fdc12480310406246c2ae91b90291246e029900500a23fd43fb82490062245c80591ad1fe2017439b874129263ffc28c901108b219a228cc7410e6e544c3b7900313f614641a08fda922f0594a2747f780a23fd48d68ff100a64014048808d0fee402c29d8437006605223fbc0511fea09a47ff826b2022023402e854b0ede1e444fd83411fb6017e08d813680bb01447fa8053200a04e475087450fee017c29d855d20160c94101832d00ba0924126826b04d24c948088fff0ede28745298b1715f21d541e3837111d2486a02ecea100a640143a2805f0aba0cb40288ff50a76402c80787f70c3210c49c0901100ba09a41208fff0ede28745298a9b162e274c13f85a70d8a238c569889782ea483202ec053200a017c3a288970a7601747f489171ffe07ac48d489780a23fd47508053200a1d1402f855d040614ec0468161049201747f4405f80a23fd4029900500be3f8c0b1816523723ffc80586190ede404202fc3390012017c7f18135238e3f6c44b87ef025d3f8ea16874500a23fd402990051d423f8a8e3c05f00c605840b28fe9201654442af47f7a85a1d1419c80511fea014c802800900be3a843b5951d1fb604bc3fb888d2a3e471c7f1816302ca1e42a8fc053200a017c03185250a76156c805551d8236057c0a487450aba0d2c97b542daa3a014c802845708a650b2a8ec08f0e8a014c8028ea10236547c7ff834b2a39547e029900508ae0244047808b0e8a246aa89c76f0bde2baa432c865113527c61a085ef13e13f8e0a480332942187421b491780a23fd40b08053200a3a842ae8203049206d4a8984291fc6524c0f5834b237e3f6c0ca8916923701447fa8053200a3a8448d82490062080ca8ec55d0291246e80580511fea014c80280571d42186430e9513202252843b78149123610a4049455d8a7e1c8a02ec053200a3a8429f87230a4a402ca8880511fea002402e805f0c32544c808855d0ede3ffca49833906963f6c0f181a110221fbc095455d80ba017c031855d2a372264a8cc81303c546e6047808d2371545e1348248aa2b046c0af8148aa27186430e8788aa2316dc807550f810e13eaa86c15f02c63f6c1a08ffeaa1707ec11355098206031aa83c33305260e82a82c167026d4d8e31393630c3d53e6303827122f532b626c84d11959538e0b591bc92571ca449554dd8eba5372a6fc10902160fb2366c6f90de61a4229ac05700aa074a1e8c535169a0f443668b52a42306149088cb28d9b249c3668b4529f22d443ce859b168e2d0499488fb22a64814a6f43d187a2489aa70c70507ca1e4292fd1a1012619843c84c8d8b1e249a5ffc75523ed1b36a7186cd16a614d45a694e117fe240447d888f22a6495c5a58c8d0f3a497c9fb94ed169e18a42a587490ee132365a186c51919540e3a29390aa0315949e453a58e0a08249d254ff8bce1d9c9fc54fd8fd2202a366c7650a6a2d3436694dc97ff14d45a68bff29ee2d425ffc79d17fd1c1e93b87058e0e19f438248eb8bbe23aaa7dc73324a153e629a8b4d29ef1aac8bf534f8f3e4d3c3b854f58eca1ef29abc6bb0bbe18bc9ab54f3917223ea29ac53516a653c61e893a2a9df240c44f86e4a423163423b9210a9db)))) (q (q (ReplayFast.packedGroup 6 0x52be3ac94aea8bb116ca2e48f1807a23c25ffc6b917fd1bde13a86f6ac671144b1d560d82aa58ca943c057250d5796139960caaff0554abf559581d65792ac5c0eb2b15563e075958e89cb112c272556f88a65652aafc2512abd529e07e956ea5131ab4944548b82a6522aa21c0e528854d9612d94a6a6931d7c9b245e38e964d220fcc5e303f115660b28558ac8709c4b2145f788c617dab11c4592c45588623196208bf309c42fc55a382de568aacbc26f2b2d564622f9590ab9f09acae7559d8b9e5672a0cc251283123ce33f88f292571a544955557831a555a475c6c111d5532635494c8a82f09b4a0b508381d6420a7f2c0f71fc94cde3a89336988b1a5c62248db8ea2236a46cc14b11b123263cc88c8917f011445f5665aa4a20d259fc3d1167d02ae07e80aa80bb013402e553781f254da9ccc74327314da62299368a61b115498651df83f6477a8edc45323b5471602391c4acc71b7406f82f4a71f4e3c5ff561f8662587ab30c30d27d1597e3ae9238acbb360c6ed83c519a549e61399278acb7103401780c6acb309b4113565784ea19b22acc53d029115562aa806f0ab1595608280ccaca71d0430256518a5616d4b28806180c2155ab28c52b09321062b27c7670c495936048808f048a00c40a4564b809e05443e853d9844e4f64114564984ae17bc0fa8212ac8f1cd4300531381fa038405593128def1bdc15c8322ac8b1a0425f56438bf608aab20c2632c7f05743e8563d8d5a1c02b1dc15d0ede157a006c04110c61f440068402ac73040caff563781ca025c24e85b92b1e458427156358d121a3c2615633868204c2b18c105289158be40881daac5b19f434482c0ac571d842a4562981fe03828cfc275233d02c605880af0d21589e08582750df60c8ab12c1090a05588e30984af0869588637d91e8ac3f0cbc01b561d806a08a2a29c1fb28a5586e07f84faac33061c01b528782c24a1a432c8650805585e197833108e558562348488ac2747f437456118ec21502b07c455086954660739518ac1b09bc15f560b8a3a146c3a291bcac131aac8a755d7a8520454aeb547da5421fe4069800f02790bce045947c85d70bcc34482eaac0f0a141858063058958161d98b88ac07240c45d85f4995f1a546575275862a49d2b00c1012bff028c06355fd851602caafdc27f11c557e68ba8e50a0134024897849b224957de365861eabeb22a48a992048fdb05ec40287ec85c7043c17155ad888e0fcc24c95aca8b3052ca2c55f3a9fe04daaf8c6a90c014f0614c822c8c834f0432055ef890606b4af5c0972bd557b63b7855aabd7039406042b5856a1a422d5c5b10b5557a60208447248d1f6e3ed80c0abcf115c04955e58136562a3c2c77f0f0a473aaf1c05325595786082951eabbf1154258843285931b8427c42bf857e1a0c16455dd86720df2aedc1412bb3130420e55d7a2f204f2aeac16f0965574e0cf95d183ca5144408486590ca155aae7c6190491573622c8436ab97089c48d822aaa4354840ed55c982020322ae3c12b23aa076aae2c101018d570e07884810181570604c80c0ab7f09dc04955bd829e098c1c0c13d07025526426880085c7052c1719548ab77025c07280d2ab731954adbc6a90dfd56d622b8432ab6720440f255b182420522ad7c0a101f20322ad6c533083156ae13891b6ab53046c48b55a789c6222c44388632542100c00980d2ab4b1b643df55a388c2173c2c0546980a651a2ad0c1ff066d0d4600d802301250d261a883490e45514694a945090b7005c007848710b60302acfc48701815676230810909f5566e09b8737239d56663b0875f086d565e1a4822aab2b0fe48a684330daa1882a44c1532911564e05280a70d21002601e81e51022204c3f787d1001204b244ec89d070556462fd840cab1f1274069558d85b20342a85c2652a15562e24d80d2aab700f4aad558997162d841d78bd889cb0fcc305841a8967010c08080928187111c0758481012e030c27244ad895a12cc3485587887e0fcc20c8403102e21aaac2c6a91fd5560e25a84b70d21560608280a7018d55fe0888341025555f6046808f0c3219aa963c255258d454622c861922a14a7e0ee929f0aad55ee3e7884d06f92096412823ca80f00fc0a8804f08a2501a95ac157025a4ad42ab5579805e0382abbc25103ea0852abac27704de1802ab9c5650e6e14820cbc14b021e065ca2b42e3a81a04b2055c0ab05c60382ab8c1dd23aa04b28cfc10b233d55be1738247005a0382ab6c0410892491a7bfc1a1031e3dfaab5c6b32a753b2e2988eca916f17cc45b88c09edf3d9c2db8f6eaad302a490355679dae170476a554faa9e3be41a18eacaacb039c74d5563867e0554095556182965526087813ca58f0d8c1be4d2f8bca179c6958d2f0c5e34b2783d549258e3c1aaafc343283155760ad81531d65556e92387f3025955660238043058d554634687210bca17ac38c82c5058227c4aa8484ba48e1dbc4258382aaaf03b4aaac099017d50c62f285eb2861554e07b80e91d3555461ab822a9a7b053c1844d379a7a34daaa7c33f067a3a9aaa6c0ff2a970284064554984ba095c77b5547808200fc77e554583ea4a02aa1c1a1031e3a8aaa0c0ed01ea3a12a28c7ef28a154fe0118077019154f61a78a1caa771c643d155399eba17047b34e9780a2) (q (ReplayFast.packedGroup 6 0x3e3abedc28505dd5f6634086870dfd5f5e1d68c86afab56bc17757d38ece1b5c31057d18112021c1c957cf8ece10a42a057cd85620ae434857478b1a1a043479467058a086cad79746af9706647d257c98d8a32e2be3c3f123b20faabe2c6cb0c455f0e9b4862283d307a42ec856924ed193632687670d9610a430f57c1862a59a2bdfc1cb039a0f4ca9b57bd85ee3e5abddcc19075a2cdab8cc29907625c62bd7c30b2f3a0a141f3867d05da0dccbd7579f87620eac5b45719974a2cdc34c84cb08d25e7c91855fb8d8e57eaa92c7710dca152cb8c54eb851253aaa65c185106b488434783a4816f11a4265920124621b9424782610c5202e405b94cb060a103c41a952509495e863b393db2f4215029edc5e727b5532e36b94caaf731b2c3b386450c3d5ede195839caf6b163cbc257b38d5a1bfabb2c6cb2ec95ec617797af84620db2658c63119615eb634b879eaf57021c19157a98d721b1470a57a787965ccabd2c30b2f015e8e35993ecaf430cbc909842f23255e7e155848eaf3b0c2cb6d579b84de58b494457998c5e1d3c8f9888f0c1e0d8c3b957978486464abc9c0df2f254dd623486e526ea128a0f0c08901ae4d120efc1df00ce0782bcac6a910595e464818901118a223cbc857938dba4fdc218963509760bc4231831528fd5e46b7883630c1d5e3e317929b91924a6c854578d905a5e2e175826b26895e260b18148aecb1aa4bb2578788c613eabc2c6b9271d5e0e13f9762af030a147cb54d38c62534c495577fa39a1a0c9f656cf88d25b3abbec67707395a9e36896a6aef708dc30757798736229abbbc62f0c195dd63a4923caee7179c3318f74aee3028cae4576f862a48eabb6c2fb0dcd5dae06f86dd245a1a3c17847a78d561e9abb4d43d2ecf1a1c2c257658c8a1bfabb1c6c908d21f2abb0c31d07d95d7e18a82eaaebb037c0e8575ba53a050abacc68905895d5e354917aaeab1ab41615753aa6e073ab45d6892d161612ba8c62d11b55d3e35682c4adcb177cb7246118d7e184271fc6311c7d5d3634a88a6a94f099ca53574b84ce0c8a687cdfd1c2e132c7254cff9a1e33faba4c285262d5d1e691814703955a3e142968e9a471a3c23a84772ab200da687cd230996343aba2c0cb2d36029c2c557438eca1c8aba0c6ab0f415cfe2a281c32e435c842c6573d808e01141ad573b8db650f2b9cc4310ece1b549b1573781be0baab53c30d2d4d5cd611b8610ae671b1c8fb5731a2a61f4ab97c0cf05bd5cb631685e326aa236ab95c1d1039a02a407056778da259dab94c189030e481a99ad335027d5c9eb59936291af235cb0a5725913e22bab91c049008e181a9f7c5df27dd5c6e314971aae43484cb8fc68b0e45484e1979212ae3b587c391571b8a322f6ab8cc4c50ba551362bf944cad3b1cd4b4e5717889e1f42b8ac6dd097d5c4e31483ff22f55c461ff95caae1f31943158c6aae1b1d7c30f570b8e361c7c3c7570988d2229ab83c4990c195c1602c805b0c4d20a611c88290ffd5b1e35b96c6ae0718a428c8dc8ae03201c0bc56ff844a2f52b7ec6290a32372ab7dc1fb048d183e35b862f0e96183ab7cc7650a8119d633a848eadef4a8c0ee47db813203b40c687daadeb044409556f39b8e146467856f18c5e1d2c3b956efadb2364a96ec033006a4b72b76c4cb2c295bae238922cadd311dc23a961f006e086c1aa56e78e961832b72c6c10f955b8e35d96dea62f1b7498b56e18d2a18c437256df89961b92658c92b19621b92b6ec26905d55b6e14296a92d4e477c1604f2d8d2a18c47968730adb318a428c5687865e5a1ab6bc6d30ec61882b43c2872d0d5b560238043057d5b4e34c86951c014fce3a793f2ada31d9c48456cf8d4e229ab66c21b058d5b2e1a782bead930a249e152318d7648c2b63c62f0dcd5b1614783a4ad8718c473256c184120d1a5fcc69517f15afeac980c8ad7b4b8c05182c6ad7732c437356b982060332b5bc75f0c415ad6226807310e6138ab59c05b085e00dab58c6870b195abe08295fead5b18ac73448b991722372b55c62f1ca95aa616295af05d55a9e16295af27cd5a9602b805503a153e6a7c866b22f55a8e3a586b70c5e183c9aa8772ad434864b4fc60122ce181ab4ec60729f2089a916c6dd24595a6e05180caad331f2c46e5697863a5a563568702908309fc195823706da0b6c4188840ad2742e41568fc4938b1c5c4e25387850e4e1ab48c6290dcd5a3e368830d0d5a1bfc160862904125a3634e872d0be5484e19892130b195a2e23b8036ad1311d42c256878436081ab42c6950c6222ec44f892b08fe1b92b41c6ad05120b02b40c6312cff32143e9482f846e20bcb35567d84ee19b24dbc6b90d2a1f4c31889b6acf71d743dd56798c5a42a2b3bc2850d5a1a42b3ac45908651cc639886312c7559ce33e87170f7559c61f683eb05ee0dcca67d4cf0dcd59be016828725c522de34a862b116e59aab36c3cb2c76506c3e952ab89ea4aaab35c62b215159a60f683d307d9599e405817aac830dcc1f4563b86ea1d3c3b9400982a60022a56c65f29594e3e34b938e90cb112443246f582a61bd2ab8c1532ae1554633f9550a92f0554a4b53618e3e4d829abc75726ad511e22a9446a96b1144b2047398e7252d2a46c14d291952a60ac94a8a9831b14a60546b84ee51aaa41c4652905) (ReplayFast.packedGroup 6 0x1e6458586e10fa6243c41e883f111e5a14698859906ea1cac39883ab2c760dbc3ba86290c7a18ec0a883ad075e316472086b10e8218048bd8dfd0412102c1a3810f2ab64ad407184dd0a52140c7af93f28b3334c49c185992846610462c54238b3234c41d983b5165916669c18b0b1a620f1c3e989110d72166469396db2bf6508c66287292f4a3902b6dc6e10f3205d46fe915d0d32385c27c846909963d7cbbc5423a70634c42cc8d2715aa0cac3a783c716161f4c487883f2d0a2434428888f122222ecafd839d198a19ccbd28e41136e5a04318942f125653542f9837906ee03dc224942311951666698832b0e9e0f1c58587d3121e20fcb428911113e1ae439386972f0a0ed42c7859916be2f1cb60cc7f11414b5e18592d6a94b0544a5244d389a6128ab42c051009e0dc2a59c6e52e261232450c51929663e5a2ccc7272f0a1f4c487888f122222ec35c874f136e5a04a17892b29aa5a1407b837906ee55b44508598ab0b602470d4d31961634c439383c72f0a163cbf88b0b1a62561439383c72f0a163c1da86970fa624341d788511222227c45d890f0d724e0c3a7832b072a57ec1ce82792d821d14c1a8c672db62d045a48b432f7a48c2b60cc6716b62cec1858b590cf209e444f88792d0a56243a086b105820b1410e8223016a5bfaac2c727078e5e142c797f10e4e0f1c1da83b30d2e1f4c486832b2f0a163c593968910a257ec1ce8b1f04f2319c594892512421f4c488889f0d72132c91886e505ee18bc59886d707a6161cbcb82eca7d71a64b6f4d31912e34c27e0d5af097d34c67e08b0b1a620cac1e387d3121a21441ce867304f257ec3a2890f111e244444f88bb27061d3c633859b21224fac1859668a7d7332c65c8f97196a0bdc9184fc196161ae49c18fc1166e166c13e97f111c53f061e387d3121a21449c18897303a166c0f683d30b0e5a6c7e04d31a7064fac698872b078e1f4c487832b0e9e0dd44478731107a58ec3ba86290a960eb45ec859b0e821ac428f860102525b02698d38327d60f1c3e9890d10a2244444f88790d720cacc1f88972bf60e7464382790ce619e418595851a621d0435882c1058a087411180b51a125bfe26586e5091a18a4b885585a85e132c68453ebaf3e5eea585cb0b076a56145e5958516160ed41d9874f16664facb7f8b4d078e1d3c6338bb10d8a47dcb6d890eae93147c291857308195bfebd389110b3616145d0868108ce1a3c23b97652dfe4b8aac2cb0b2b0a0ebc1da83b30e4e1d3c5968b5f063a5d245a3978187a65a9abb7c6d1105a5dbc23181050cd2179cb5f56a7850a1ab4b535749af4e244448687c517361a8c993858f0b0a60ec34785dd1f2e2f1aac2d7c12b095c263519708ab0b0ed41d995850b365fe2ac2cb1f0b365d22585d3832b0a2c2c72557658bba1a7c3d25749afe257ea585d38316155b6e41f83c7065607b41e997ae96171d3c1e38c672fda24344288be7076231b448888bb0b360cac1ca8b0b275156163a783c72706605cac28c590d5a5d2448888c5063a2f3cb6d8e412eca3314bc0980f875a349abb2c3ad1a4e146431486452152391ab6dc74f2706605cac28c59078e1ab4ba485dd12220c746fe869f2eca33141e996daaecb57ec3d2817508d2457470b5749a3ee486cbd386c51c8e3314ba48e16ab0b5d943a783c727065614486885127066042bb2d83d12224e0c2cd97652ff2311abb2c59b2eca5fe6bfc8584aecb166c9c18c630bba1a7cc1d980eab0b1aa48fb921b0d8a561418a9764b02f4e0cc0b984187622f3ac0bd83d121a21442cd9816b07b4e0c1e3874f23ee5f04c1e583f98ce345ac1ecc672f915d96bb292cd1c3d5616be4958525e95d262f39748b0771e94c1cc4670b0960de35692ccb06b223c84847a58f321b1c13f88a68e7f1cfc3d258338e5658eac18c21b2cdd60be2d29806b05b1ae41e3832b0d321364372862922f60ffc24884890cf206641ce53b7844a4edc9cc573985163e5aa0ed41d2e7160ae1bc83772491137e3cc827d0d36229a1fac3c70fa6244445d890f0e9e0cac3cc85dd0e5226dcb40942f12561c5407b837906ee137c1fa935ca2c7153c8b15091925653541ff854b0a353f067e081b103523e7a7e0d091034a3f02a6ac72929a960a60d2848e9bcb134426c8de4b04f136467d582581e64922c11c4ef0bad6086ad781cab03f1174291581d86560e74464827d18092c2e3a28b09161616142c386810d1e11dc0ba92e3073a082410d82250ce65a2c72b811d0e5217d4c0dc3ff0a456066394869f0be5605e1e3832b04fa6056bf8839cb0270e1c95558118b36161c2c281752ff22324c07d7c118095fe6356831d0d1e1a1c23b97f905896036356980a982f603460b83ad166560361d583b116c9602e18e82bf2c5a0b04a1bd4372d2d5fd636e97f4b013037c1e9830b0dba4f9ac03c54f0b856016bc98bc2b00711443e855858c8a56128cac0bd0d4e4652c00c5452fff1d9c8ed57fd87a60bb2bfdd1db0a415fe6b4b84f701915fde31788eaafeb037c177579387a65e4abf9c4d9285d5fc60ba8586a2d3169c8b457ef88621522bf6c7d323ee1b1471157eb8d5a20b2bf4c5a709a2170abf3c6ab10595f9636285a90f6d5f8eb4b86ff0c9e4aaabe4c6c72f915f861e981ccafbf070c2a457dda03a063c0d290172892))) (q (ReplayFast.packedGroup 6 0x313c06785a725fd0f069c185990232142435c85291222227c1e0867304fa137a200c8570232166429493831a6209f42008b370b26311a698c32b078e2434428839d10ae18a408c85990a5216b49c18ccb07625e545ec4ccb82ea0c543688b3718c606640c786a90e8245ec38083d322ba102cb2a84fb03d63e7a42bd3830b320464284862f0c52244c3e38529078219cc13e8b37188e31a42c984d927e6313c9fb982f18a50f0619583c7121a21441ce81752706166408c85090a52244444f88790782163c42b83b12e3229de8ae8bb490af05d459b8c4703321a6441ed1970cef4574627450998da0ec45f344dfa972311a269c6b90dc911ae076924888030c54368862912261f1c487883f1222220c08c85990a524e0c1e3874f065609e433b827d18c6311c2f286a9262e1c0462784c50b4e4bfc2e180cf0ede5ec21e0c6b90b5a45bcc1c84f907823d7c26c84d11bd10f063cc88a709be0d1e34c8c4682ef1b14b67411989a616642949383078e1d3c08c87d323ee49c4bd386b52f924bd42d28cd308e2179c66086ad2839046695a831d2daa1ab4195874f078e243c41f968512261f1c4868851111e244446288bb09a60d1c14c85990a524e0c3cc8ccb0bba1ca438a8a772c761dcc3b8883d06f20ddc2a585530a9e1d1408c8177196a29ec6fa96792f4238120bbc72930321a7c104803f0be20b0415f840104f20a2c1ce80c902ee038c9dc411996a22e94afd976507820464235850910ad29de3cc832b121e1d3c9c185290b320d1c26989130f8e332c2ee87290e2a4ad418e83c70c5a18e431b94e9266a32d453b8e052bf61b2c0ba819d1a62169c8ae8de8a66b53a49c185290b320d1c26989130f8e332c314832b256a1ab418e890d10a20f1ca1184710d9e58f4279858d02ea51241ce8279058934c6314963d098a1d3c487883f2d0a244c3e38d310b8e170c1b781d703b2153c08b9334a8471a7c9f98911284632e29f9c5a70b26244443c91970992244c3e393f2a9d34e0c2948599068e134c48987c7199624445a88ba5284757ecbb2817527c3119c2c64ccb97b2380466585932bf605d40c7915d2312386a95ad2b5270614a4195874f078e243c41f968512261f1c488887909a616641fa8cd31c0e2f9cafd869f02ea4574a7452b5a70614a448987c7122221e426983470b322f647008e5719961364b6995fb2d82508a698c6290ede4ad4b1e43f58b3214a49c183c72fe629dc1fa44d38b324e0c1e3874f09a65e04c0497ec89a7134c195874f078e243c41f968512261f1c488889f10f20d1c2cc85292706561469886930d5a4f84b8886b9297156161a385990a524e0c69886930d5a4f849c18529068e1664b89863109b2508c2499584a847164c70d85a728455c4e9c185290b325c46c0494e98b26388ca17c5a70992508e9f99196a7c3380453b83f51c0d134e1e389111176134c1858285068e1664294938316d22f649f08ba52fe660645f382090d5a0b029f0cbd90ed618c4a118be689a7166429485ad27060f1c3a784d323ee49c490d86c50b4a0eb45a0cbe1300a2ed2269c72b06ea0d1c2cc852927060f1c3a7832b121e20fc447836d2c761dd411886290a9e0eb45e18bd92fa6178c5f043478d624f84269834712261f1c4868851121e223c488889f10f2166429493830e9e1d0441e8519044a4e641ff8b410e1650bca7496ffabf65b060ba915ca9d31ac45a88cb50b2660b4c058cd2a85f18a444f88c510f250bcafd90a929d206740c796c11bd238142d386450b8e5b6e2688e06ad8360b4b6091898b4e4622b60ce1f0c8a388aa74cba5176a2f8423486450f4a1a645f3542f96a232d465c85930b4e1324234848b27e706942e34b41a732102428c8629044a1ac43a097230ee61dc41b9854b0a9e4cec1a989c5026a2d0402b805b0a8e2aea5a0d3990a32117cb0f926f2e7120f66438b692bf605d40ce818f1682171c684915d0992345a269c5990a524e0c1e3874f0fa647dc93897a719a65f2497a85a50c8a4fdc66043478e560dd42cc852927060f1c3a7832b1222243c441883d107e223cb42836f06da58ec3ba81510462095c31485530a9e0eb45e18b510e821b1cafd82370c022e940ba811517c208248ae964f2da20d1c5da840f17ce556c2d3846909a54f863588d3187a65e725a0c5a722ba345a31ec4c929d1166629483c70e9e0cac39383b3076a166459386a30b224f7c69885a708e22ca22ccc3af076a1c9c29483c70e9e0cac2cc863d0b1e4f8418e86ad285e5b6c33786a32d8247dc28c97a5122218a43228b41118a4fcab6dc58f27be34c42d385a50d1e11c423b8583058a2ea44a495c92e8d5b06351869d173950be5ac86a327be34c42d3847116b54f865d086a327be34c42d38471176134c63cf88fb0b1a454c4278d308c7b1c9c29483c70e9e0cac31e932911f6454c42791f70cee605231ed3e10b320ed45d0831d0c7a0894a3385848c7b0ed42cc8ba127c21d3c3b58b9d0bba1a74a11863d1681508e356831d050a0b0416282212edd4fce8548b9ea7c30ed41d78b58a56b13142e14d31a3ee05d4bbe4b0b8d9e4f8231ed7a7307624422ccc3c70a521c9cbc287d31222227c2c8858f0d2e1ae41d783b516b25b043a78727076a14a41e397850b222e743e9890f111e50bc2dd94d48a534e0c1e3874f0656) (q (ReplayFast.packedGroup 6 0x4df690c9166a46b48d43a08dc6a46b0c446de823f0926158491a87170a8215148ed81450b36582c2c35235862236f42cd83111b7a15842f6823f0926146c8ed85430b0a161c8b281b508b6174a188c6731bae08fc2d3831126fa374c3a487af122221e491a8dd51b2a2e349279181186d4df611f92351baa124c2b287330ec2167c2a091db0a3548d66ca92350ce6375a91ac23f0622169c91a8dd30e924df49d652358ec208fc2d384c908d21a8c1888565171a150491a840f29d108fe1888a47149636946a9978b1baa08fc6e88673271e375c6de97971ba61d842b285450a8210ac6ca915d0306464cbcd8a5325e2070c47d82050406454cb3187b119455e6e2c88a4714964ca49c6872f1b8e33c42f2961f25e15e5e6ca87270d2e354c26c93ad0b22240cbc2889f07860f2c37486e519460bdc314863101be0bac0318dc7235a462e3a08600847f369411f93211bad08fe6a987551b4a1b3c1888a4714965e5c48691f70f620f0c65180df23160c549a2823f05d55e5ebc58dd51b4a1f14a58938d1b8e4c146e98727264e3652982c7410ec21594982578b9b4a45262389148851b0a3498b538f9ba24e3c6ea578982de024c22b846109754e3e34b938ea7bb118c9a5538f9baa5df4bc483c31ba219cc6eb8dd506224f74678872f271d4f76bc483c31ba219cc6eb8dd506224f749c7d38f1aa54f766ea872727ba374abc4cdd52f12328cbbe85612f161c9c3978dd327ba33c2bc5cdd10f3e240c44f81ed2f155e5621384baaf17319c2cd8d951b4a16142e985870a521a3c343930d05ee0bc40e08542af1319cc6eb8dd503da5e246e993dd0ad61754678858f0e5e1e7c47d91532f155e263398dd72f125e2e3d88d52af131c9c48687c50f3e5df66ca859717195de622580ef2ee7056c1309248a46b164443b87c52c2a493c1dd938d07fe48d2bb7c5650a8948d661b8dc7273233c2188c3111ba21ae435e8dd7264a328a188c6b50622328c36392351bad0c4635a8a4714964c946eb86c51b4a037cbb7831108e25bac5299199051a1b341e9934486235dbc9928dd70d8a36945238a4b06225dccbfa823f847e466606f8471232610ac8cc5773a64a375c3628da501be291c525828d2c6a10ac8c9576fa64a375c3628da50d6a291c525918b81be0c541e982f105d6074c1008291231658d2170c26704020b84122554584a25512a3cc7fd104e51e2ba3c09701a11e8639987a0ae73166c2c385d32e33059c8de5713a3ea2f6a6becd7d215159462219650ae23153c98e46758cea1b9295dd68d25764e3208bc11727dd5b863688285061a5f5416256d3821e556a18cc3192f355b3e2f29772ac770f6c90854a9831e52a2acbc7532fc918463a88610a7eb1a849fa53e58e6e4f92ac2c6ab27d907fe0ff959698fb1ca463e54e990fe128a29cc6a10c5a4fd429c85e2a9cf18b472c4ccf9982333c20b8cb8a99b4cb4339915503da0f5c34386d907da0fac2c6817f2f1252e6b9580fd03a150fe2ce94e70f42161438b86870f7150de1eb93b8a8470fc43818385302550761eb9226a42f0f4c90b53f388c213ea9dcc7bd0f7e1c5c9b5c67d0f454cd61d58c7491a3023c46852f584da0fc295ac6af2e4548c618e8f9f844a3e5cb16943711a502de35d80b69a635a6c06584770b19332e06f919891af11a446b4bd9899258525a0c89f10ad29de34a89ab8c625354a66885691a3021c27e48578d761344372483d8d6e1b92406c3c519111d0e35793ec8cef026ca1d46738eca16661eb87bc8aa7043ca1f45298d3248c2284c6bb09a25b8226fc7672fdd100695d879e87eb18a4262963c873b0fe420641778e82246a08cc6292fd5006608c859927061d3c00c81772f4e2d441d88c0482ef006408c85990a524e0c1e387991222243448988510f8e60740ba81770bba0e7413e883c873b0f1c1fa981c82ef0f1c2cc9383023200644868851303a05d448987c7122214a43cc83f504fa0ec4bcf8bd90e8645745a886c7174a220c5da839d0b4e05dc26484690d52177c2518be1081e19149b597c487eb05d459b8c470b26063c8c4867687831364468439daf92227c2d684f9073a0f0465a8e0705f61a6c26886e8878305dc2648f5e873b32e47118de905f606ce26c86990dd1006608c85990a5216b49c183c70e9e00648fb927124361b142d28b41076231a4627979318a500663cc832b121e0f042ee874f0e521c541e3883f2d0a244c3e3890d101a223c48888bb02321664294938307ea14241ce867305060a0413e89ab166e311c20093f30b263064627874500321dcc3b885f30be20de41bb854b0aa6232c1ff8521103604a48ae87cd02ea076405c81b2803326ac394874f0c5218b431c863718d24fdc62985a50a9e141c28285c30eea006426d83790f990e763cc832b078217744868851122221e408c85990a524e0c1e3839d02ea137c41ec3b1174a05dc53b44df82ea2cdc6238199033a1a7c41e44018e521d3c1ba963b06da1dd42f186290462153c63496d118a50f0620083c102321664294938309be09e4339827d166e318c62393f30bca1aa498b8c4e89bf10041e09383121a214408c85990a52244444183c706561e641ce817509be0ec45ec8ba52f2a19145f085df0d7e5b3c53b44df82ea0c5436885ad18c6311c665864518d20f4c8ae86bf2f16) (ReplayFast.packedGroup 6 0x188e31181e0ae731b4c3b19704ae1b5a248c98586ae07192cb86566f8d4a5df2ad5c0472b55579e22b89170a7600cc219421d8d620874b37537d80ae016c2a44c7f952e2a5401b44aba41a166c980856118fe1a0434584ab0a3e14743a097d2961f4df4af39703079e2c3ab81d37d030a5c0c2c385352422457454a85a70b362b3ab81c3cf26fb579c6ee985b26fa36fc2d285a71b66369c238916f22ba163c26f8b8f03c2376c1de93a9187260246aa8ca50f62244448688c50f8a42a49c69702a6fb166c5278a4d2bce37746338da70b5236ccc1696890b0e464c2c284770d161a3c34085610e82146c28f84ab2e3a587cbd0821f0ec2081c9be86008957158402f91bd2e72150c04384aab05b161c2c28a4f149a1584c2e97d30a3660b4b0557d38ac2161c8b2808f08a646f4be9851eb0bb15842c385850e8a5e8428d916523b6116c2a181b50ba5616e2d095e71bba36fc2d391491b4d579e1eb95e6b0b316d484655e7a74616643b295e71b664e8c2d194cd1b7d2c3e6ee8b0f161a4842af3c7bf0d0e1b642c681851b4d472e15780be9cd714ac29890569bb3032406686ad2b2512ae22a91cb09fa12ac3484be5869653fa583c05b2bcd2c165828be5079e3762582cbe51bb22c1c58292108f531acc3d44be5a7062f9473558578b5a124c2d184c909f244bab20c58d0d0e50f28f8c2730645393e36c84c29b830f1419591f106da349617b964098af486c90488da979b2f346928dc11c9e0ec462b4e4faf2e4604727585588aa10da8f7c75723dd5c763a2868b08ee5c72b8fd71f0b195c863a287652e41614e3a887b6ae9b0bec29444918bba5d32245c4910ce2122ac28c5e70bca19a2bcbcd252f2e3702c27d81311f561361e38bfe8c43189c31083fb2ce9498e1429262b0970cb41e783a29a4b0f3c69258498e8a514c122826906a934960c2919d18ae0e8c1968d25076e2f32c23c133024d0ea6199829307513bee1078efaa3df1b048f75845865a32cac21c47507f948be0c2922ea4c71b6c9315841814600daa0ac69d282960fe0e680a903a144163a28047008a0d6241cc5b92209207612c8305107220743e8800b042160f631688eaa9a31d3420b86c129a147b63a691ecadbf1aecb6f583b88b210d2bf1c6c30c195e0e2ee97e2acc31ab4b30429b8f325e0a0fbc259053607dc108583983fa0a5ac1ac3cf07d560be87285ef216160b638b856d028a1512c0ed09f034a3f4226fc6d50862137c0e084c2b02f36dcc0ac0191ad95d464818901118a223cba883630bc5534631694d0b027454c3d857f1afe21ec2c08c58f271960162cb938cadbf18c4b6f57f98d9e12e2bfacca907963562bf9c0191afd5fc69049678afdf36ac00c8d64afdb376c00c8d82afcb00646b057e38d4246cabeac6c50d8e326abe9c7170a81490e0ac81e524860df2bdec6cb0d5a5b54bf157bb876230a2bd8c01916fd5ebe00c8c28af4f4ed41e8579f8e925dd4a0d94d4af371d4c5e05797876a2f32649cc93078e329abc5c10328915df613d9156ae9f119c2c553a5863a4e94b7954238d5a0c74a1157078cd21c12b79c6ad2c5a1c0aae3c7b11ad52f961da8be48f6b1ae43da55bf8c5623aaa79c62b107953a6b8386e4a6c7044494cc1532b8d499e2169362a46b0f2c9d84dd7918a18326eac6db0f75374e18a87009ba31d2c34b862f269d371e34b860f29e61e7a659c3cf196532163a48c852ee936f6317862b1cb536c62ba8da58e6e1e326cad7751aa7136470e4cf188ae10da651c6b91c8a48f261bc31d2e9d2e36183825f04c21dca2ffc6a90caa56e498385ff0dfa499c3c54a4b88c656fa524c7d10fce5d1a522c471199507869c181e08c83169411fc753247907866ea977d1baa48d46de8b8d1bae08fc6d887530b4a29245228c370a96153c2a685511ba65bcc94c81e11ba248f4488890d1226227c3e287c7271a19042e341e1ade6375491a8dbd171a375c11f8db10ea616945238a4b29d2171c0ea8d5319e2371c396869d271a4f7c47d83c30796454c65192050da20c540f08da507de13b48d04cf19aa6195435487911b2a20b41c486a3194633c41e5872f27bd4a666e996f31baa48d46de8b8d1bae08fc6d885a51492291c5228a4b2f1622a446e88fb0b8e4e346e386411ba24b1432a87050f22102c94c46418d721a5c37486e504c203cc32056f39baa48d46de84c52f1623ec9c68dc72f2e5bcc6e84c379baa48d46de8b8d1bae08fc6d887530b4a30dc6e8923d12261f1c2e196f389b2365261bcdd5246a36f45c68dd7047e36c43a985a514922914a7485c30b8a131407a978b11da23ec9c68dc72f2e374c39393cf0ee21dd461b8629089e098c0ac96f307764922bcbc6a9098a195437e86cf1b4a13246ca578b9baa48d46de8b8d1bae08fc6d887530b4a454c90287af1b4a1b1cb758ca2a9d322a49bc91530e4e1cb43d78dd31b8e1ad436395b9062a328a5c6cdd5171a1a5ca744b8d9aa64e3c6e98727047e36c43a692351b7a153cbbe879f1202223c3b887750c520dd4a0e8dd129aa5bcc5c683bd186d53a6a0e8dd091fb134434b85c311fa1e7a9c7c3d727a548d691a94cd1bad48d62cd923518ce369291ac23f1b6216a46ca8b8d0b2e450a188c7490f5d08fe1888dbd0b360c446de823f0926161c91a85610a36476c2a181b50ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x11442278f58a5d3509c7b3514f8bca17a49724f0f9eba182c78b4e599dba182c7794b0396063dd2724c69d0e5a580c9c64c6f8bce17aca8b4b039e3e182c7aa4a9b8bca179cb5648f39eea3d2c2f78f08916719fc8a7420d841a628c1c4942d0bca179c581934b08c623cc346867f0e321e8c16088b315352b4672c8c6f1a812a6e2f298a491671a3439083a107c24ba2106cb0315a25c3c13b88b3248a628c1c4942d2a8e17942f3934b1536118c21e88f30b5a1e1c2f582490d1a1c8433f871907be0f941d087a31c923c6478b8f131dee3c3c76e805302b603d4c46830b261220341068cdb078a378a406c80d19f108361d783bb1b9e08349564e498e3219fc3d187210d1a0e8472493099b1633941d78d5a9c931c6433f87a31c921c8434683a10bce39a469d83af03c1392638c867f0f461c8434683a1046e392492cccdb1a8e378c18593349c9308dc390868d07424ac41858cab075e3222694c3af1bb92c0ec5187870cfe1c6469493dd16060e4419098a896071c74342868b0bce015c02a805b160612f42a38aa524b22afa694d8a311e61e1c2f385eb04ee092433f92cd2d5634a472485e700ae28a458189dd2a2208dc55f8f191d7a14c47894e49b14617942f4865f11e61a14206867f0e0613dc13b91c90f2534a647986850cfe628c38184f70d1a1c649848391315123cea968e4911e6628c346867f07120f7c1e6942d1a52371416083ab18b554b634288f30d1a179c2f5827704920bb472498a30e4219fc38c838906161e8c1d092b11ca14f762f285e727b9392672488f2a7bb118ca964e49b1461e1c2f385eb04ee0924342868d0bca19fc38c83911c920f7c1f0930905de1e8c9ac80ff08c652b49a54e498bce17ac13b82490d0a1a342f282ed314e0c549ee48f3b1461e1c2f385eb04ee09242f2988307120e44a168e49314e118c9a5989711e662b47a448f38bca33344ed88f31e1162b62f285e708c64d2c37d98ab85a23cc2c54c7a32959625e2f385eb04ee092478f4e498e4217942f38e491c86331c6bb8d29046e3c3c77b83c5041e37149c98c5ab107628c346867f0e320e241ef942d0f460b04c4198971a5239441dc8c5ab12f628c1c4942d07c20e443c385e70bd609dc12485e5312e4d6478f8f0908c608dc9a58ccd13b623cac4bc5e51af6628c346867f07120f7ca168ce505823c241078c2ab10717942f38e551a76620c635529184ee1c742f285e70e324d2c9489896b14f628c1c4942d0f0e1a3439085e50cfe1c649ac83e50f460e8416098a5b11a3c22479cc8913ba083c92f88f3180d628e2f385e50cc609dcc3c8669011e0e4cac286850d1a1c8433f96970e060f7c1d098a1b13e31d459c83b5187d627ec4f8de3077a2e52c4fc3b307622fbac4ec10306a30d440634ea59d4a067c0c68ea298e717942f38c7318c9626e2f285eb31093bf67808e7b09023bf2c46d2b1311a351a958d2b131330ee41d98cf8b12f1a1433f8702b12b4b544d84ecf85a63b72752cecf1d49624e4348418b1231c7438c878c9e233bdc2f78f1098e731cc3168c6ab11f152c2904b19960618b458c4ee59dca3b6ab56d6ad1cbd623672f820f18e934ce2f285e71a65622e1a09496b1131af435b8cd09a6734cc3158d3a880310042f84e218d6e1aec710583b9e123cc41548e8eae1f17942f3808b0112199ab55c5e70bd260ea72ec5e71cb9399e2f285e72e1d397672e86310c56399a72ec5e50bce5aac72e58878dc63cc2c42c26d045131be1078c6eb107083c78456cf8c5a5b3ac40c78d08ca4af2ab4c1212ad161fe38e85e50bce1c64331826b0f1a61f62328666b0f71184280587988c66142c3bcbed17b618b45f158758d061a2437f530f8e8a4c3ac39c0ed02a6067c0ed527ba4f6417c0cd8fa4a4f706440d38f9ca01b118493d40c3a26a451487690c122363f4c8069143093a1b8c15480c2b0e3428c89a85b9228561be851913b0b8244d2c36d0e9217e0aa47e756458cfa5912c35c971076e27f2c34c3b9077a24bac33c979077a2c6ac32c6b10c8e591ac31c5bf0b7a44c2c30c5650f11617e99188c311d5617635187270c5e53bc9934e4f8cbe19840494d538e2e4df2527cd531482168452e8a4f1aa629046338a34949f393c5278a3100ee01f424984cb09fa44dc02d80552beb401c86ac4a1224537463938dd09c9f354c52090d51c9e298286aca312bea015402d8d5314824b8451a90d500aa016c9708a3530b744dc895849b201d57d602a805b1aa629049708a350b92393c53095f52286165c49f55f59aa6290486ac5a90ac228e2727c05500b64b8451a80592e72489ca6381e11472281c20b90d5046e0f744e04d539aa64e0c52e4d5380b6016402a80570a96393c5308d530a921d9c3b081e114aa281c3938a310b22494c6e883c30796293cbaf89c09aa7393c53085ad00f201f42a58a390b021d4c2d28a310b2257d451a84711aa557d6afa91689c9f16b403b805b00aa01f4b9c985b03c2293c7278a350a021344a6c8a390b46105c8904e4f88e2393ac2dc07900fa597c2c094d98eca4df26a9ca4100ee016c02c805500fa28c42c88d53097a131428185c325be22a4a6c81e09aa71ad436787af1aa6293ac16c46929815f4e7e79073032640d2485c74b12150c46362831096831a7492b862b16822442bbec62b03c1) (q (ReplayFast.packedGroup 6 0x24fc4b68019126d154e0a58552aaa3553c4984bada29e3d2a443cc49110e2eb2a96c5e50bd2368e229840c975b3d2c2f285e925ca3d2c5d694ad1e952eb606786850d1654b425e8bad1ea5313670d8c4d0766368a5d6c6850bca19fc2f38baf2aa22eb2a95c6fd261654aa443cf4b110e453c7b0563f82965b4aa1dc53328753dae2f285e71ed54af6221963e9ed71bec95e4887881e312406786850d16131425e88871e96103c2f285e911aa179c5d785e5175a1a1433f8ef31cb218ac5d88e5d0e01221e7a58c49110e1a2c2078685019e131425e8f511ed6142c38e8541036a27ec5d44f6b8bce2ebc2f28bad0d0a19fc2f4840d08be55447b556038bca17a438c840d08ba147aaa8c62b0dfa2ec2443c58f28811f8e27187e3110d551e7ba98871ec154b6342868b0bce54b2459c52b0b6a22caa9dc6850cfe1bf2a96c4bf23b531266248f50a9cf36841da8e16a85b45e446c4f518e3a1c8438c971e9893539c624939f1e9531263458585019e3d2c342868b0bce453c25f91db189250b47ad849b1ea131267a5850b0bce476c38e8541036a27ec8a78c4911651006396869d080131267b08f730b6a3da2459ce0f116631224fdcec313f5312634687210cfe38441da83bd1b3e31241d083e305893b0ea96852b0a5a3b0aa96cf4f0a663b1aa73c0cf1e961c74342868b0bce3bc48a784bf1dd6476c24e8ee72882142c77693590a8214ac2ec8e0ea73f17942f480a381464e7c0644efb80ae048477d54ad8bca17a446a54418d161612a16c49d09423d32a13d441017d4f7638e93d180ae016c2a3533586d226e2958c05527a149667248ac0a38f05ac2308580a2b3046c903510587320da45b64f49871246f272ac0551ca93d0e2f385e930a93bee2f585e900866102770c26705ce45626c2c09901de02fa6bdc097017d339607a81dc99131c8438c8357286108e612a836704712d06316862b160923a6474837096330dd461d4a298b4e2d02116c05500b20bd2106c20d1e8628a411683630bce17ac58c822d078608346c28f750d0a1a342f285e719120bb418a8e670cc5325e1b48ec094533b8411683c30bce17ac514824d1e92325a514c20d045a0f0c38e86850d1a19fc38c82ed19121e2c37f8d7a845b08b477d91050e3a1c64106878b0f1a119451485e50d1a1c8433f85e70f460fc46c5816f238e339433351c78d0a19fc38181092959441677d822d041a1a1434687210cfe1c643d18d8b1af61bfc381987919cb09c4160835518560ee46724efb845a3b865138a29041a1c7439085e50bd61c64770878b0f1a399c13a865f063a0c84049822902d60d54aa78ce49dc31c6433f87a31b16179410687210bd635ec18e831f185608a41dc835519c935ee2f38d810bca35ecb678d889ccf1c742f285e70e3262043c54e5d8bce17ac13382489a5334a47704e55808a17ac2f480a9023a00da6c2c20d0e3a19fc38c8629105a1e2c9ee4c898bce17ac135824885df203c0ed422d85de08b43908ad119124d046a0cd3b1a8e33e41da8b6a9a7734ec1dd83ad1bc534ee5f783af1729322666d8c8907762d4a668d2b11bc64cd46a342ef845a0834390871906aa34ec38c867f05de33446a083b507621e8c63a4d41841a1c84882868d1a8232acb9483a69a831c64390867f268230fc3d1989e99a31c846688b9526822d4a66ac6850d1a5ff2668c2ef18e61c6433f87a317dd31ce1d98b3885df179c38c820d0e420d548d6820906ae4414342868d0cfe17ac2f4956b044231cc1629551074e334417780a1026600da668ccdb19560ed45a94c73aad617942f382f706160c746668cdb19aa334434e988918e534ee2f391ad0d0a1a342f285eb00f601544ee822906160bba694d1c71db931ceb5d968c95a319fca9d422d95a20b2c6398237079e08b2639c5e70bd62c62568cc730bce17ac165824d15a23c7a635c9f100ee57fa116c5e70bca395434687210bd647349c98d3b18d608b477d4c738bce31cc11b867f0e321e8c73483b517c531ce2f385eb05962c661268f1e95a3078411b8caa9537627c59c420d841a3dd4637820d0d0a1a342f2867f0bce2a6c6948b190dfe4f747318d85071208dc50e8ef705822b4258ccd2915360dcc34687210bce0bdc1ef83a1163231cc7318d851bba34ce3ac86c3078a2102639c27318e605c41c987210d1a0f7c1d087190cfe1e8c10686850dfa0c7403a846124ee2c74c4c89b2963309cc6398171041a1a1439085e50cfe179c38c83892e7a4f7437e832108c249dc58c8af09a532a6c6398171041a1a14390867f0e3234cc1398d2907125cf49ee86fd105a0c8423089dd012534a6390868d07be0e8413987190cfe1e8c639817124b20e4c69487190cfe1e8c639820d0d0a1bf4416832100ea11844ee91a09a672a6c38c867f0f46083434286ff27ba509c66a8389285a34a66948d40953739741c48d330bd617941c7822b0e3219fc3d18a9b0d1a1c842f38e6707be0e841d7977d1b9d399e346867f05820ee47334f499e3e62ac7a45427953639b2788c2371e2133462f285e719a233543158ccc98e7083438e87190f1231cca13542d8e424d02639c721041a1a3433f86850dfe0f7c1d0831d0e32494438e87891eea627c6395427a7ba3dd2787cf0f1e99396672c8ee6a7bb39742f285e7160a539c73152e9a5d2) (ReplayFast.packedGroup 6 0x3d44398ec50a5e00242f585e5282e3c0444385ef1eba3b2c7708f1700aa010c050920701c61a343908ed5074e049c0c784b9220a3d1a575c39916d912e613a80430e3a179c2f482e9097257348db816b0a892b9e07a88730bd614bc2f294171e023b2c7708f1700aa010c0509207021a019c40c881f0fe62a24762948f15ce0d9c7a383df1e752a260218aea910f03d42f5852f0bca505c4398f011d963b8478b805500860284903810d00ce221c7a38a891032207c3f98ae71d8a2bae77d91592a863ac41a1812a95cf019c1b4948e951307d4034821305325422443c52f07be21cc07a852f1d963b8478b85eb0bca505c780806700d21c842f387191e760d5419e8d2b2aee206c423837d258e08dc7a382e9190121ce073954d1d4120a625887eb8bce17a4b07476d88c63daa2afc3f30831156e414813c8a5f03cc79840099e9654ac004406d80da516225ec445248d04c63f7881103bd01ce098806d8fde56ca004cf4b0bca17a446a800900e601b47b3825718de3c62036c0730012156c03984bd04ae14bc0048f4b229e221c2af8f170b8201b22afcc6f001101b60368069049e17942f58c6f1d5239f47838a1d04520ce414c95d2897b14bc039806d00d2093c0048f4b229e221c2f285eb2a723adc25e8a1d04520ce414c81a10abe5744745455f801201cc2adc4bd0bca17aca0b8c6f1e1514be03980092a7a12f66378f0680e73d2ca20851700e63acc443955d00122bac6d18f4b229e3d6407a92e916823b5c25e939f1d0d12f603988871e96453caae8eb31eb203d4575803d1ece3d3ca3488132efa3ab2039cf4b229e221c57c8887097a17040048f4b229e4ba45758da302b617942f4852f007a1f3403987ef10c22234206808b1a6e2d042ad95670ed6157ca248e848abf3d340cf948b291a04c400b8ec506721074a498f0e8a5f221c25e8f4b2882453c28b953289cf1f3494a8ea6897b00247a59441229e4ba45758da315ce221c0ad83730a2e322425e8e7f0a22139c757852b1d69139e6d1815b06e639fc93f851109ce067c741852b1d11139e3b591b8897b51047a5914f25d2002457585e90bca145c6448ec1081a022c6d18ae7110e056c1b986850d164e7cad780c9097a0254273803d16821f447698e930fce562a273c15b0bca3abc7518e91093656543f387eb11321f4443985570abe00fc54484e70a5e1db45fc4ec19b46221c0ad8f4b229e34dc758803d0a213ab60cf81e49d4f0634ae04e7f807a00fc01d96cf1ce5368e6378f129a6f3d2c8a796bb1e992d060c58b4099133d2c8a7888715f3038c765954b2a812baea968f4a95cf3d2c2f285e91b46221c0ad8f4b2882453ca9c8ae71d16578c7ae80f525d23d4c029803b25592b9e7a98053110e3d2ca20914f1eba03d4a9c815b25d2145c75b803d15d500267a59441229e4ba444385e50bd23cd477c800915ce3d9c7ae8e8b2a7203d428b8eb7081a00f42298f5300a62bae28887cd1a6e1fbc77d94891db12b9e7a594411df200244438f35229e4ba42f285e90a2e2b9c79e8f3b1cfe3ab42e080f5007a10342298f3700a614443e685310fde3b04a448efb1da12b9e7a59441229e145c5738ef90012221c79a92e915d651047a58517229e221c57c8f591d663a1c07a939f1e1a1f34ab387ef29112be6a208f4b0a2e453c44381d515f21704a998e85273e56bca9795671d962d06088955a95f351047a58517229e221c78680f51d9656bc7424ae78e3a1c643c786850bca19fc2f3803d1d4e3acc644876f0e022b9a575cf4b1df2002438e87190f1e453c34285e50cfe179c0268f1b0ede2bac57c86fd16813c6e74395af1d393c364438f4b0f9a01cc3f7888d2c663acc7439489273e3b5a77cc68d0bca19fc2f385eb049e3c6c131825d04ae3be4786953504513c6e12785e70bd63cfc12a82491e350026bbe888701da3d2ca20914f25d24f04af1851700123adaaf1c8871e96067c28b8eb6a78351044438f4b2782578c0cf85171d59578e7a5914f27825df444380ed00763cd4974952d2bc63cda9e0d77d110e3cd47a59441229e4ba49e097fd0a2e3acabfec88701da00ec7a585e50bd21dbc6d1851724fe014c75753c1aefa221c076803b0e3a1c643c78f351e96453c974819f2a5a4f043b7896b25594f069e08f4eaefb221c7a5914f1ec94f061318887033e03b401d85e50bd6014ca3487cd0fba1fbca4581312c1a003c19c8f05278202fa573caf516822b9ab69c27724895b3e73d953d1cfd5aee2958f5aac0714c42ab515980ae4562ab2c44325593b1e0ad814d1d8d3c4e02980511e253cd60ad81591e793b2e07a95649d4f00f401f8ea689731a1434584b92a6d34de7b38ecb1ea5325e7868c971e6934be5b98019170d31262f38d2f1a6e2d043188d3491670454a524887910e22cc77a4bad84ee4722459cf4b18922eb4a958ea10d0a3d2c38e868b0bca17a420695af08a6150425c8f551ec23da47b98499116552b62f585e9295931267a5952b189154ee25891daa95b015405080370e4206ec0db812698933d2ca568bad189134de2f38d371a5d54ae28585132c053126342867f2a55221e624953b110d32c634a8cb0aa773d2c5d696baa37354ec8dc56bb8bce124c8ed871d0bca17a4a56840d2a765aec81191b8ad773d7424d8f52ad5b2d5400c8b56ad57))) (q (ReplayFast.packedGroup 6 0x1140218049010602142c785910a462b6c3a08c6715de19b455184fd0c62132c88a84871f993ace02380490e823ac635486069d5f4cb47578ea5808a012439e8ea4957b4cb402280490e6e148c2cf8abd1d5f619cc4a4abda65a012402287370a4629f42cf8b1b0d46163c290854b0f262b6cab98abd010201fc0238083010a2c3428184d92dd62a8c2d188fd0d7642ac39688af15e2227ca7296529d5b166c7d94e9d8102011402480850e2e3a72755c54f0e9a1dd2754d2d515c93a962cf85229d471c5c2904e9f8d261a7434b972315c93a763b28e9b8b02148274cc04500921d142914e93808a0124748c7170a453a2e4cc820f13d93a2639a93969d0b037cb1a96629d071d942a24e81942a38bc5104e7f944227f41ba8b109cfb025c07294272e8d39ee10780bd1f4d39d673a899294ff39ec53f85a5150939ee2d385a9155139de57885a9151539d64d885a5133139ce18596d49ce3011402485610a39397634b921c9c5f1cec95a4def850a1accaac4da381fa5d2a69bc0ff1a6d35ae07e8322873b114c1ce4d3788aa12c427e4d2b81fe115425895790869186e1739583294e186c9894d2980760134a934c97a6ca5114abf4c89a3c24f9c1224c8181d657a2624c14d2a412be694e81da8bc71454391452faf622faa26fc7250bc62e246248b9515f22e142978b870e6e2e44238915d0e7a137c5c981e117061d04994925317165d445b648f188e2137c8ae452f8bc62e24297854f11e114be4788741171614bc640873d172514be6248b950ea61d145ab87250a5e2402640caf9170a52c49c6452f911e14bc3ba4af991e2178c5c48c49172a169c36287250e921ebc486873d0f8a2be45c94c498e2e31248d28b3e98932a245c785e317121cdc5c887250d7a1d0439e8b8b17261a743188c490dca13645c14c4991be1f1457cd32917052a2638b92388bc7178c5ca87170b31178e2f188f18e6e2e422f1c74516ae1c943a0873d17162e4c4398b870bc62e3c41285a918ce2e12412c6310d3a1d24412923c8bc707b42f18b8509de608c28685d88bc707b44398b870e822e2c39e8b930d3a1d243a28b57127e1c9438b92051222243c48688bb111e1f141dc938d242e2c942c786ad063a4e941f884f509ee0dcc18c980b0eea1dcc2f191c928a6152c31481e10a3a55bcbe248738ac221c60f688298b361752412c911190a22eca62452f86ea2db205cc025026d018603080b92c623d4205cc52f00c202e44128871008652b2412c0b90a5e0184021800907fe1a1439085e50cfe17ac38c852102de52b4414941706b2553c4129697063e1bf4232989c904b20a42f285e71cce198c6248e9f01d63d7205cc52f00c22094071951f02ce1c842f285eb0e3202e409b8829282e0d52412c52f00c2209405c887187ca20a6aa98e9901d63c92412c06101c6547a05cc0430bd617a495840619d1e018405c80ef01ca3a6438e87210e32107472a971e883b00241ff87190a4102e647880612a223d0c74780e5024e00241ff85e50bce1db405c841d1cba0f9475d8e951dda3bcc76e8e591dce0da42988ee31c5e3b940e2953d1d4a2ef220ec0b91d1e0394093841d1dc20f9474a441d817223c43b680612a223d0c093806700d601a4004882907ca3bb476e8e591dce0fcc298841d2bb621c400a8824905302e409383e51d7502e64788061024e02e438e876d0e321e3ca888f432a1a27ec6b540b99cba34a405c8ecd06ce3c7a05cce5d07c6325a030ce8f01e23d840308e8f01de039407184610a5e05bc5448e9900aa20a405c850110e62b9c041801b289e335407048738e3a21ca573c6850cfe393c37f40b980122a2474780ef01ca3a644148f2307e63afc03584931e5614cc20c958710d6121c05c87ef1e5251642878eaa951314bc0308e8f01ca2a244148ea095130f943b684610e3a1c643c588738a9251c2297c1271de9018674780ef01ca03c409380090bce018429788730b9e3d0c2e48ebb1d2a3b7c7738eef1de21db47708533090e39646f7452f9ec21c742e78e9510521522030c71d0a8a3a3c07780e5024e00241ff87190a5e23c4573806115123aea573c0090bce3bb474e8f270b9a1db477089fb1ec650942438dee80c316b407780e5024e019c035800915ce3a5476f8ee70eda3b841f985311cb2018420e4ae780120ffc38c8a898b9a146a478ce8f10e7039407881271dd621cc74d488780120ffc38c851a90e71a2c3fac1b70b1914be2d68e8f01ca03c4035800907fe1c647a18ec51d363d647ad84b91daa395429044b98a5a22ca093c06b001203b4073852f024e5504738876d1dc23a2c73e88291d060fcc30584b91cea1fd473b811510e61074260951c90e720a474185331d111fd600488291d060fcc72a8e731d1214ccaec88d8897303b4093852f2a821db474580e71ce23b8473e88291d06182c3fa80552ad212e23fac0090bca179c02387f515c112e609380ed0a5e039c7388ee11cfa55043b68e8b10523a0c305868d0e42179c73b83a703c20e6425c47f58bde39ea25cc1c71d01049e29780f500ce00241ff85e50bce17ac38c8043282e21cc7658f0100aa028477092071e2e043444385ef1eba2b9c25c8ed5024e45640e38a891d623d1c3fa8343109a23c49638f3b28d63d9225cc5eb0bca505c78089f11d62557c14c9638824f) (q (ReplayFast.packedGroup 6 0x319c2cd898f0a3a3a4c738854b132610cc90294d11da64dfc4d1473185461cc415489e70e920a8c54289a7133a18c4633859b1592263c738920513252a160218047050a0c2c1618a338d024c024f3c2a30b36011402489e715d21d0429149e793ce3a9458849e78bda0a8c4f392d5135201140108aef2e91279e1518e71156a3a4c29c82a90042020c0428b050cda319c54c843308d2132ca60936f15ed14e653a82a30a7229b4398c7410d43166c33a453985461ca415487490a72152c2b0873111da23eca6a8a7325aa58244c68a790d421e7c1dc858f1d32278a398ca670552454c9028c6714c514e602280490b361472151c53914d62af415182a91412006451693b513c63a9453c87310b2a250a398c69d0e520ee43cf898d12024b54447873114e514e675282a3157a14e4316862913ce28cc54282a9276a286400c81e0950b1d140408045009202149fb8e9a946714e431482a3157a18b44f38a85010201fc02180470092020c0428a331da24b546f7898313ea4fdc497858113d602f42a78fc70bde3eb2768c07f010a39ee28196ea9bdf2af454282a30a720aa43a4862d0c5237bc9fb83b9134537be9d68901111e1ca41dc898522c6264a519c2a3157a14e431880810086011c0418b0913fa4b544d68971072639fc73d49e785462af429c8631150a0aa403f808509f628cc4f38ed51da24b546f74a33957a2a1415487450cea163c76b93ad11f6454c5518a0b276a00645194ed7808a012454f85a7311e3b2a76ac2a90102011c04189e71da226b454f820f09920e4c73f90b29da318c415493ad11f6454c55183b91d69279e4f389fd1d8b2a8c41993ac8a732a141548abd0e920a8c2f68ec5159214e4551898f1d4a2a7c2c88eb725761d1410789e69d8b01fc041808525aa19b42818e8b808601247eb911f090244e229cc081008a01240428ea522de163c29c8e8b0e8a148447885809d173a948b7858f0a722a141518abd0e523a2cc3589ac9d170aa43a493ad1d6e2404286888f29da47b43b98a0f06ea27aa29cc2a3157a0aa43a48a8515923b14745853924353b1615487451d6e288400c93b514b114e67458ec5275a26b473f853913f93b164819751117626149fa89de9d172bf44d189f51ba7083c95d4ac99da63a9476289ac950b0a8c55e872905521d2402280491d4a2b5c542916f0b1e4c9c480888f15921dc42a585210e8a27b4c198a1095930a8c55e8a8512aa02040228043008e012404180850c623b44567858125aa148450889990e8a02f44f68393041e0dd47d34a8580fe021427d8a851daa2b2436b8e8b0c5218c45678a110552006451e92210d02374a745c2a91d4a2b5c508801912aa28f42cb919d276a3a2c95d4ed585521b147528ad70e9218b476991f714225d44c0289549da71ca40228049121e243444787c50ee24e342a5858f0a393b46314862d27ee2b22765d16922e60c42762c911121e22ec4478729008a01249fa87710a961484760c7450e7a27f275fc31507b1391634f86b90c62136472297749bdf37bc5844eb5952a4b544c74abd94ea2f3455e84c9153238be26296ea957b0aa41518bcd1d4a2af496a89a9162229d418a8e2f0b4e2a641d983d914a138be2c8938d120a1f1c8558aef8e8a0ee44fc4abd94ea17b403f80470092020c0428b050cda140c26c926b22710a8e57782a90f2e01fc02180470092021455e8bcd15d229d43a086071d661a4c3588b050a060a8c4d44abd95de0aa403f8043008e01240428abd158629ac71787410c0e3acc56b86750d021ac456785030e4e163c4cc86b923fe0bdcc3684cb245a2a1255ec2a90e922bbc03f8043008e01240428abd1c5e1d043038eb30cea1a4c35885030b1e3ad453c898d14e61c9c9e786b923fe240447d82f7111e454cc3687710b6a5dd275ac7970086011c0248eb51d6e2c24151c6b909b23f3c85f91171ebe1b9423e82a32d313ade3a4804500921c9c9d68901111e3b1275ac9ad134e4eb435c8eaf89b253ba55ecaef010602145368eaf157a19a475a8ea515d93ad61548727275a240447d888f22a647b45518aad2f262a2a757ca6d00fe020c042866d1d6e2b92577c2a9010201fc023804901060214314965314da2b0c5748abd15ca140c26c8a150032290c9da89ef07260dd487c4abd8092011cb298ac315d229b455e97e715d92af69d688fb22a60c541548aa315160aa450a801907b2290a551c5a7062113fe31486310c5a2acc9fb84fe85534cb41548a7c8ceb0114024852285534cb47578b0d01062af404286751c5e19b458a8ec105520ce458a80810106289c1c9837522010aa60418abd010a3abc33a8e2f0cda2a8c9968b1515de1ca458686991d8201fc0218ecb11ea22ec44f98190b422b6c2818def09b23f344d882a90dd92a8e9968abd1da22c5233ad32d1d5e2c3434c8abd162a3b04022804916361c9c75f89ff0e8a3ad455185232f5a4e642cd890313622b6c4bc8879113e136405e86749da31d3c5134ecb93fe1d1402280491d8b623c3b84ec1810201fc02380490106021431486312ca62bc275fd32d1d5e2c3455e8b1516361c9c02380491d6a5eb4480888f1546594c3149833144d2a8e58a8b1b0e4e2c3475a97ad1206227c34c807f01060214577866d0c625b7c5518c6715b63ade28184d922713ad65868b1500fe) (ReplayFast.packedGroup 6 0x1b84040807f010602144668503123219d43a0866d1d16250c41297969287164426c91349233011402492ee919b011402492ef0e6229ac02280490a3a152c01c867514ea1d043a48a6d14ee45bc53148258c624a0a398c6a10e821cdc4128039008a01242cd8c670a3a39c42a5891911f61cc48a988cc9233020c37080850e6e1d0433687450e4a011402180472f5a250c1dd81b1035e2ae44f748258072020403f8083010a246435087250e8a1cdc3a097ad0b1e165c7388c67125e251c4a6895b12d216a4412491991f6454c02280491d5a1a843a0859b18ce1474738854b0e62233655a920515311cc647d91531202223c01c87ab010201fc04180850e925dd4a6a8a3c89ff271c3d88a0e80731cc401c89f70e5e233427f8acf265223ec8a98918930b1d4c55e4919803a24644e844ff8e6200744e884ff1566279c73887410b1e2b949c688fb22a624663d88a1a89ff007439889d1119a1e5c3508c670e822a5457289a308d248144d39783122100e63a286a10e6200e458287270e921d1400e89d10d8e23343d5804700922b3c9948eb711f618a48a996530f5e2a8c57285a509fe2a5201cc7450672007439889d11232233402280430072007c0238049010655cc1228a1b15661ec448987c70d42148c2908acf12c6163c2a585a50b8a42ac0d081a503b2075c1de84d51f0655147c2473194e6261456b873113052b5e4c28a85810201fc041808530d1261654f898507660ef449d4a738086011c46948cd95ae2a1453989e3131a010c02383af119a28b2577c6cb2e052a1656b8aef130b0114021804711a60d4c542898495df2b5c022804714360d4c542c38915092b5e56b8a9f076628b256bc3b913c52b26393872f13f12af62d287ae95733e1c7c14aad808a011c967928a953f0114023874522f92a163a280450086011c542801922fa26244698a4c950b010c0238b0511a626a2523d23d146f20ccbd649e1829207424c9c74526f51eb635c86e68a73011c0248e888553011402392ce854702f47d7401d8f5a0a8c752801c85470a8c39b8049008a55cc1548047142a3a045079653258a18a45048a1b1d3e1ae44c98911113e1a8437284d914210076040801d00920a8c022957302921cdc3d682a900fe00840238083010a14e45769653258a181c3148647161219f434186930d6246ac21b86b9135a278452c83cd05da0bdc54f49e18d72613448883b1113e2a14373453985461cdc3d689e10a7228dc739899c946f0aa4151873700920114ab987ab008e594c30386470d6226343508a371cea266448984d90f8e42aa29cc2a3008e012429c92c50c0e1ac44d349e18f5a2ab4151804907660ee452392c513c12ab63528081003a012415180452ae6052439b87ad0552008402380850d720ee41de83b313c2594c3238629086e2a1454fc6e711ba454c3508a36950b0114021804700920c0418182a705563ea47c88f831f5610fc027963e947b39dc55647ad957a1eb24c7c64b0f111eb63d682a3008a012439b8523131e163c9c68ea51441263e4c78a3d0b1e4e347528ad6947b0124151804525dd263e154804905460114ab98737147a263c48987c7150a3a941518737055201140248523215614842c784c50a9629e48b496eb153d2a16022804924b64e324c7c2a900920a8c0229573147a263c51b4a3d8b4a29fc752916f30222ae24c7c6d705521d541518049008a55cc010808524e222c43d7923d07861b144c78a3d148e5c0c3258315105a10cc38284b100c5291e5268b09276a0ee44fb4a3d854628f432597e694171cb4994498f9d6a60244c48ebf134d1eb63d68abd06e623ec8a982a3055201fc0228049010a55cc39b8a0b146e1d7c3c5864b150a0aa43aa804905460114ab988fb22a61ebc4c786b9148d2af675682a28f5b0a8c39b86a10552282c3aa898f05460124022957311f6454c03f8085146e1eb452386b90f5e2a1673d8a7e948f0aa447d915315662b3c2d29271147b29349da89f7076e258a51bc2a9010201fc0108083010a46ac21b8a37148a29fa51bc2a90eaa1ebc92b8a370d8a2a4251bc2a90eaa49c43d992570786291c14796628f5b282c3d6898e93d7152c3c447ad8092021401082a3008a55cc368970308661d7c2f382a90eaa23ec8a989eb0f5a47dc3d783c70b4a28668af8a3c93d70a8c39b8049008a55cc7528ab907660ee451b939113d51eb6042802100920a8c02295730da25c0c21992df04621d7c2f382a90eaa0a8c39b89050f8e240441f92f1064a0db41e387ad22ba5bac0c284c5215628f2505c2a30e6e01240229573120a1f1c47d91530552283c9028a0b1326286c54286bf14321d7c3258abd1422169471790aa957b1cdc9b84a85a40a282c3a987af0b4a319c50849938c821a84508498f85520a8c39b8049008a55cc48287c711f6454c3d58e73132648144c787930a4614844cc8e750b1e152c71785c293c327bc9da8a428e630eec49045399d522672151c7310546278476087411d4a2bb410787450a7225c405e80810086011c04183931cfe3e9a4f0c73105461d1454283b907662782542c2a30e364d02151c6a10545279e02280490ac214824d1d205121a1f14488889f0d421c9499385972daa0bdc29489628e633a9415489e70e920a8c02280210092021439886d125aa3acc4d6899d0e4e)))) (q (q (ReplayFast.packedGroup 6 0x24c93c82750f15011e00d810b233e49e43c5404582ae14b42ab92b711b1010e00d8057257100e629d8917006610da010c1932afd00761b295608037007403a803900360ed44bc401b803a01d41d9801d010a01d41da892100361d14b9e871f0086011cb6a83df0f76007e33e8689058d0076040801d00ea4e3403f401d8036091c501802114a21d3c00e89bd0072297c04283730106007c122807500fe1cb43a280450092240c48088c5111e59e40f096d70c52623c3bb408580360114023835281030a8c00d407f848e006c3a2801d00fe010c00f80470092020c04089bd1486521c30293990d5209145018a2d13120c8c52682fb010a2944323893b03c202f411b8fb0810b091c00e8081137a012400d8a432732262402394870d52293417d86bd0e8a181431480750e4e0a8c8ff4081803600e400e808100fe0114021801f008e01240418085059a0aa49cc8af12daa091450a835311a60bdc1e28373071259f457296d70d7a166457042a980ea0aa41da8920859b006c00e8049139e4e644bf82a9876601d2151c58f1d31091e54f801a80eb006c54f8ea514b201d40218047057e091c4d6407580360a8c7528049273201d418e8b0885473a9400d89ad153e2964123c3b112e101d6752801d13ae1a4c7528aed0dc2020c04280210cda3a9400e89d70d7a00e458d801b003e020c54f8a59048a288413f83c52dae20bc57e40218552006e0108731003a1d8c03a82470546006c4e14247808e012430296730c05006e03a801f01060074398876324e6091c166801a80eb1cc43b1927300ea007c0248083010a199c33585392cf619f4b4e42cda2220b6486f42a38e621d8c9398825004229c43158a6c8037007400d807f059a03841518045008e3fbc1a18fd88ec70f5c3984021859a008403a8a9500fe021427e873101064e0454887630f722a64335862f1d151ee603a8731270214e400f80490eba5a7433e87b88a73011c0248083010a14e4358866b0c051d8e1668021152201d454a807f010a13f40418667151618ac7454021803a01d43b189d1099601fc04282cd09fa1cc40109381086a210486a91369083007400d807f059a038480347638ec6209603a8ea516120a8c1dd89628ec701fc0428075059a13f4398801b003a038402384cb0ec63bfc7818fed104a0f5c85b48258d320b5416b85292ec623723b1c045206a0d0c151473180723a9458d82a3077625e2350c72f2f590b3601c8675059a297c7528b1b075e0a8a166c03900ea19d45868ea516361a5c151872f003a276c35e86a1059a2b6c53e932909b2584a350c039003a276c17b82fb2daa26c2166c03900ea19d4586801d13b61af4151808100fe020c0428ead162a0b3419182892ab2289c3588f2d15e119d636c91548b331d6442042a3854600e42cc89fe854701d44fb801d136a00e44ff801f010602143b1875d048e27d44fc866b2622277a03ac039054601d4b2f89fe80eb3a9403a867d0086011c46980390cea2c6c4d694dd25b119d601c8aad07722624a6e89b08547010c02388d30546260c7528a8513f90a8e33a82a31d3a48e2151c2a30d4119d6021804711a600e433a42a38086011c469803905462a2433ac9b11d4a00e41dc8b1a85471c5c01c923913fd083e10782a289ff08dc8f74039a70600e223ed0b1055a3eea166c045008e42c41a19028807300e402280470cea00e44fe847d008a011c81084ff08fa0b3401c8047067e1cc41ef8a21079642e227fc4ff08fa011c85844ff807213fc5848693059911f601c84ff16120b3423e869385ee0bec3494607832641aa23ec6070072011402392d1007213fc584860708fa26b429c8aed0d2a011402488cd11ba1eb42f7834320611a4eb6a89ac88fb181c01c84ff16120b343638797003a01fc021804901060a6413d869b041e0c8c57690e51f763cbc39a869311be29e423e91568c0f00e40218b110c0e3eecb6a82ad1359181e01c84ff16120b343038aed104a26da303c07f09fe0074041832300722c24166804700921ac49cc86070c0627f439286292cda2882349c04700925c8c30286932d21233601c82cd30262882412c3cb14411cc60228047216a0d0c81644ffa9ee00e4022804709fe27f433ac74506a645f4510838914b2006458844ff807213fc19c986a89ff00e4a7b8043008e234c4d642cd803a00e475289d680730074166803911f6454c4e187b1141100e616686750b1e00e434b86b92f5a4e3439784ff1222227c00e80470092270c53689e32ca64e64314976d131913fe0248045059a00e433a858f2f5a1c9c53a9573119a190453342cd8e6200e4370807f0086011c02480850a06209426c84ff217e3f3c1668903275a4ca45058ac915d20ab49cc89a8859b01fc042873100721b842818043104a136427f8fcf0092445c23e8047217e3d7c35c89190d2e1e5c00e889f114e1b9437486290bde594c57489cf059a1f4a27fc82500721ae448c8641003a0114024957309fd246626c8697003a011c0248911121a227c3e286e50dd2282c31482f72ca65b544e782fb1339209633a858f0e62011402488252f2e55cc4aa88cd121a1f141dd938d13da2b0c1de9399133123363988aa90ea600744e58039247a47e453f83c914312096398801d139619d42c780390e4e5eb447d91530f62284233ac7310072) (q (ReplayFast.packedGroup 6 0x31825fed41d0ed64cb45fe938118ba08dc62f86630c5e5dec86f88c5274e09348e288f5040660cc1518c14961711d45854d3d888a34f2773c7230a360ffc00445278e9a47cc44793ef0c1a149c3b84ee583423e92771c33502fa0e8a361c6c32e6917ce3948867111e17cc3b9820906e60a8a770cbd117d213645d34ed986ea1d3c3ba4ed7a432091276ad0a907a13b4e2ce873e9da3023c9ce483d8d32136441e4a37946e1902765d81f0a3d3b062b28561179905e604c819902f13afe1538ebe901b20341e383cb18f13afe074825905aa0c148d796649d6f0444c454eb585460cbc1224eb3821e558a756c1052d7d3aa60a884432c05078e1b281e3253a2932753c5a71d9532c635d84d119613a9634086872b26572274fc11502f53a762f287350e45156e35896468023094ca3c87e701a2003c008855a953f2a7cb6e4e9b86ca050a74cc1150a5a04fa749c0e52dee27fa745c4712c623f02744c3c928113a061f4826d054539fe3af86470e6a1e2a73dc4550962586a73bc75f0ca2408a73ac42f123139ce35f98529ce30574abd4e4fae021f92717c2652df537be355870281b313cc06c4dc7828645e4add4da3ab26031a6c2c73d0a41348e23185029963170cb9286e4992707ac0f3809299031024099803698fb0d9c51e4bf7807601045fb4c498e6e15d45fcc75d0f192c0632a851895f70e2c8e44af58c5629d2579c10509f92b7e7c98fd10a623f2a563c45b09f911ce39b857508e64642547c03b008211a434c84cb091929d64759209240929be34c84cb296528ce0818322942f0c9c93049ed85ee47fa4d0c3cb14e9257e1e78abc917b07b48c8487b8f0e0fc23d0c9a115f622f4563859d10f62bd451987a090f721ec580895f15e61ae43a489a115f622f4563859d00824d6c56f89ed1962152c26285d092bf268457d88bd2c122b1a45ec95f117a164c53748bd94de21ec58089a115f622f457a8a1722922a3a50bc03b0082132455191e7091522f643d8b0113422bec45e891129f62bcc5fc8a8f0b4e489450b4bf99342452457d48bd93422bec01d804110f2122c26c88bc90f721ec9c78af490f7268457d887b23462b7a43dc9a115f621ec45ed4f715e51cce39994be90f7268457d943f158e00ec020892b117a219c43d88e10a122a3c8b7858f14de2fde26c848a93e71ac414496c9044a5af24d0c9a114de00fc0208bf903c20a244af83bb0b2e27cc724832d15be48ac358935293432fdc4d04bf9876a257a5fbc3bd12bd2b9e19f94968037006c5734b1b8036403258ac01b25212c4600d8e4e961b006cb904b0b80365c72583c01b160d2c2600d970c95fb006c8cc45ff803617fa383c01b0e0d2bde00d978895e3006ca114aed80362c2a574c01b2e4d2b9600d97a083d3006c0f44ae18036464a56dc01b2d152b5e00d973e959f006cb1d4ac980365ba2561c01b2d652af600d92109573006c9094ab580364aaa559c01b250d2ab600d96169553006cb0f4a9f803649e254cc01b233d2a5600d925e94a7006c5294a9180362fda545c01b28650c4e00d83129513006c9374a85803649da53fc01b242929f600d91be94f3006c8db4037803600da049c01b012529de00d86ad17ed29d611b8a6294e70aac1538f7894e330bc62783b5165129b664983cb0792355a535d81b0011299e34e8729271a5d4490e4a63a3de4824acb4a5f84964e9c135879094b315ac2e84a51803611849324a4d829e04f2525c49d0b62138c8b095ba94870c74bde4045889a011230dcee10c3528f608a8c48945b014c95e4a278f2a59ba510c6952dbd286e35696e0931302bc4c445998996166250cc04d190118863438620942b1c9c6e349db8e52276a095c14b025525fe088897e8abf10fc2af4a11865a0a8a01cc4570071283e1738da294131d749114a0387aa498a4ffc0e52e8d27f63a2939a86b71d141ad43578e8a0d5a2fcc7450bf127e618e968293ef1d1463e49f5850a5aa24f7c7952e1127b639494d293cf1a0469149e38e522fe24efc7492cfd276e3a4968093af1a64b7649d18036119413a9292939f563c2dc96f68257043c09549cb856e58e24e3c14b021e14cc4a39530808b16d402249c3877a0ee45b549bd8ec24fe24dad84f264d26c600d972924a926b63b397049357159441249a98e4e269e2cb93269347056c0ac8774933b14c4804499980b6015cb15498da09a126c828498980360a4cb0c498383ea325a4bfc1952ac50d663a2835892f3056c0c885bd03b9239e93488e6916b193c45a4971855606646c24969814257224b1c01b2341256e00d8a4a92ab063c0ef44e78076139a4a6cfbf1fae1dbc7e849478fd221bc0698013083110161f9843f0809250e01d80e50f8524ee0a885af0a21248607680f51f9d24663b092c0919b0cb4a7f48c38116022433548418e9a1aec20b862f105f183446184a288e74834b8c851e8863006c36e87670862189c665824308e6051c2a448258e6e147a3dcc0ed1d4d1d8e2d4979e8e631a543a6854f13551a4e35d889f1106132c9ba459988d21aec2514539aa92050a1aac3551ca2164c5f743558b22165c5e842cd8ec21cdcc3042a986164f9c17591df2c590a8e3a28354848f03fca2f40858342558a041c74506620d6a040c151027d01fe26c84cb1b4101d635982bf058a07f411540498036) (ReplayFast.packedGroup 6 0x5e64314877503c20d949d7936e852316948d28b9481b73f0451b40af865a02ec5b684cf17221d3c1f38b8f065e4c945ca829117261c9c57e80bb065a133c5c8829117261c9c1f38b8f0d2e29249928b950d722db449f83c3065e0cc438f81ed165e02bc0f0862f2f322ab447089010dca5eb4262858f0ba502be36b936f1586036c05781ce965f0f0c17b8ee103c22cbc9b74ee1af322384b634b2f83da2b0c214983f028a0c4a148ca49065a02ec2678b91052216845c44291865a02ec1f38b8f264a2e5435c893f065e0cc4390871f12f65dd448887cb110618c43178b8b03c21abc36b936f08622b0c2078b8501b60a44ac980b109a202cc23384a294930cb405d9325172a133c5c883e7171e24fc1978629149211945978b8912f61f2cbba4b2f8ada0c4cb344aad8a962db43a7893f0e4e1dc447787c52f5a163c56d4a49865a02ec1f38b8f099e2e449928b950d722db43a783c3065e1c6c5248b930d2e1c9c5568afd971225ec7e08a4692f74c945ca893f0b4e25ea556c62903da59c2524c93f0e862b94331497b970a20ce57e915c8f97244444f8779a9762e0a267c32d01760e2449f83c30e3e1c6c3c593c508ca0fa497e831287cf0cb405d8b6d127e0f0c38f871b1f1a2e541e58b3f062a0f9c5c883890f1630d41f743e781760cb4390832f16da1c7c1e18f8d172a56145c983cb167e5f045c483e7170e1c9c49f833115722b6c2c18afd0b1e59dc5c28b25154620cc9e743e79f821c9c2a785a50eaa24e449e93790b8a170c26280f52dd62e1455184cf121e60ac9d9437991c2215a05dc71f01760f0c3de40bb955a0f1c1e28b5312fa0f0c05d837916720aa40db8ab886f32ab41e383b304534e0c5f740bb955a0f1c1e28b53078602ec9e58b3881770cb47a58aad078e2cbc5f6874f078a2d4c7a887990e421c7c14c827d0d4e0ecc5f795851dc20f9cb5c837901760d2485f82ad1f9d02eeac2829916a625f4197822901750de68a484f881771a9c14c897712f62d4c05d877906f108a6187843d062604d41a991a304510de63e590871fce3e841bb837914911f2ec158ffd1f7a27fc15692a12166203c1a6987320551de617b8be9141e037c5db86bb0a5211a446e87cb1e720d8c78a40bb853202ec7de8fa106c6039c7da8a0f1ef50f9eac28be917da0f0c4be87210e3e1c6c1f3946506e60d2c1a483871f8e3f64470888f0ee61de4394854b17b6148435791f52d3e102492286d701aa2aa27ecd58517d22f4442b9149176d3f360a481c89f8f18a43189712965f0f0c55683c7078a2d4c196873307122cbc1f34f51955a0f1c1e28b53078607b42d0832d0e421c7c59783e70692627c59c82a91da756bc15f4b2f86162a6a556cb2f16f62ab45bf8b8107922cf41e183b32d4e2c8a73ac3b316452cbe5568b7f17020f2459e832d1da62dd45978b7d0e4e1d2473a85911e9539d651b8a471ea22dca597cb7516fe1a5c35c83c9167a24dc1e1832f0e3e1c6c1c48b6f0b2213645978b731ea22ae45708afd16e224642b28e7508d2103c3c78b790c521d444174ed3926e391619783310b362b6a556caad1da62dd2556cb812b0a2dec3998b7d07922cf45568b731c8a3d4649b832f0b4e2dc457e8ab89c8b2e045b791a31c8a2dda556c9370a9e1694320979f12262ddc3e3935b0b1e3d442e18b71098a2ab49164dd58e3e37527e0c59117053ecec2180369f6324fc1d989749f5b0d2c8dd4faba14606c47d24c5d98ba2a8a2ffc7350bfd3ea620b88eb07ea12a27d3c5d50ba23e460b6810912b53e1e9df87b09f0b158c2904b1b80aa2c6a7c1c0e5138d3de654582050e453dae22d947e9167113445940af815202bc1784f678bf65874ac84f658ca2024a7b1c10508b613ea7aec15b253d1f8643087e09eb7043ca8e4f53a8a609ac75a4f51afd245cc5514f27811a5eaa5f9c6dd1e4d267e4cf8bf29e9b080c1244f4b96de2e9c1e38b829e8f0f145c04f3f811e04dc7654f3d8b3e45fc340858a9e7717048394c4b89b2312a5f9cbf3187d05ce0f381729e6f03f40494f35a11243ec2e090f89e5b17ec9194f2b81f603f41f74f2980b209ac0494f2781be4d12792c89f10791ed670e87b49e4709f4bdb44f1838a06dc1f644eb89e213ac0494f1baae60e7448c4f17a90a44da789c4d909922ec2787c1991fa93c365e58b9b09962eaa785c3cb167d312e2658c4a9e0f0eac1d88b6b1e070f1c5aa45ef855a17bc4494f01901a337277fc08b01220c8a77dcae10b193be63b0976e9de701fc9ff8dbe80ff01fc6c884d11b193bc683590730dc641ea777c1b50b193bae06f80629aef401c4ff8fce991f16e42db9130845b1a0c33e822c97e72fd41e58c1c933f267c5f94c6598ca37146bb83c5198d31966328c9f0796353a632c3c9078e323a631c75506d931862e493f298bf42542f7908a8613098c0a780e9088a0c22615c7611a992fce61583c5180d267e1e483c717e5224e4cf889298bb244c3e39188984b061453f4bfd89b250424cfcbfd18ca267c61280190e66318261ac1e703d62c4260ac47508ee00da597c6b90b4a19044888913113e1f1c37485c705ee4baa54ac32f0451267e63183b5165d224e61a899f12bd07be0f881ef11262c442be85cf0e0d224e0f881ef152a2c4427a94e08e1b4d5c317870d11252ff66128bfd271e))) (q (ReplayFast.packedGroup 6 0x422481f83672101409e371911684030804122501fa42e43c2767d0af204e0cf480f4e959d9e3a52911c14d02b2411a90cd059208a1b8c8295217a192182c8734fe58dc64442006cfe50019004687490d721f2414c80380e9029e004290ac36906ce43ca909d04920860d8c823521187120a8a904c2a3026d4176851818f20ed3e6e7cd905c8093040c024520784de4db28facfbb1fae1b8c7e751e780fa01e42c05145a28a40a28efc58102e20fba8ecced10b014756939934707dd451681c86e3206944d689a90ed0dc645128dfd82f21e146e62308502a36f492c0bd51b581fa01228d7ce7f235946ae84e9035031641ca8d0d1a121092d065a090288ca7194c04951a1a052062c835519fa36a42128bcc14f22f13e6e0c781a91f350d668d68f4d06b13e660c5819f1f312a5654a83568f77541c77187ba952b2a541a951999616162a8c9cfb1124946265548356a2fb339c26c8ceca15f0d0c19f90aea2f30d9c00850d582e20e4a3dac7b525a511be2378432a0130eb41dd8d589bcb1b84804877921aa37928b9c0912901458e35894f8a2c309d479b4f9b834a3e6a82ecfa3033241728accb5f179e0ebc5c4515597d62e441d78b66a037099c7a64e138cfe1a341634df985660aec3484de59bca384c6f284cb1bf13e2e1eb81cc9f031a049d541b18cfa5d620d7cf8b035e3e040d8901a9f1706940d081a91f1506be0d781ab1f45400e3709002a29f1b847868f1309a22e5a801d5292005446e22b84389f43064c7d0511582ca3b2c2c05105ab62074286ac6950e52535ca6a4617ad42185c10187229c431ae471050b78e82525215ecd7509a2359215ac2bd056942ce63883af18751de63bc8bcca1570ff401b42cfab961d04115429f853e0b3c73e50959f6a394e8ea94889b7b0594ad843478d2e1a6c1a34c4b9b7a5b0c7294b4182a62d0260fcc4b183d422e3708cff09a2609a003c487000d10de25d8457086d421e137839294d71c645354f7f81360bba237c5e925b9028607c80a11efd10de36c84bf097611bc21b508381ea113c956507d808203d483e4fe581e63f927fed2730db64d12006c00d1fc93f0607a80e71ff9004e0a6975b03b5003607b8fc0800f003400380410fa21f74243959f00264d72003c7dd000d41f622392aca0a311fc6fc4c5f98be41f27cac05904ce024a78bd5bb28523e52532c4d909a22992647cc8f1e2d212e131884aa09b03c407a8fa4a0131b848048e3f179940ae04b958e9fef03d47fb4f3780aa3cda7f3c059012511062209139088a448a220c44f088244b27bdc26d04e60d4a7bbcf7b1fce03c40758f769fcf3e840728fe69ef703b407a80e71ef5403602a80f901253fde07390069fcb420c7f28ff69c7f18bc71f50098ef218c46f2407382a601ca376c9d9144a57ec58e46eb88ca1602337c6ed0cde1baa7f7c5bf21d13fb622f83f9073a191c21a4ac3865e0cc45548ac307f93f661b3957a9f8f1b5cb824fc181d23f9a229c05b08a6024a7dec02b02913ed60a981da9ea301647a84f8d8bda0e727c1d4272b75148e9b485229eff4694070416382c656c27a8caa9006e07ec1ad42ef81a64a8417744bd80a612f2425c451109508e600a82389e971ac479cc73522f53c56416831500c53b8646c8e81a81a5162722c4570a7605942c04de78a622ac26eac3851d01126e24d9595293e157a597c0f10f861f4495087dd2b7613240604afd8e8a0d3439147a18c161e8256dc2b72a112ab6865825321c129260fd91d881a3076c95180d08a5f14bc5c949c784c65c5a4bdcb0708ca4dba484c267048922c60a58365003a1f2eaa4837c8f774eec01b47b5834a3dfa3bccb0509b213446f346078ece151a008c2d30021133e25089c688fb110424c89c687ef12847c143e787ce0fdc7e9847f1f910fde240848322350f9e88b8fcf090e44d21e0d85b093a1264802437184b6097c858436da63611f217cc6071f750b6e00c8be885230ffc245409d865a02745c981f98b3e1cfa04ec32d013a0a4208bc3891b61027619683e7172a2db4057832f0e3e1c6c2678911121a227c3e2809d171e2e0c9d68591297613645c8862907121e3c2a585650f6a16945c3409d813a0cb419780af16da0f9c5ca84cf121a1f1408b87bb1715045e354882d0caa2e449d68b82813b0cb419780af16da0f9c5ca84cf1222227c59f87cb17160f045c7809d0c5219147c381e0813b0cb43e58b8b0e360cbc1f38b95015e2db42678911113e2cfc1e08b8f0d523b5c363890f107e231441887550f2a24e449e871f064a242428c95f103c22c9410485df046e42a430886a504f607e48ad837106da0b6c16f844507ee4cdc0a782f9013a50843e187c10e4e045a1e0c6c70d2e1de4314851917060f0459247cb865a0cbc0578b6d07ce2e54267890d0f8a1eee7e0938c899f1d54b9988b1167e16944bd8b8687cf0f5c6ea8b3f065a2db4057832f07ce1b4c0f0824d27610f9e38f87ba81771c9c2a788fc815f0cbc198832d078602ec49f8b6d07ce2e3c0578b3f07962e542678b9315b64f4c939858f1722078411b8a14899f1c7c38d936b0f7502be19680bb099e2e4405787270e522e4c3a18b8a815f02ec19680af05232e2449f8e44815f02ec19680af170e2db42678b910e9e0f9c5c7871f0a9e0a448d28b950c82243c3e58891111e) (q (ReplayFast.packedGroup 6 0x59741da8d55194a0f2c6ee546589da13cc8e4545f879247aaa27cb9316d20eac59b5445971e2f9ca1fc3b316653c4e8a78f129f573eac0d281a91fa5305e60b8c39076e33caa19cd2f178150b61d98b2aa6132fbc4e18b38a01311c427c4c77a6124024a1383c918ed33e669d8cf9076a351aa13d00919b950965058ba0a6d74ea45b28be7075e2e3a6f5cdeb26d518863af862085df039c177484b82ba212a93ac28f079a49d2a11ca9b199a4f0404e5421b0720a5c10282a2a8234f1438f9176a81334ec5b553ff88b611541fe53fb89e613b49fd421984320a8a8ccc9c523314fee4b1879127eb1bec1f853ef84d208029e7c3bd18154f061d9926aa77f0ecc1dc8b56a777366c968d7e51c1533365c992d117d5332639393fa992333346488ca1003233229d9cddf19ae57ec6c353b18e521dca9d5cb512fae32a29d2c88f1db2362a9cbcdeb1c994e469cb986ea1474e44851438d8e6e146a1c5c38d07154e7e588878895f72bec9a1539d811e543a89dc287006d428e851913b0b6e450a9cbd863213e16ec84e5391a7224e5a7bfc0e71efd4e6e0828da2a72f42942de913ea72316bc2d9909ea5bb4b746e14ac38e8a2b0a9bfc6810d0e1c0a94bccdb252e378a16dc2db16094dee81b8fd5033e429216dcb8f05b62dea9bad0791faa064c81b4e4386ba5ee48d64d719c8636ec00c8d70a5a35ec45f75269863a0f4c96883d324d14b7696e8e509e273c4c5d04d739c9a36fc00c8d72a6e32f449b6cb7500322e229b5ce09099238929aecfdb05a640929a9c6cb266d4d1e6ba8e471f0e33129a2c3cf03994cde97497068c17413c82c860b20854cc6368978ca4d30a14bf586d124d14c4623284610e014bee7ef82d320854bbe36784c2a5d311942308704a5bb00646ba52d98d16294c2c652d580aa016c25d52d387fe4b12968c6d101ae4f9a95ccdc3198a57ec6ba438b8716024a8dacddb078e360a571cb0315c5386602a91b49bd74ae470c84d11bd54b3e1b2902ca58361c4960909d0b6644da960c5b10b7e429295ec6810b194ae626c8e18a56f4bec16882d51fe935de81a8d77285a414a458d0e1208a40a445890e2a56b40bc7e2819320e10be617c902895872b0c9ed52b1976e2ecc5c2801916e14aae0e5929f8b1a457423b80e0a45748ac814529d8b720772943d449250d4a4e891912d0dc6439a948c1931de14a2ea0595ff03a54a1e06480a7814e1632941c14d03b549ee08a951ca3ff039c0ee4e918e4e47fa4e7c0f5139d0cce9d38e9082fb05f419940d98d9e0362745ce8b22b93a660ad8e989d37053474d52798d2e215a4a1c04d12853d9e0a5949a961b09c47b3465da9b22c322adc65d0ab502de34c80b6a4ef1a64a59493b809e24ea023c461008d207601f881c905f1b0441744e781da139a938c6b730b92ba63b38ae895af1d1456b4ac98e8a2b22572c74515c9386670c84cb1bfd49be0f0862b1b993f967f29108a4d72cd45928019164549a679482eca4cb438c822836521c149863458685097d47a629e81d0a3b3000ca8e51d791b21fe44078fb4a04f447c81390e49d3f026c74f4ce58b7e33928ead0a5034e3f528e9c1b72419362689b946f21dd331e62d82fb198d25de4bb8933003224e266cca6d19b237841e28d8899b329b466c5135ad5625f285bd1f923f61eb27cdc67d0d060bb2111c223216d3caea8a81ca9d23514c126832f054532ee136822e982b30542c5455b8446156a579ccbb0dd11ef677193bd026d08be54a822e8b1300b40644441a30a4e241d243f7a4f63e6a006c00d0a1e0f5c6f240a188c21102039c38907e100369c086e11e56003403991d72b4a071c1fb407380e63cac8ec80a0886f5ac43df40a187ae4cac6de9752801b01cc006810323aa3caa006cf2b00e61b84006846115e6474caf08558801b1624795816500e64e0437091d90bae520c2c09135228a467c22e81a31d221ef48e980a10386003421b51d99e5601cc08091d582ca547c0a445899e564f4c99881c30b114456088903c87830f04afa985aa12b603c6e1505b81d603dc7fd4011a4c20042795c0732b5e3cac1eb81d09f4351240e54f2b80e63cac99681bf2b4a54da795c10107ae51240e94ecb8b36175a6f2d7670f7d10de84a8ef0881b03bc07890e880e719d403943f7886e11842e491d880e74cb49c786e107ae1ef438b83f723aa10347d08de51b7a5cac0e894b90112038c1798f2b228a47a48cf85ad21aa0ce40394de5a65a4e3c0e681cf02ca0524015810d01c2038c17980fd0b5a45148f49571233d10367658de51b7a5cac20681d09bcb07340e7905b22290fde1eb87bf0d0e1a2433e87bd0e8e1c7c9c0911b265a4e3c2a5816f2b4607b42c086eb22e6479c22e92f32666092c777858d15c206dc10382091bca0fda8f4d1e9233d416e2eb844181fe13f2206c0ff0bae0bca019c03308190fde22090531f9e40d4891913707ee401a80cc25b04aa42b280ac1a503423e3a7d0c5c909f13e660a9815920593e267c490151f32416a7c4cfa11f3206347c44fa19f4240622c4c6870b11498e13990d4a4c3414c86b836721f1497e554835aa3d347d40cf9144a3ab49cc23291e923a9496e7d290a309064272925c0e701da3df291cc2e3205148ce6148c05046e31a2915c19f1f750cce0c08333006d485e8a78f60a15f) (ReplayFast.packedGroup 6 0x6024bd28da115ea36ea310c3b503c2353c6328333193e5a1c7c396d9150d090606f915d148a5bac0bf8ed108aa58944f040d7a20a188436b875f1f8e02aca4f909506160a149f38745262a0bb406b878f03ce09047b24acf885a2b2e570915c8c434414632875f01560d44a4f90950e8a1e3c7a99687150e47840ba8620950f0ed46df8dc51482353c6dd872d233e5e123c1c78f0c431d7c2f3915d0b1a4bc4343862122a24d821a8c75f0e6a530a055c35123ce1e0c5678acb0f0600345e594f715961e0c1a880ab07ae00345e58a87238d2b2e56594370f052b2e3c1835123ce2b3c3c1800d283a2b2a3c1cc4329ee1e0a621cc4306a2477c5e6937b26e1477e1a88bcd188606149b84c4398861e0c1a882f323ce02ac8ef831d1e7a03343da850f14fe527a8efc3510156310c3c182f322ba4fcc8ef87b50f060d4417992b90199477e287937f0b15310e3c194f7030a310a8e3d2e923bd450e9a9870298870d44179934d2bfe450c05581af238e144c1f38d911bfa0ecc621534d8f060d4495cc0ab2571450ea4f83510f060bcc8a18bcca5730c74974934d07e1450e2c794492cc24b746af8727076a371464f89b51a9d1e0e9c18783136306149bd47838f060d44a494783a2860d448f380ab179a0bcc0c2915d30f626c42c7850f2356343c9cb87270f061d24bd4879f11f6454c95c91f6936326c4a77552187a65d72a77d4ef07ed450e1a882f301564a1c8a1835105e64a1c0558e2b22de143c772d7dd03563b92a8fc75b06561c52a88ce512a1f0ed46e2550d8da20c34b4a54fda5f24212a2ac71f294550162cb8d90a6f70f3c8cd93bd18254c568ea9094a2d73a248b5945ea3ab0e241f74351a71e0d428a1d37b23aa143c8a152b987862af244dc20d1136294a90cc66128a9385627d937e8c4b2c24103c5850d1e081a1a8c6251c2a0f7c1e78733015615ec2bc873724324ae498a83511e563cdc70c826d13890d463da8f7b06a6040c15b8350a62b2564544948ea57339348ac87b52523040c94352198af215ec3128e15079e0f4c3998175049a4784a5383b514822a228f0d2b91ca1467e2c78b089c2b18941e78e150e6644161c490949de33bc48cf818d23e9393628785869c575344afc83b51c1d385605583f09c1f36bc90c8dc4839f44140e7462581565a9455e857b0c4a02acb5287331c29189605583ec849b2f445a38b752bf62e22055c16f01560934ad186eb07c20f943828625001a2f2c9dc93a31597392c4e6c3b51b7d1d8e9de83928c4b05bc12686eb01560bccad183e50e0a0f848f3854b157a4e0c943862522ba161c3b1850f29a24a44715462582de1bacad1870505e6479c8b981b7036a2bdc707424d82de07ac055838f160e0f941f087870efe15e453e89630c4a015456582eb203e4adc4e640ab81560f3c05583e3037e0934a38917323ce0bccad1845715ee3932126c733015607ac0dc858d0d1653947c094a6815705bc05595a3021211848f0824d030a14d45428b1130ea501498a424d8156568c8f08733150e05bc05581092b4611848f0950d036a06dc9e996312b3a543c632847125de016c58893150ebe566401a824d1f8a438c07794fcaa1f3c547949736aa1b478405595a308c204240b78535150a2c44a73d7d90b194786a8680aaa2f303a48bc50c785aa0b648634f438d0a3d0c26140d5a3c2035296ac6810d0e1bf2543c31d294d02ae05592d5157a02ac96a81eb150e45cc57b81b722b92a1e39980ab25aa07ac1f48a87036e2bdc18b94a6950f4574055c0ab030a02ac0db8a8728e2115c726d3830782539c5d54a87815606dc0b78e4d00b60f0454354ed8e8a0d5c949c71f0f1548662d48da0815705bc1f492191dc60e940a480ab03a5486629a8f3d0b0e1634287847708ea462484a4763979a41e48879095294e0e6428c8daf1b8a36fc6d087631b75393639983e91c2b15e4a764e0fa8e2115c1e08e0f1c2a48646c48533252538ae7268e2b0b523852a86c4612c4953f68719049200243cc8bc90d0a477018c91d54efa9ca162aa76ca89294d3f967f290e2a523451494891f49bf7165c6fd54e58d021a1cb5f425f84aa097c86447df8fbe43e22fcd24b01ca3fa20fec1fd0bf1538618e97b2a98b1164abe8f28991f0e74111845292e3323c4b84f3b9e76417a3efcfcf21d240d43ef9072991f323ca624971991e427a32bc6590cae024a3efc97f0fbe25c2380c6810d0e1c02a6bc6cf2b6e4b929eac45f1e511e0e34b93d48efb1e0c3be8722a98b42942da909c8fdb04443f696f495b72b6c15b802d2cb14e6e379939aa91b3a7ca7e94289f070d945264d27812e3e0a612d24d184a5312609cd2718265232a6ac9a11c8d5346a688bd0a98b53142c354d395720d5aa68cbb90b522eaaa62d0a3294e060c5848287298a086c2c2868125c553168519094a983043ca5254bf921e223c48888bb212152cebd487aea95b4a8ca144c139a4e0eec1de8c12a94f523ca4fd49f077a0ed4619549f98b20ec46e15095a2b242548ac83b5077633b2a4dd2dd1bff165c6afcd911bfe00646af5493a6e22f32a47cbcf2c0a2cb2a46cb5f07722cb2693cc59179e0edc693548b9c96391c9a3862b1c81522615b8cbaa90f098ca345485815e0d5aa41c0e7067e4d8aa40cb3f16a651e600c8b3ca7371be418e939aa8df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4471c47158e2a36cc6b4801906a22c1238ac351076a367c6da87271a9a28e42cd930116121a3c3438d8f0b2e269c4da9785120632741e1889f0f051b9e6f980191ab90c9e19380d68c4b5fbc71343dd8dae090c31343518ebe0f741a84601844a61921eed3010d0e5c1458543518aea1cdc906859b260205fc41286e723760d42193c3270c02378c1ee8b1d0b364c045848681076260c463a43dd83da0f72300c327076a37746ad875b1b5a07b445e8d0f1bc10f76906859b0baa175ca719631035d0c9e61183d307860f7431287151bb60c9c6d585e70afe565c487888f122222ec3a98600864f33dc1938dab2b2e243c447883f1222220c2d48753117a377c39583751db20dbc29885991b351c5638a80190afe225c9d94715912e57ec9d5462587a607b41da97d50c4a0ed438a83d3194a15fc5828d970e4e165c4da47158ea60f0c1e983b52faa47dc48687c50e8a07b42bf8cc50e4e5e144d3858f077a52fc9069689146230b46c9821d15c118963a983c323ee24343e28625077633ca312c9f9241a166c98087250e4e05fcb4486e7198a3cfc21993728aff1d7c08b43dd87ba18946c18d591aca5f24acb890f111e2444512875303da0ec4614857f13ce361a312c3dd0ea607b41da8a071aaa47e448687c5077a307438a857f8e8a4f349a480730afe2a2230bc90d0f8a1e021eec3dd1ab20eb467146019bbe376c52e8745241a166c98081832d122c2434090911552373410f86010c2e1892687c7270d761a5c2cd8d9d0b2e269c481890110f2227c44789d72402549451083ff187e18a40bb8dce99db18a40bb4ce9921a1f144d38d96998b2c146d485a9240a244443c86970b364c042338d990b2e132cc1490a0984707b4050c59b241a175c2ea8dbd014207424fcc3bb2f5a165c67349e7944a227c43c88bb0e8a4c042cd868108ce1a3c58490911ac235e426585290762087c93b82f7241630a24d4c3ad1a851e0e121925d0a511c566ab89a91a911b9e23a859b1e7e5d248b294e30a3517861dd83b519d10f761da942681af035c33a80d7283a035c1eb943701560f745dc80d717962f245d5938f179e1a5c35d8bcd0e4e5fdc31791f3118a238447a86e71a4a5bc2282c8b92d8d02ae055943701ad0f769c080d68157035ca0e80aa86c31d04bab40ab81ae53c40554333ade20d8429342418bc2141438a40aba12a035c05587831c5a392c6fe8699278e2f349c08e470d6e18bc19983dd0482385c68797f70c4322e437243339c8e18bc6e18d75065633141e28237295e0ccc1eb86208f07035c84a878301560ed46d78dbf1b22353c2cb875b278e2f349c08727264e078448086b70c5e2854447852706c21dca3c1c7950f32370a126d27103c1035e9c180d6847f1b54b5b40d781ae61144fc40d781ae523c06b89f9015608fc4ac831d29260e243c1423f81ae09345c48bd117721d4c6118b4730125344a598911047e0e6c4f34c2381ae2f445dc8753079209fcb99891122ba279e5d58bd117961ae45e78b9b1e1a13e47af89ee849b035c4fc895902ea05fc5298c230d5a0c749c389e72cee0932611c0d702ea2ee4611823f979e2f2c5e8823f121a1f145c48753173633b4c04916f168e163c8b5870f264d33b65cd8bcb17a208fc48888830d722eac7868469094e033c1268c5b87a60aa2611c0d702ea5344c04824c93f3308c9bd89f898b31c7c3c64c23830a27e606b915893634e0c4d841ff879e4e2c4fc831d27260fb41f4871f03ce0c640ff9307072529be1e783a30e3649423f1c0eb0fc5035e9c180d694c70f0ca6540d781ae6114609919d01ad1a4e34c86928d5f105c41741fd8d9e4944ab594e1301a07f490f40d78d5e371406b873d015645242cf851b1c1e0ffc6d0859f0e7a1cccba09181179a36fc61997750d36244443c8d9100fe11a405e848c8d5f1abca7b80d68d5f035c8c086af0762316a357c0d723021cf4055859f0a360ffc8a48a63179a0064bd48bcd0e7a35cc6b38d631846481448888bb10f2227c4958d710d5e357c05e846914dd2b663178a7494c71ccc06b49e181be3bac998489b862a47bc47582310c523e6c41640d79136035cbc0949e9137226c64f8dc31482371406b80ab1a9e27845e687271bfe26d46af49e1a93e42541c4831d0f071e0c039489b876a2b647288e2d01ae02ac96e8d75179a0f1c676909513c2391c90d8911110623141d88c59050a298c8ae889b243d298e1868e510d7e1b4471695f91c2e3ea453180cf04625f6a676cd7525ba2f3472891e1198a05d48ae90951c2e4f34a6a4c438da20c54adc49e18e6e4b7c577864b0ebe090c3c7875f0bce1d1497889e106964da42904acf8bce3bac14689e1959e29123c1cc350f21035ea8880d707861e0c6df8daf1482370c35c86970ea647dc488890d113e1f141dd8ced280a4e34a4f8dbb11424e64112828705161024640925e8f07035c05583b5293e42541e9874525ba27848f08bcd02ea1d7c1c4878295eb35cc5e640d7aa22035c5e68d7301ae2f3457a8dc30e4e310cbba890d0f8a37fcbd64c439a9e370c715824122de3194bda4af581ae2f341da92dc950f18a47c34621a19e14b486640d781ae4254a88949f0c4238b47258dc31aea391cc268911118a2784c0497a51c2e56fc72049e1a9165b649a34621876a36fc6d781e10c42) (ReplayFast.packedGroup 6 0x11be1e9889a8753083c67c43478e6e1d7c5778e7708dd083e03a849f041e467436b428985125d848c29771186d0cd626496da83ff0f3c1449761063a07fc61b83e903ce4ba41c784b2841f083c1dd8ce9079e467419a8347233a33a42d28753079e12a41d49323110221fc8f9887723de226c927923289531b1470286651afe21d48a9887d0f6e18f497f83cb019e49d466743478d8a1694902891110f2220c462889f0bfe13441a386e905ee199420b932323de12a46b08231046e033c1758cb48ccb31a49278e04866b0eec8ce8c22841f083c362919d077633a42d283cf240a244448988791106227c3e3833515de103c31e83a9876e311a19ac18507521d7c2f38ce90b5a1cdc97884f9010e0cd42ff848b0b1e164c53d8c148bff31b49278e0689171b1426883472fd21b942e3854b0c5207543c793431f11083e1dd919d189e2a843af83cf09161b2c96f950b0bfe37a4043820f1c35122e8ce8c4f19d20f3c2d68e2309f237a404384d90915127e24f8e3d233a0ef462a449f893e01d467483bb1cd238a48ce8c750cca383224fc3bb163a1d7c1e78075233a31d424f86cb25be17fca8580871c1a083c72f449fa33a31d47148ce9079e16b473684d109f2021c706848b817a3f3a03ac67500e911b62a78dd087eb1e5c363827b119d07f63a48727148d06ce3d28c3080eb452403a848a81a7136405e91312caa3f4203ac46d0d5a1b3c069956b063a49446f7873b29c26034756827100e9034e0fe846d01a66024674915f22ba52c40d9817522be602418e86cf0ea6169424f8c1114ae0ed4643916b1d121c3c1fa4a578b4a1d4c67b8c790e4e1b1c1fa87ae893f16943a9915f30120c74367849f0e560eec1fa87af0d8e279e4f38ca887eb153c4878913111e1f1c8f683f50b85127e1dd89a883fb11b40fe8d8a88db45248af849f01a6602452b81b3a96211b452d81b31bea0ebc6c741b3875a1cac0d98db694b736d41d78e3894af33a42d6915d02fe05d42d2916f0b1e296c608854f227e0bcc9438a56982333d41da8d4294b716943a983bb1b861904487888f1352153c3958ed91b2a35824d4c9a91bbd127e8a48d8a81a733a46d7849f01a5021eb4d940f010d127e3998a5b093e1b5e60886d6893f11c46b480d90d9e1ab4b4b94e1093e30d44b193f494b7169423880d922ba05fca248a579faa06940d590a52a0a40da45ad0dd21fe403c8bc905681a7034c399848ba2ba061411fc23f091630641d88cf689170ed49e7423f877622d41db8c3c81a71ccc6d78ce922ba0614c0480d3047e11b66908291876a33aa11fd15d030a05d43a985a5047e321c67b92a722d508fe2d285ad0b2a4ea41da8641146e339c8be891112261cb443c889f0f8e33bca5d85c70d6218a40d282911e71034e6d7915d030a60240ba80d3077636dc66095fb1ad906ce64e89b51a99034ec048ce922ba06140ba84930ea616941dd8dc30d721904488891310f220c444f87c729620eb49d58d9b14ae296c26c8699297606cc2e385c30c52098417f81d7034a15343e8848f09161f9c33c846d07fe509c0698f4b07960b7c9378231047d370e6ed8cd3065245aa662c54b0f1d270e66289c30776306a6d7cdaf0e6636fe6688dbb879e532a6d7c7331b17467467c4d6980aa016c9774d67a8fe25c26b1c1bb097d357635d862f29d13496128927e9a1f1c9cbd64c1187760ef46084cf3879e466c9c983ed07d606047d6831b01923b92674c0d7241e0282662cd47076e31d264acd1718470edc627408781960334a05802b010e3f3236bcd21076e314a178c6d705e130860d794e307ed028606b85a101411e9600c8c208e270f24488890d10f21e94428848f0e2606648f54ad98976116496a4a3187a6073a4fcd28f252d22d61d683b118311e0ea8a85208c1b1c9c3b840a181ae319c0504351871239fa193c74b0d6e18bc307860d0462103c74240a18142507405080d72f8222d40f6832719b6378c58e92971b160cac906859b260205d42eb85d50d0247ac27b84f50aee214c5428351118a5f649eb8e68864f22d4193878293cf325400c8cd6864f0c9c0f6920d0b364c042eb868f2c620ec461b97af18e122d61da8783a602166c0f685d50bae293c2b98577150a2ad4bec827727e91ce65528a0d00322a721a8c093150a22d2193c59b0aea1744b448825071a11cc39c92e48143035c19381ed07ae0282193c3510f060d4406b83271b6e22f44f3432786a20c9c06b88bd076a36cc6cf81e11b6a388434b87270c5e27e44d38d8e93f323ec8a992571206227c46287510c1a12642694351864e0d445188e691c5239b436089f91cde18bcbfb91f311c239b49f58e0c9463035c19383511462389473184170b364c048a58e090b2e44a2518c3b51b5a078445e8de10e4e5fdc46087c5134e3672503c58f0ba90d461938a071462035c71183511cc128c6503832701ae22f45188dab03c22b646ef4a3181ae0c9c50388bd0c4a28c420b85a9240a29d4488862f110616647054a31afe63992503c9f9064e035c1da8a071b4e2c14902872719d1281e0f08a0714ea18bc0f68cc4940f28d42f0876916164c021a8c5a9082e07b41a8912a93f322f406b4351a23610ec8a5843927fe1762193c0d7064e0d424f3d8151c710d461a887839c7a1c561da8db886a31c546db8d6d0032)) (q (ReplayFast.packedGroup 6 0x79c03a86730616303402d8d5326fa150c8b8871f2726293c1da86ec83270d7c53d83e30a6a2af40c98a7b06be233c60781bb07c614d40f3888100ea19cc30992b5047e0edc39e917f06263e147b597d32c8a127a309d29106bd064e1af8a7b07c6233c03a92f70ce60c2c8cd9291256a064c8c08612981f0f8c29a81eb03ce01d40e98c0d28164ad455e895f80ea079c0f58c0d0ce608fc1db873d234649341898f850a16257a606c3171512158c2ad854308a61482467c35f14f60f8c0f581e700ea017cb8c85350f7a074c4679383047d2ff67e7819920e52fde887910d0b6a4422467c05f0616233c5444a7b87d60f3c53d938306be08fc18d92911dc929ee1af83d3079e01d4440805f14f6538c8de855b011e3c9c8b88d67212929ee02f83d3039603f402f92aa94b7063c80b495f8a860e746c2435f86be0fa23efc5b50dc645021afc3f1079e06e44af81eb03da22048ae928709f20d7c3ef495f87e2257cb8c8f3c8937126c874495f87e2079c09b802512be08fc52d83f12e323e042c64a5b87e2079c09b802b2b91295e74a8ede834740a484281a321d927a60e585612482150c2ec87671a55279eb1892c093cb60843da49c380b607ac0f38a79192611543824881a9ee220418e8dbb047d26a681781ab1f89220644083e891874adc87190c905b23fea440d4f7079e220418e823e910322040dc83f09103220418a8321253e230a467c1370ac600ac2a1842701c1230ea7b8881063a230c1f194cb047d230e440831d2d72226e3da805f039522061f881ed03d6203224dd0e71ff6439424d906a90d31a0c964480d8b1a45743d2d37f2f0e5f623c7cecf11611dde25094288e771dbc5e647139dce146cbff85428dbf09a464446d793ce336a338c05f1df119961b2876f2b79194e96c828d106519463a58d808c2733643098c768c33163496c94e48c270dd440640a7814e50d22ffd2bb1ae1178602d83f915c115c634594e48adf109c2a1455b8e2e1512075c0eb093a50a229bc04f101e204c3fc91d90fa114a607f8528818f00b406343ada98a1864461435f875a0d7a24fc49f06bd0ede1db899e8a5312c41bc43b787620edc78040c587f20e74a9f855b043a114c06280368a2315c42b7809289b7194432944d5983e309a1d6c3ad1de512a603d80790725127e1d683b71866305c2688c2e8917184c36f446f9bd64e5a236d7fb2df1106e02f850f0a890ea6226851086bf0d7c67f437988aa14021afc5ad21164f8a0c9d02d20da064c7df434788aa589215ec2bd1b050a260b08148841f47cc3388378823316945fe86408177168c2689806810f046453a4075a70601d46748087041e02ec6868d210b2a0a22194c62f2f5a47f493c4289a702346c1eb941d27a6347468f84d124e233f205dc20f010e01d467480bb2702345c69c84170b460f5ca0e93d31a7e350c006854f0c5e4494a3b913c8177083c0438ce905124e3c05d85a3283a2c14393854f263a341205dc5a30b2a02eca7883b519e90a2603a8ce90b2a083c04393811a220f5ca0e93d31a2611b468a420f810e083c67483bb271e0f5ca0e92731c6a38cc71c862f1ada60cc47a8f251be9083e0438075041e0eec14442918e9a23ac9aa877685134e3ca789381051233a42d185ad283a398458284170a9e13e470384c930ae446c8904289801a1b8467482890e56153c9ab98571c090a261d68dde841f021c03a83bb19d20f5ca78941d24e64f4c6d58e231c3e389c3cc83290d6e18bc395852711c220f46f44087810e083c69086d7233a0a42043c075041e021c68b8d4719d20a2467b8d171a1211a42648593240a60b44898d390f8e45a42a78d43068e34fc34c871309510a266848d47240a244443c919d249e3062043c07519d21654107808706be0ea49028911122621e43e3848b1a0e1c9c51b83bd076a3414606828919cd0ea62d18d0b1a8a1c9cb88435f8b2a1e5468c89e513d233ec68a87530b4a1a8c9d687270a9e332448088fb26f2170c2e28891111e454c26d84d503ae47b43ba925704c655ec3e1835f06ca21a4120841b0a6d021e6748595075211bc9028911121a244c43c87c50f8e4e342458d01010e1aa4962865526d2337c4168aef18f62684681408799d20ea42379205122221e448687c512261f1c245889f0b4616b427c8087076a339a245c5950d4650ba043c595079e46740c28087188a1e7c39293a119663b8c38f848a88df362c4e143a9877a17848ce8c0e841f01d410783a9077633a47088e3d1c722a8c48888791bea164c62e924f03aa314c6799816875301d467483a90776083c23786251352153c24f93ba88df01d467483a90776083c2379205121e223c48888790a52382c8ce924f18e114a6395854f1db2358424fc5931d4d0a261e7828888df467464a43a9841e0eec03a8ce9075239bc7148ce91c1a168c2a7872b0992170c9d288ac8753164c706420f841e0ea41dd83ad1b6d0ea610783a90776127c03a83ad08dd12a632089130f8e244444f888310f21b142d2859317ee52ec4eb859925fe14a48b4924f0896014c13080e90aa220aa237cce90952376c1a381e11b3616949918881110647cc488846f2fea39ca254cce90c82134448889130f8e12a40f0982d1b3512a639b8ce91b361d7c44f859329764ff48b4449f80ea083c1dd83ad1b55) (q (ReplayFast.packedGroup 6 0xffc2f285e711e62b8a024c2c300861e1c21a80491dea1a1433f86fd1eea3d847b685bf1589012602181710e3a1c640308787024e15e4a9e8049041510d6021850f024d082e70985ee824f01842f585e72a2e09cc021878702e2205c38e8719024e042c0238b070af9049e02187870bce17aca8b806102e21c7438c8127041638642f49261086a205c342867f0dfa179c581921717b915f62f38b0312c1082e2bc8042824f010c03085e50bd61c84093835b282e1c640b8871d0afa082a093ca6b00c209cc021878702e20dcc17b881700120ffc38e868d0e4219fc2f387190f2615e470c81270216011c20e83df105a0e845278937125234cc4b045ef801217947ba8e8f0bde3c22093c0612862010c3c3867f0d0a1a3437e926118de0f7c17a8126883b11842e4947e824f3dd47b082c52116049a162ceb906863c22093c00907fe17942f38d2d1a6a33847888c8281df1c7434285e50cfe179c38c870319661e2a030c06101de1c7438c841d0f1654f433f868d0582049c635925481df29ac030c41d00861c7438c878b01de118433f86850dfe1a342e48ec9058a018409340ef808615942f385e9008633c420e871d0e3203bc3c5441d90f6010a183c00d1741082e70c820a858715d4021420b80123bd47b08f731d423a3c22384812c6d049e346867f058600241ff85e5183d03be02187870d0a19fc37e88170bce551c5ee8c6f1605010ec48841d02d23d2420e816900862b4c6378f1f00a254f438e87190f121db47988c55102e049c2f285e726961b84077867f0f46384c3468721074e002402091930712006c9fd805f01fe1fac63c86ed2492295c1834127a86a00ac1c49342808710740938e550bce17aca8b8e97023a54f40218817105e3ddc9ac8e1300120ffc02188170bca17ac2f48b9b178e25645968efd006e082c15680951cf23a1c0ad8c76905f27c49ac8958824f010c09393590d1a1c841d3867f0e321e8c20e953d1c26529a093c41d00864d6492a871d0e321e2462786292a7a05a440b868d0e4217942f3858f15a22f3c5e3895917921cb49cf8bcb0d6e0e9c4f6868d0cfe0b04a5340ef824e3b7c0778e7880c300241ff867f0bd609bc9ec4043b12201841c884c5102e1c742f2867f0bce1c643c48ad30c521db413b934b259a13dc55a87eb008625849ee8951129225143ab8ec3082e11a441746ed8dda0022030c7190e3a01843c64c77992a205c3b5800900821f3493f92951eb2570c743406198f632542d683892a7a1dac00480410bce17ac02f806118f2545c63b8cb51dda3b6c6928edc996b205c3b5800900820794956881311324abc78282511e31313e342867f0206313a63ccec718f13256004844708923d6240bcc9500ea1c848bb868b196910163e68817080932d62878584996709c4c3e4cad84e20a8a4fcd28d13f24aa264ac71d278a01d2644c5a50b4e2a02443c5750b36221a643ca851ccd31ee00483ff0f2531e677681511d7531de028804f1d79315612c82531ded313e381970e986301f403b8502984f0c74b5c4c23a5d21602610c4512c9529ce539899e983f23ccc1d8892983301f403d9850982f092c12280312be530460319330981f50347b343298e4e0ca24f4d21306ca27a2606c14f02b240fa5fdc74528a92ab619086890d062a1432b86fd08b65d5a12fc25f15592bd616990ca95db041c1914abd83620afc7c091c10455296e79d907493cb00b4011802b05162bb244dd0d1242a41221dbc3b714b640723ddc08f01220e4a376c43f08923d3a328c471273915269dd8e0c83271c0c38286cb0cd105f6044808d2a25029e2c48c8880eb01d40be8193014e07ac1c784a99df20b3448c845900850fde97489c30a8505f63288193014e05b41c9826f04d209dc1fb95e5012212a48d183e507c207b403a85250e7a45fc92886831f3658943768ee323060e949a1871f02fa06d4278836d0a9210ac1fc8893237e4adc5fd8c01195a35da376c0a703da064c0b683930122589413483e107ca3e6c137827707ee579403a867306da267c7f28c168ca336ec32841818f76060401b46518326029c0b6839307ee579411f43f7814e040494342478e9252f43ba4147ab5e3e82053c075014e15940c980a724c6091c02f8abd028e07043da4147957a226c0a38247814e091c1fb8c20848f091c053850f09e227921fbd5af048f064cbe881cb23764a1c1af414783860fb2062d5731fda2462053c193018a46ec053835e818b01d405380c50f6a017cbf086ec818b029c03a80c50ec20fda062c0a70f6a029c44d80750ce6064c02f934302d207342a1934500560e4c1ef83d304ee091c778870512e22bd2053c0c5014e1762062d5af1a6219440c98075157a36ec0a396310189051e55e873312e24252062c3910396051cab980c512312af60c997d1250d029eb1880a68ca3064c02f91bb2686072c01280f90c31106e3a7865087ef01d41fb841b0f6929ee01e8041206127a61b490ca92bf257cbe5905e92bf063c0d28f9c919f42240d490fc910342240d0902c8ddb017c4f44613ac620d7a24fd61114f21e421dbc1a1032a417a1afd0151f4a06ac80e422da49617e47d24193832601d444084aa83270d7c53d83e3119e064c0da849f2c7226a40c283e300ea19cc11f895f076e08b48bf449f836a05d41af83e303d6) (ReplayFast.packedGroup 6 0x29642ea8ab3257d2d2e5bf8bef17862ed44d08be096931e441f285da968f170407a844d168b546c2ab447380d60772026c097009a03b401d847325592cfe7fa83671fbd2cf611b90dc8f271584414423f847e1e4a59dc5770ae62a1258fc50f2581281e2b5800c93ef099c65a491b981e23623d4c3eb07e20f0c96d473580ae4c0a1a4ce9d0e6a181448d970b0692481a3a1c67301ad1cf63b087228dcf2c2c2c645d38b36174a34dcb990d3637d403a9845076a363a34dc69b2302310234dc7a91be21ccc6f9873d1bee1a6c50387431bda1b9c31887492efe0cb41e189f70fa5281e03a8b988f5331545cc473d973248fc6c7873d22e20ec462046e79b1e1b9c3998df5076a2e623cec76113e90f465a18b53167e0f4458f83b316890f4659f83d116760ebc8c08b5087a30f445a68b4316a62cfc3ce87a9140e2d3c3998b512f5a23ec8a98c4e940f2d0ca4047a9940e2d1c3a2858f0f5252dc5a843d196862d4c1e88b3f0f3a24b4a7b8b5107660ebc58f8b3b063a1ab49c38b3d18de00645a78b0125862d245a5869d233e4872627d84d16792d165a8873319a92d0e9c78b4f283a19cca1b9381140e2d1c5a2854f169a1e745a58c4f26ae163c8b78b42999f166c98c4a07940e333c5a24cd5a8f22d3a503c5250b4207b466a8b5307ae4f4ca0e9273169e2d34627800d140d33560f68b3f167a00648c88b4e999f2cfc3398b5303da2cf400c8b4f0fd715ac414423986ca053c96382d9108a1fe43eb823914991c863f58720935f0ed41d889ae996b514c75a4cb38712307a64ad2b721c517be2f78bc50e9a2fb2643c28b22751e4e3c9944e99070544087945698f715a42b68a8498f31c9c9a744bf8d9e12fa63bc7270c524d3a638cc6f16a63d1c5ca4c6f90962db41e48b3c98d71e6c11f879298b354541ab48d18ce61764996867511a20f5c0e780a92c523ef47c54887910e2e0a62ad58500e9184e30983b6815302a4b144c4f96a22d345a28b4b06662cf23abd73111b91abe3ab86ae983f0c741f84c1988d221e49a844a9859a4bdc13b84a893cb177c13f8d7c801300244f246ef80121bba5fdc0091d592e6e0048bfa965f002499f4afd80122bf2146c00905192c56004939a960700246fc4ae380125afa569c00929450ad600482b495a300247bc4ac580123a92557c0091b452aae00497cc953f0024ba145e38012178a4dec009137929ae0048dd8816300240584a5780124c5a529c0092ced292e0049312943b0024a8144ad801212b250bc0092b352856004945a869300241a4478580121e12366c0090d991576004855c93f700249fc49f580124bc24f8c009239d1a4600486908e47002439149ed8d2e134a0b9c145026a0e1c0b9497b870a0e1c55a44eb870a0e1c27549458e96357249dc375142d24a607b96b491e71d1410f8eb091131a5c3518ba0910f2dbc00c8ba290f713740f0484b878e3c2a417c7490eaa2df2416c7092f591a0e34186890df9205e3968dca8fd70ed41de8c3a8f7b11d42c64793a77e2c941d78b208efb2e1c3b6c3af16b90606a8381808e43377c1d88c708e0700646cb467f8cfe1f4a26ec7272f5a24044478903113e1a5c6e88a1524e25b1cb78805104a61374381471da76a3b52282c74b0c5e1414bf143338e4e5eb4480888f0f2a1adc317833314291c663a586848e0705741d446ed801205a49af877c8d1b16b4674468b97220f1c5be46858d6e5dda33fd84d2f32078206ac0cd2d72022406a45f988e25c522f7c7492f350356ad780cb019a0bac01680d48bd71c6c62c4047888e011a254c4a925ed17a62d2931e8bcf535c38245e583164d8a0f1c14d03c50b0e04882c281e3120c07845bf831a510a2bec0b50bf113a60728d26824f023c093441b8e92106a05bc2cb016d11ce0268b2e886b14b449d42c5879e1ef2068c0e701a10b0e03d8a9e81e303c4525420d887a100a0f4c1ed03d1082e7cd89f4824f02444bd40ef8b3611ca05cc25b1d6d01869b68bcc808f120407895c3111213a2004c0092881010e19c884a8013002438e92d900fa010c02385cb26fa51c2021d2d90b36010a023d2d927ba002460c805b00b2015c2f38f691d9a2c0c6f38f548087002460c805b00b2015c38e85e50bce4df48f389fb156e2aac5578ab10c5a3dbc72c401b83c22cc41d98be08013510402180090a1e205c39085e5003645dc976955080871c6438e878d0037002403c8025102e0e2450e8931026e0b12004c009008602e42e7816f00c2042438e868b0e32011c1f4801b037e61ec97b8f4281736244030c04300120424030846112c50186021816d001204244ad930a8013510403080430e3a1c6400480b913a21e2a05cc0610012205c38e86850e4219fc2f387190f1603bc38183e90c520a8cc3f850f19aa553c1eb8b5516c62cec7c3820c8013010c1f287870d0a19fc37e881700120ffc2f2954717aa0e2450e88f280c31c6438e878d00860f94443871d0e321e240218b150cbe19fc3d188170d1a1c841f0838907422874160944514a6457490b404980f202e2021c0610bca17ac024872100860a8ca0b868d1cce30dcc4d4043808601e4012813700c250c40248043102e5542021c0430af6018438e871900921e2c0218465190d012603080430e3a1c640b8878704e6049ca9e8049021631bc0238b070012)))) (q (q (ReplayFast.packedGroup 6 0x93c09e8801109a0cf41be406782c20a241a590e9021206d40de81bb1ff643bc814906b022204bc0ab809b21c61214404880b0fe21fa4096806702aa56340c890e082af005c00482f8825f40a421e846108b6115487590e521ce055c1f984a10a56106443587ef025a04bc243c33900e912160bd906a869706f41449029036a41ac0ca811121c60e640dd8ffb20b643bc04d849d1c9e50a2144c1bd07d2046c0de90e306e606d4835816100ae06ec7fd90ef051253d402f8745069626f4a7f834f277a157439190e70ab20e6425090eb03c207ac1c2848505d6018c99882a917e608c43d1969f189a36b4b968da8890b005c1258c65203e16d44ad90e88513046c14441298242421200bc59b002e421444b812888f7039ca5691fe802f166c00b9045036a161a21ac4631e51081e2418206835b03b40738fbb28163fea0cbcb0721cd058e28b90e4829757ac4ff95bb012e11ec24291b3017d04ae23e8130802f005c2cd8162802f16b400b90e9029641ac08a812b0b9643bc875852d089a5292095d0ed029641ac08a801721d216b4877812b1f7606b40cb85252b5e41ac7fd905b19d252320d6d0e9093a04c20cbc1150b56228c45287fd0fd204fc03394290261052e00b90e9036e3fec21a90ed032e40a40a5810f035a081a0cbc435032e439400b85130ba110d60cb90e5002e43a42d685cb0a2e43bc87590290a5a1134a604197836e005c8748435032e111c2d68ffb20b6569a21ac1b71ff60b0e24e90ee835b06b4a2595ee832f120410340178b5a173c2e690ef21d643b40a8852d032e439422484b920d6529400b8865090e081ebb88fba832f43bc2e790eb0a5a173487682072052065c83597711f7606b4641420785860fe409c82072a76577c3b39240840f43bc2e790eb0a5a05442e690ed1ff6081c835819d0ced081e161810902ce114c12783f900b6173487685cf21d643bc08e97192ee23eec01d80e5086a114487885f72b564f54b1180b1006e2aa410342c3a1de173c875852d02a216b4873844323a63feca5285570942005cc498894832329f48644163a10a04842c3406b80d643c2098d5af1ff504ae206819b0132120ca1c80c0825341ac090d0ed1566084c13584bd09ce16f40ea90ef0bae048481494e30ac215d409481c51ff60f5c1e7913509d64ac4b4484a12b6a439a094c1d507d904860ea821304d612f427385bd0bae43bc094812b208a04840e181630382513487194f516aa25e4be88b6b0586212a095c4bd042604c4095412982a604a4273826b097a084c87687450c9e058c8228553025614cc3f790e7102206447fd84b10a45193e3a285250c9d16f65af80d70e8a14942de90290c9f154c82281c30a7a438c05787228b7b05c408e88bf1f5a57cc289946b2ca646fc5e344e7897a09ac10990ed03aa43ac2de84e7208a43bc2ea852d16be035c641874520523eb48b7871289cf43b487585bd097a084c0ea81c30c9e438c29284e70e8a02bc2ae90e7088643b487585bd042607047fd80e71eb9139e2ea8b5e897b09ac10990ed03aa0ce48dd902902a612f487585bd03be204c44c864f0a4a147428f87410aae110c1ce90e6897b12f40738ffb038a07042739044897b2084292826b067246ec8148153007a084c0ed880f102a1fe446c90450a76439c2b28979049e09dc25e90f092f34354135482184d605c419c91bb2052054c1098163208a0d0c858826f0682207e07a80e721d22c6c7fd44e784d605c419c91bb2052438c273956106d2432440f80e301ea29f423090e8903f40a40a982130683076c1a088108c9f175406b44e7a052084c74043418fde5162135c1d507e108569358b38842706a487641a7820a29aa0d1caaf0d52596a004d4352caa3b2458b86ad001106462d991fe80d709d403590e5090e084a035c275034e01ac0c88513034643aa0d3c1a7042756bc7dd41a38b7a09d413b90e102b209c4858803f04d64324028824f2b5e3eec0d380ed2aca084c7c690e6832309d413b90e102b209c4858826b219207d40ea858f034640a4035960d26ca1fbc14c881128163eec0768ab303c901ae13582752192014413b90e104e242c4127808d011201ec2c7881f10421fcc03586570322144cb069028832309d413b90e102b209c4858803f04d64324028824f0112075487585d51a4643a422680f50f9d01ae40f87f3104622340ac803f073a439cb0690290a260644875806b0b7a155c29590ee842709d413b90e102b209c4858826b219207d4028824f011a0224109821505320ce41a0940b20523eec8de84e720d5064628990eb0b7a55920bec19102ea09d413b90e102b209c4858803f04d64324028824f0112033c073897902fa0334327417d832209d413b90e102b209c4858826b219207d414c8ad9049e548c0ee8fbb102205f440d833904212b6613a8ab38b6643ba4bccffb20d6026c81483410fd9193e7dd848721ca144c87585bd12f2559440790e725420fe41ce8f170926511a273c0ed049e02d401d851321d616f4ab290e70c9e61b4226848309cd193e258953b0c9e2b1a52cc4ed15b126364c68fdc84af095412b91008c433f547d285b71fa115ae35e862f0c425dea139c56b0ec229649e8879104e61c1427a84f712c509ce2b58a590f2209cc3b093d10722166c55a8b4894b3166c2b5865f0cc2) (q (ReplayFast.packedGroup 6 0x2c5c2578a6a827b00e40d380e5016a00ec01c8067208a053c12780cd0f864a841618f16819b111c22690e5027a43aa037c175000e00e412780172b5e39ec7dd90e900761034037908500ce06fc82290e3009e053c08a8f830ff61ffc40395e9248e0334872844d21da142c875406f800e005c73d90e90072093c046808900f601bc04cc5b921dd01bead7817525f2056400b8e7b1f76103401d90e90fb607744ab848110264ab44e390e509ae43c41ce86571795008681481110de9001e04890e700de41ac01090850072019c822811502521ffc3f480071f76005c4b480091ff6565487440078072439c010908500de41ac0339045029e43bc04c800721d9026604c819b2875001e037906b007600e48738021210a019c822811502521ffc0a7817d000e10320bec053049e08ec923412980ce41140a7813f00d714cc8774021849e00e4873806f20d604a47dd92f900d603b401d805321de05f48788271216208ec076803b02b24ab492385b70fe643ac010815682fb00e40ac8053049e1114924406b82523eec076803b00de00e40ac906b21ce093c0448091002e43b40358ffb032243a427d84930b7e50a43f3946902fa43c2035c1291f7603b401d806f25f200e40ac906b21ce014c12790ef0b6649243ed844500d506460fa92a32b2904a6037808900f61862037d0e700720dcc0d69045029e01bc09490452ee206dc0dc8fbb1ff6499487784a10a66371a037c1ad21ce0224a248fbb03224214037823b888610fc875850b21c906467dd90ef01da00ec8228039049e14cc11d81c51ff61284add87e70ffa28b47ad8190847700e4822814f06e6093c87192651d36004c400807504732134aee41ad80ce00e41b981c325d642120d3c00721d10336835819b01321212021c0430b5501be01c8067208a053c1b9824f036e06e47fd926521de03944a184a128f9010e873849921dd00e68708043210a00e40d380cd21ce43a407a827700de09bc858803f011202440468a7d219201441278017035a43b41098fef255a056c0a990eb2052144c28a90e5237e181482841ad849e0224a24906b035a056c0a98190835b03d401f80510f864a84aca8130819b43840219085034e43a407a8277007201bc13790b1007e0224048808d14fa4324028824f035a491c3e68815103607d4a24906b019a145c5a040cda1e242c48729649053203320fad0ed042633920d6c14d02b6054c82290eb2b5240a20d3c0390122005c58b90e1007205ec02190850112024400b8503092609bc13b91bf21ca01bc858803f011202440468a7d21920144878824f002e1b8436792892bfe06b4a05906b1ff650a43f3885d10da1f442728643029a056c873876b208a3914875417b802e3d8c7f186cf034d01be8788017089e112c22290e921ca439c7b18fe307f2179a01cd0e1008601bc01c90ee80df3eec0d290848073438402190851f7603b413790b1007e0224048808d14fa4324028827721e2093c11c90eb0072112c872806f027b142c2c3406f8086421428581208073093c8708277011202440468a7d2192014413790b1007e010c8428fbb01da00e4924908500de05340ad8153208a43ac81481c3038e046c28990ef20d653f4a8a89171ff6439429290e7203e04f425087e1083d00e602190851f7603b413790b1007e0224048808d14fa43240fa805104ee43c412790e300723fec0bd9045038243bc83594fd013208e487582890476054c814851321ca04f43ec88050a1e43b442d84848513113c225844521d2439487384b107f214ecada423b81da432402892488473056c22885b7255905ee0448091011a29f413b826f2162432402190851f76438c07690f1029a0da40bd90eb280e1ffc0a1852d21dd05ee0a68fbb01da09dc87880890122023453e90c904de093c0bd902924560d020bdd0b1007e014428990e508961f3440d836d2c9104f67dd809901da567c28790ec807303b4864805121e2025c16c958d0fce209ca55823b06d2182480f9045007243ac096c15b3005010e033904504de42c40448091011a29f486491b1070a0da403a8b55068640a48dd906b058a2baa003c091000e3eec00b8008800f001c0339045029e093c04680910212010c87882711e5243241b3812d20d6045404c813d10021fec426880706fa0ce403a817a825b0dcc0339045036e06e47fd90e30f1e08e419c9718808700ec1b9824f00ce4114096906b036e06e47fd926501ca010c81488b1090e0b8a021c067208a013c2899719008643aa096c0b500ce41140a78099025a438c0df8ffb03320a2422890eb0a2640a419f87ec851302640339045022a053c127834a825b04540ba86651f0643ac3fd85130fde40a417c9458800f093c872812d21e2112c003807506720a240cc906a851300ec0339045029e0dcc02781b703723fec932810d81ca55ea003c44b0076019c822814f06e6093c0278007083241ac0db81b91ff6499414480e505c655ec08690290672541220cc067208a053c127811501320a240df8ffb069734a4b33428986e6411487192650cca0b8c0c8d0eb02af143c814400780ce41140a790ed000e03947fd81b70b0d04b6046809102123ca48648067208a04b408a810f20d640a40db81b92e323fec8718339047104b60339045011a02440848f2921920d9c13890b1029e) (ReplayFast.packedGroup 6 0x439c299833f0aa501ae0409045009a3fec003801700da43a458d816b02e240a40468e7b11b201ac873408d81024114814810f21c200e484280858ff61fbc042406d807242140409045029a01347fd800701ea0234814810f21de03940e290e303c643840b8806d11b21fe440781dd245603e4095819680db0204822808d205200e484280f5029a005c29280ab00d903960409045011a40a40878039210a03d48d09570811b43bc01c9085011a41ac2878120811b05ac01c9085010241140a6808d1f761f6c240851321c902360409045009a3fec01c9085000e03e48068b0708ba439c87285332b5a130493d4081809a3fec01c9085000e43bc040902902be023440f8b1b21d216e428790ed01ca03e48068b07087a117487390e509320fcc23f84e31116218c10640e5809a3fec87781c120d600e40409029011a42140af8007163643a42dc850f21da3eec24187b9252a20444aa408da1d6023487480a7a1de00e484285b7002e056c06b8525168d0236046804d1ff643bc01c90850b6e0204814815f0382015400380ff012610f422a90e70a563d74aa694fc811b01347fd8039011a4212040c04d1ff600e48428081011b03d4076808d21d10206040804d1ff607048358039210a062c7da4081807242140268ffb0382394c835404d81ca149401c9085009a41ac05381210a1e40a404080e721de03c48eb904481e3029c0728525009a41ac01c90850242143c814808101ce14ec28590e721ca128421f8947102a3ed2072d0ef002e035c026906b014e00e484281210a1e40a404085b921d258c47dd80e5092612842d185a721ce2f149c0911a81cb025c0a982ee814f43bc01c908521d6056c04080170b6e47fc409889901ca113405340e58072421404090eb02b616dc8ff88131132204494a880f2542013483581210b1e039c00b8f331e5e43a4b188fbb012e030405f8e932b761a9c13d86c911ae1124053c5570a4a035a040c04d20d600e4842801721de020487585b70156149405385b702b611342ab88992a31020601c90850426143c04040cd889a02ac2928b44814f43a4b1881a51f7502060d09028809b00e4842818f009a411401c9085029a039c04088072c5d02060268e9f20890136026808102ea00e484280e70b0e43bc08d815f00724214287851721d643940a485b7089214947ae40a590223ed2040c039210a40a40ba91a101ce3ed4814803902ea4684088809b236d019e1b38044809b00e40c79084808b0534a154039807243ba021c07507a100e60339045000e00e4875816f008a3fec02a80fb16362c1c04990e921ce117429990e52b5a217443088a31006010c46c815721d90116022906b007243ac0b78067208a001c00b804d0a4a14cc873805b08ae2c1caea80e30212035c87485b10b4643b4a46850f05f101360678045007243ac026846108ba115c24d404d800e324c0228067019e074c822906b022a016c87384a1009a1ffc09483e121c101363f4886f2b7656542af8fbb21d205ec8724045807243ac0b78007002e06dc7fd804521d2127402690290a1e43b428982070b62439406b84470a4a158c07895871f76439c02d84b2809b06dc7fd804521d2416c01c90eb00ce4114003847d21ce016c22b8c92808b06e487181b71ff600e4875816f00ce4114003810908c23f9c04990c905d60b6499a403980ce4114296803920d6045404087fb100e0114874804d07c2438c0e9839902f20236aa68fba809b019c822803920d6011487481090a5a079c08a80810ffe21bc2a5800707d206fc7fd804d08b6115487290e700df12842af404d802e024c004873512a206647dd40458a5a16d4459403980ce41140db8ffb007201a4038804502ce05b481490e104be133c131837121ce43c40fd95ce808b06e41f480452e3206e40db854b00ce001c00b88bf1f5a42c412e825121e2432402c8f9121d216d406b85431df22f9460b8c11075900e603390450a5a00e487081eb02da0114b8c8339117e06e487181b71ff6019c822852d02a2013c003804d027e050c00a8369219229f421e806f014e5802037d0b1007e3eec1b680e52501013602281b71ff6019c822852d02a2001c00b87ff1006223403785af0b6a43b402690e880df152c06b85570e6a10f4049404d80ce41140a8804f0a2e58c48728fbb01ca55b2022c1b921c606dc7fd8067208a14b42a580072052043c02290e9021204bc0498fe70e6a432417582d9139100e60dc90e300ce41140a8836502862004426837d067201d4b8c9238804314e41be4007800e41ac01c8373004206e41f4402f80ea0ce448d4021a10a00e41b9826a800f05d400380390112024400b806f00ba3fec046908502b200bc27d817d09263eeca7e95bb21de11ec3f285b30b6e43b4875850f004100be84280e702b205d41278089012243a4066804d005e124ca1487e725421f44407803d008207d40b19028809b42147dd94fd009900be874908502b2026c064802f0866149405290450a7643bc87589712b1e4a942ab40a581ce056429b94a8811b01bc7fd805d02ea001c01c824f011a0224048801700ce41140a78115027a3eeca0780c9005e02940be90e920b603340c884330a4a04fc3ff95e928c643948588271191d0646874905b0072019c822814f1ff6124caeb8367219259148e1417d9d92))) (q (ReplayFast.packedGroup 6 0x1e6b9c805500b6012c25d80590042165405d8079271e2ada03cc05500b6012c25d80210b2a0164b9c80bb03c6168c03c41e380b2003402a805b009612ec02b8079a71e2a7202bc04b00b6015402b84d100f2263203ec02100ea078c02a805b009612ec03e807b1419078e2d6805500b6012c25d805904ba2afc2d18aa480fb01dc02a805b009612ec02c802100f62a045528aa10eb61654523872d077a0ed4546899113e628d203dc04b04a101de02a805b009612ec01c83c1152d016601080750096015402d84bb0e6a6114a6c8999149e0f0439c404b80b2012c0f696a480b300e4618404b807230c42d68039004201dc03e83cf01421cd42e4916f09f900e601c81ed03c500e6a0e804b004201d401c8add142601645e6801914820f3c1969393077a266a02cc02100722664674403983c6507402c805500f6097c1f283e105d600e429a92b713ba27544dc8019030a270212fc04b283a01ec010825f079e0ed45308a4f14aa1cd42f48a3884bf012c0108535076a0ef412f831d07d1097e0c2898a80f700840f180750096016c57783891332097c0dc807b07d20c741de941d00b2261c4d98995134a26042d28b3c84bf01dc0f1853507c601f412f8e150b19078e0f1825f80b6015411dc6cf08e2130a0f1c23b0b5a008467481e3047701f403b84fb0476012c02d8055078200840c283b5146909760108c890155094602d80550781093e2d6802103c633a211dc05500ae072a106c5830d99012e025802103bb611403a404b804208343998a5d135e08340108077063a012c0ba8075196607b4406404b863a0a6411d820d0e66276402d8aef15fe297448e86e100420164025805500ae01d41c48cb307d206e451281dd2536419c81d8fe120c60c24832420d849e50741068b1c849f561403a802084770f4c03d42278d722bca109c69529e508365128a5d00322c4a103d13f1cd644aa0face1d0f5d07764ec8aff046e289205dc7272f5a24143e380bb15620ca454040bb8a9e02ec6e88a92834f1644938407b80b20154baf4079933a4482010c021270625d2010c02100f2061449f407980f200840ba81a712fa015449b83b32bf62494154892c80f300840ba81a7040e25f2010c07900ee01ec03e80213096466c49783b91249008649f81a712fa07744b2805900aa015c0e5853503da0f8c1e98959000e0f4449b802105fe4becafd82d321ba169ca4641dd834e25f448a80590096015402b86e103ea25640ee89610ea21afc10682130a6a0f0c1f083e3079e0f4c8fb825f000e24fc1e889370042244497d83b31f0e08dc07488c50c2234f486542139b7605d449b893f034e25f403c807d076657ec4929269125908360d3897d00aa015c0e596a502ea081e1e783d3127e0f44afd893683eb07b449b805500ae072c0ba96a500b64b844a481a712fa0f3c1e9893f226a0f4413981110b5225420f1c5610e6907760d3897d00b60164be28aef0d96189c314913512da26b438f8727126e25448f688ed2682454c3d883d0835b506c8f641a787ae069c9138964834f1e6c02c8055034e24b41ea8a030db60bd4492828f1f61069e0d3896d2e722584317807b0dc201f43358059126e08dc86f41a78dc25ce44b0807700b201f40d38959234e24dc1e88237035a24fca6e86d91292140426890d6835b5ce44b091a707a224dc11b8059078a0f5c86841a7941224fc503875d00f201dc03d807d278a0ebc497419fa4f2239c2cc419ba8ea147c28e8541032f1d041ce41918eb21b0a0c5c74929b61f4a0bec72302c60cbc933417b8c5e1c6445c866e814b02949cc41798a3235420b1c74515521c8a0a8c745051605446434157813a27ea0a8c9f1231104f628c939926760e148b3413186560f1413f86bd2f1e18bcbbd823702ea52bc46381390f925cbc0e9412f8f7a10ea095d0530a62448a094c6a30d8a1e542c885a72652240c47d88791106454c8cb92ff24521ebc73e82d70e225d8a090cc090766338a088c32b0eaa45aa07cc07516cd03c62a1855b3002146a072cc7b0ada15a438397d90b921612053c45528f502962048c8681331c0c7044085a7024c8423640818aca0032036d34304de00c416740498e2e146a010c077004603240248fe91efa00847ff80591fea015c7ef8079004a009c03d806d026e3f6c0cf893106863fc411392ed234625d41d7893f29d624dc1ef8369200101b60108fff07120ce402b8fdf00923fa40a68f7d0afa01647fa81a5126e25b41b4836b20020f7c00382530556249415f8209044a0d3c4ae8fdb13c6514495940499efa00847ff8059004a01247ed9343069e3fc415683e507c2001c17582bf256e2602024c0211ffe01641f283e1000e0bac0d592b712590086024806d00b2015c59f8ff504aa3f7c0a780208093012419f8fda80930ce4024406d80ae3f7c02d90050a66403a035cfe30d9e2c5a026c34f2a15007657c9560802f200c3fc888d101e11cc2ab4007802e01347fd806b21d239ec00390eb01024114877852d007242142db801d1f7603b400b90e70a86110c0558f5c80d7001c05390ea803b0134098400780d600e48428007013243a2003c039210a0204822804d1ff6001c58d816b02e240a4870810f00da438c042801c80db40a40268ffb0072005c0e291a121de39ec036408da52a0292036c081208a) (q (ReplayFast.packedGroup 6 0x15b45e0815b178a19d45d484d1034e1a6a2b6d3831786056c5e2800d170e4f1c3b6415b82b62f0c5c3942d0ab62efc34d856d2f020f422b6c56d17761cb42ad8bbf170e0f241d983af16562d74356831d1a5e2f0465992c303de2ef49298bb88adb156c5df8b870ada1954a19456d87660ebc595851916b9156e2b6855b177216642d08bc28b331df42b6cb8702b615a4a168bc283033b8c0c04569996e1a6c0ad8bc30d2e2e1c3a286b916e634bcc268bc1122224341c4889f0f8a05445dd8a0b271a2ee42c785752d12146c46a879082a34e6411288a1081227140a8455b8abe24445ae85690ab62f0a2b4c3af07722e1c8ce8b2a8abf2dccc268dbb170d156e44f869b29761ccc5e0863123462eea0adcd2f0e662f02079c59103fa136434c86b9115223742e185c70dd21b94228815b01e60984a004557a71e2efc2688bc1034f0f5c9c192731786069c5de419b81e2017c0cd430d9b9e4d6c6f141cd861a0a14baa40fb83a6073407d80e08a7313443a885a71945055e0ab8b568a6b027439e452b89924c8c70185c281cb1c9c2a785a32639034e1e8802181ca010c03b8c9d004214d464f854f0a5632a4ac28ca501a632acbcf8ca126b6163c6ca8c9881a7008429a8c9f008603942958ca92b0a32943a28077193a153c8b8800d17ea034c64c40e58a6a327c03b8c9d0b461694072452b8a7214d464f859500421c9c021833900ee32742a7874d137e26ec2e285c303ae0764262852b120223ec448888f22a61dd48f68263089e55ec2ab8ca10c623294a0e8cab0f5e1eccbea836508e24ebcbfc4557937e14d464f8595004214e403b8c9d0a9e170c39385c50a56240444791ed089e075c0ec89bb0e9a1dd413187cf107623ec8a985ed0aae32ac33a8c9b11fa507465245578ab6495c31f452b8a6a327c29580208a7314d464f859500421c9c0218077193a22b4455888f0f8a47b49c683bd0c5214e465045378b2a4e1229ac07707a216b405040e58a6a32aa03bc0770ce632aa03bc077195253dc03b8ca901ca16740728077195214dc38b926c81cb0084652855703c218bc0728c9f1546244444f883d1931155e0728ca5004201dc6548557193e2a8c488889f0a1232842cf807726b632a22abc7670a6f01dc654859d0a6d039664d8077229232a203bcc9901ca327c0108077194a4eb42c884d911f649c48a981e111e2326c5519381195503960108077194a14944dd85ad0b3614dc64c83d10ece165c43d407780ee327c01094c719561d2464c86a303da0f442cb88290a9631dc07245398a322fd203bc077298e32aa29ac675193501de0108077121a1f14295d3ad193101de0108aa319361b3c8ae847111e245bc0f0858f01b2060c0bf83d100ea322c5338ca10d521a443a280a5052e60e447995f10a1605cc2404021994e4e3c6558021193a01dc652856529f632a429a88fb22a60f442958075243609ac0f0453580ee32940108c9d194e14d49828ca08a6b329c0108c9d0ec24e342c7853680ef008464e8ca70ec214dc2ab8c9f271e32ac2cf856513ea0f4465480750f02322c26d832f11f6060c8a980770a6a489229bc58507a20bd403a4021994e14dc1e880750e8a329c9c78cab0aae327c2d287530b2a156c652853911f6454c92b92050f5e078464d86b50ebe45740c180208a730ef49c685388ab7185c32045578b5a155c653855983da1faa2abc0a107a114e66508b0117e914de3998ca88a6b169c64d452b8ec215949e2807518dd0a1e14396cc8a4702d4163451183da2342119c75107925ccc488889f118a1a5c1d787270c5e006438c860f2d8e062c4ef823305fe13f62218e7089f71b3c97344b990d212e4c3a44eb97062c9c1d98ba489cf0c8417c416582ca0da20bec76102fa0b32272c745297d05f639b92f70dda26aa010c02102f9029601080a482c700840b1415180420542072c02101c9138e0108b3a89b7008437344d7804225ea267c02109d50606010818089830084a6944bd80422ab225cc0211f2112ce0108652895f008426d449d8042144224dc0211df512660108c9283ff00840ff448780422b2a242c021159d1206010865688fb0084a32447b80422bea239c021158511b6010939e871700841c544458042309221fc021233110ee0108c14886700848c44431804242aa20fc0211f6510660108fa6881b008456841ef804207ba1fcc02118690fce0108c80875b0084b694371804226221b4c02114a10d2e01084308687008453b431380422742184c02117590be60108b1085eb008458542e380422c2216cc02114850b5e0108832859f008438342c380422bda144c02115e109ae0108ae483d300840f4425f80422b8212ec02115ad09460108ac8849f008455c41e380422ad205dc0211551024e01084b280fb008454c407b80422a4203cc021248901de0108a8a80b70084189405980422a2202bc021150901560108a7e809700848e44037804200da01cc021012500a60108962804f009488585c1220d00962db88388047415481f85c120a50086011805700aa016c02584bb004201ec03a94f12f4628d41d889908047015402d804b097600e40128023004e00a403d8c7f154a015402d804b09760164010824f01560974532913680af01640108ce900ee015402d804b0976016403e800d00f22aec55085a300ad) (ReplayFast.packedGroup 6 0x16440fe41878146015401285b1030e067c6dd87270d3249ac1d98b6d03c218bc26988e111ba5e64b9841f1876602720cfc3390ece23349e08156830f028c02a8727004a16f435d85b10d3205dc488890d113e1f1437493270b1e5d14493926b05560a7474689ee82ef16f41888aa3240a02145dc40a380aa16f42d881770e4e0a6409480a30ad24814488889f144227b43148519178e2ddc00c920f1715028e393829902521d146dd936d0b361584980920d2d120b8c28d8681043a028c143417782ee16f402a8727053204a48ce936c82ef01543a493830dc216f423486bb0b621a6425580850622089c48882f710f2220c44f84a3144227b420786290c5e05dc1d78187241e56220c3c7410d62087493b80b527d253ac0d88ed70c4505de5aa8b6100321d043588223043a2d5c93b80b5157901569c18081004a16f42d88bed03e218a43188bdb02ee067c2c7805482ef2fb4314863117b60a6c59c93092e9a5e9cc4f405582ee146410e8409281201540c38189831200da14dc8df0f8a4eb45e8829b0a32483ca0441f1810200945f68727270616f423485b10d325b8c47088df10ee1f149d6932717a2163c0f8829b9672483cc4f41f1911e219c5f6869917021d3cc19860d16d6152c3a2851f0a36424409983ff17b6029424686b1044a148a0cfc7270d761a64bd6890310f2227cb0a8a210dca0ffc6768bda804b00942cd80250dc215d42ea85d103e21732042c5bd0b5248340c2855a804b02049c185bd0d7616c404280250a9615940cf80d70b4e16440fa87092639067e3ca84690d761a645e88355178a168c295819f263a170c6588be3081e1c2c45786290ebe4dbc4538883113e173a012c0850dc213e439b8081270616f42d8829b17a20a7c2d18bc50f3a1d8477c8349049e097405781b5004a423214fc35517a21cdc0cf840f053e2f143b0854727920d261aa869916d6017c35085211832240a0cfc4690d761a64251819f10fe21f431488770f8a23744eb848f14161ba41ff8bdb05563d2c59c429f97a2103c20b8be3053e240c505937317b50a7e3af87370d761a6444f93770dc90a6e04285bd0b620a6c29280d700a71a642d48753044e4814488889f13da098423486bb1106129c07484a30822014c43c8a8f121a1f142c881f51416275c2a88404853702142de829b129e252c5dc85a70abe454c079429b810a1e5439b85bd08d21aec2d886990ec21374391858f053624642078b75071a21e4441889f13ae123c25289ed0dd20ffc314829f069212445e3438d92062444350984d013a2d7a14dc7610d76169c09588830946103c2a0412b92062444416923c810b0a6c2d885bd2706020437084f9010a20941c6841909ba2f0c9b49515025513763b0858505ea066a20cc5b10b7a4e0c04086e109f20a6c5f7859f0b4e44ba14dc5b10b7a4e0c040808517de167c2d3856517861904c16891117c21d7cbb38692810b163c5f7859f0b4e25bc4b984690d761a64042887f110621f443b88af11ba275c24785c72fd252ecbbc86e8810b169c4b7897308d21aec25184a716fe1a643aa9225044e07d4488891301d2110c44f87c729765dcc2e34081853602042de85b10dc2106427c87370eba36943c4913709ba1bb404244dd81ae168c2ab441998924f942cd841885374e042f484dd2df2103c3b293830a2216c42de86e109f20a6c8d283d117be177c5e68beb0b221e5423486bb0d322df43ac86c311821f148ab8a270d4209fc2f344dd8bd24e0c28885b10b7a1b8427c829b17d611a435d869916fa158c3ca8bdf0eca1b848d283d107ae50f4bb4867d0d12142c286920329f22e4480189e485371d94292829b0b3e254c5e484dd0bae163c20785872fbe5da214dc7650d3215142a585630b6a177c317874b2dc6238446e888f0c1a1dc4392872b153e2da404e829b0b7d16d635d86990dc22f842c893ad120621e444f91a52c2a288437483d107fe2f4c17d874122c62cc22a2c76508d21aec34c96f90a8a103c2eb8be1275a240c44184a317c24eb447d8765234a0f442da94f10b6e07847ab829a8baf1d2c2eb45b597c24eb4a7885b511f60784774829a8bd31b8428884f90b7a11a42d8800d0bd24e042fb8557177117de2fb85a301ad17de420912f0a9e2f222f4c6e10a2213e42de85b117822f342d191368a231b8433985108bcf2e4459a939501f1175e34c862f0d0a22e4b7145cf91f20f422e6cac70719172e2cd84f88b7b16f42e4d383176916fe8d28b428b7b16f42df8dbb256116fe2de8bb30b621a64996938107a22ebc2b58b708b7b22f49c78bb70b621b8427c8bab0b7a2ea42d291368b7b15946dd8b85075e4f245ad45b18dc2453c26585b1176e16f4288c00d0a2116f626585b10b7a15848a745bda29e2edc2628e830ba616d60da81bd2c8116c626585b1229e1eac90792b08b63453c262857503da17622d7cbcd0b4e2eca2d5ca6323ed16868b78b848b3f4e0c5e7459d8d6e533a2ccc7270a9e1d342cc859d0ee916662a7874d0b3218342cec8ef0f8a16722ccc3730b3206145ca85a10b3e31ca2d0c1850f3650222cfc6290b3206145ca817f02ea14645ed82510c622fa45c08a5307a2232442a89070b3b4eb45d34599a2ba2e9c0728bb6834f056c5e281a7283a2efa2b6c3d707d9069e0d38bb902b62f140068870834f))))) (q (q (q (ReplayFast.packedGroup 6 0x642d38dab077a30ba1b1c4271d09066687f836321b90356838819901aa3f1208ec4410492058403a874507ca0f8c4fb811d093212ac576840706261c84a8a86730c9a101400c8021246a0782203c11d15da05840b3849907ca139c2bc8790858b0c4c5fe8d6308de3bcc00c8778823b092403a83e31baa1c7c26d80bb82c204740838167049206d403a83e507c60c4c1338f9513ee0c2c0c182c50e3e3d3405d82f5080e10941fe42c58e8a0a8c39191c503f646b430e840b083d09260b08167020e0f941f1824927060b140da971906260b847ca89f7239a0c541859445153614ac15191c503f646b42058e770c924ccc443868104be00942108cca858b05840b382c50876148a2a2d1ad062514ae28694228a474e0c0b0816707ca0f8c02f8137047e0c4c018830b121110ee124816102ce0b141f283e3026610ec18582510a8a27dc777889a8877041c0f6816102ce09248ae8133058a4e0c05183e507c60754291843b0b1e143c21f850d0736375401c443f8a562a6a21dc43f043e10ea291c5870492503c9c1816102ce07b41628a9b22ba028c1f283e303aa163c28b85230626545497b852ba56210444438c5d1721148e0b0813302ce041c1f282e113ee471418a89c505ea02ce1338f95238a283c15189c50166080c7a68163084a10c2220c16102ce0614162434580fa0da43c8424987c649cc0b0816707ca53d4a8a831304ce092480d91ad00624822189c9e9113506568d197a3152905860b083e507c6110418989e9036a0d140ca906906c641b21a2c3e307ca110418989e9036a20d41f28441290a05841f1852324e64e0c11f830b063a0f449b583c509be2d5c0f084dd068a0cfc11b96a322a9148e2958544862711040b083e305c20c4c29183a10aae15542a2c3d1109615122aac16106260f8c170852307420f9422094850a570c2c1ac452387ca11040b08313290a0b841f1820312120c2c9018359a70608fa189c10703ce3e5413383e500ea06ac4fb835706a627f4189835906161c7c8e2812723461924b5c894d0e4111060f38161020e0f941f190f3067e14ac1338441036a412488785230aa601d44d489cb06a5148e2968533221a2c1c88144418a5611040b083e507c643cc19f81ed091a41c405185232092154c2ab81d3221e0b9c2d285548aaf099c1f283e324e64e0c8d48359061608fa291c3e507c643cc19f81550376148a2aac9f716d514ae0b083e507c643cc19f8155113606d40dd848d20e2148e800809b0fd911060b083e507c643cc19f810713fa541c03a8523113606d48c284412cb25a4c590452387c60b84901431387ca53b4189941089bb1d7426e8bf88a1b17ac38d871f09bb0c4c3c5416182c2148c1f283632059058681284dd07ca0f8c0b0850d205d058608381611f2a099c03a89f706ae0d6438f8b9b0852049c2a0450d87ca5214286852a8a8b0f145ca452b89ba06d480b839907ca40b41f182e1074a0d4c810833d16ad148e1f1902e8a1b514c185950a89bb0f8c817901307ca4b3a255d17124a22bb2253d0f3221a1dbc88844a5ac021102246d071032a40ba20cc3531ef652241128322882b361c1da8d56882333349e08a9a881300944434405b13e30fc1da8c748737196c3c8438d91260ec41de8dcc854f0a9c1da83b118d90a9e61c83bd1bb5096631886b90d3a1d249c6840125763a4463c8903120223ec22482a704b2227c447915313da4ec48fb80f702ba0cf440e83cb1ce10c16ad7830520ed0d2644e855486231e74a8a430583323f4a14fc4ad2a6d00be0178ee0853b00b421d429ba57a4fb2143c2b72d71088e1c292f50545087629e89fa8347116c082806b03463f8a0fec0e70eed07c60828038833f1e4439d407984ea01e20c3c0f5253905deb2180352b2103ce6ba83b51a9d03c639b876123aa2cba051c06101e20f444d88b8901462f2c9c7938107ae2f345e4813116e903c606b932500c3035c5e88b7501e226c45c480a317961ae49c188e3309a167c34b8279294e03a4488889f11422f1c48687c5271a163c030876105ea1612078cb7501e20f4407489b11712167c1d98b2d01e65e945e340f381462f2c5e889b11712613448687c5122205d435c859f0f2a4e341cd858f2e9e1242078c9b117122f4407480d716ea0184afd876102ea136a074c9b127064252051c0a3283a2f42051c0a31b760182051c0d70ed63b04042d305279219c478d40558d8a169c25340538ac2146a012d3830102014c5f780251b7614ba029c055270600942de80a301e6014c07c872f02522f342cd892722a9014e051802501e62cd465b8055014600940798b35010a25ac4b380810b7a16c45c880e901e220bc0298bcc81d32cd44b589670f2a11a435d86990bde2f043d782271222243c441889f0946129c4f68b7d082a03a431482610a322f5c2ee872d09225d94a8f828305020c14283883681e3166c2d6802517223b042c3858516fa03c40ba86812bf6070cbce83d0810b1b8401285af010a4c042cd84ab0d021a3c23b82e304364b8a079c025014625ac4b380550b7a16c40bb874503e21c8c3a38053179a166c2c3818507662e42029c6bb0b4e014c86d80f282ef028c01283b901f1028e0c380a318d616f402a819f030e028c9c186e102ee12ac609417780aa1c9c0bb890d0f8a3234993419f8b4e) (q (ReplayFast.packedGroup 6 0x1ccc5b481970d9e166c0518b590d46066c5ae87530b4a02ccadc8b610e5a0b9c9ef419b8e6e1b3c238876122ba15943388f1b0d521a44058840c832f03bc63380f90e662da45b280a316b2065c48688510f8a4ca4387835716d603bc8ae915f02ea2d5c11f945f30120f420cbc0a306ae2dac077864116ba23c45b182e7243503be5ac802516ca03bca7b8b6881df03bc5ae831116b60d5c5b5879716b211a4351819b01f209cc0cb80a316c217743968a0b0252240c1d991b316ae48bc1e8419b96b203bc5ae835716d62d6c36287490e4e3b14051819b11f6454c2d596ac83372d64351879f0ac2163c0cd41978d460d5c5b586c504e61d8496280a30aca0ffc2d385910a822f64207887510fa18f2077c31116b60d5c5b580ef01464814488890d10f21f145ac80e50d4616445058bd901f24b4c5b040ef96b60c441ab8b6b0ea64814487888f01de03e439381970a9615dc2b984e30c1a1dd43148373059e56741f8419786ae2dac3628b590d4616a42349205121a1f143939327121e223c48888831176166c3a983a114ea1dc45b186cb032e19145b085dd0be260644f783ff08fe082415082790a3a128c590805f0a621ab41638bfb20a5065e365859b032e017c1c89059098a44ca1d0cb5908d2166c31483a116c61b2c1f18197a8ea147c28e81970c3d0f8e314835716d6481448888830b521b1402f8391098a128c20782068723176c96a839087430d5c5b59205122223142cd983d305a2d8426287410bb64b5428f8391ae321632188c31116c90d8e55191fb0a110d5e1ab867516b50d5ea0e8b6509260c460128b58861f415c6de913e85cf0f0ca658f0316ad0b362b28084857b2e940128be6854f0e2409280b307e206e41fc94e684a3043c57342498e364a4a05cc9f9252d02ce0598321063e02ec05c879109ce04d4a0841c9833209220cac7992a3d01b61a7806c831300844e1417b854e51120aac74102a905e6394890a82e7159c0b941278116049a092c3e900420faa090c3cf0ec5043624e849e81e72cfc7ff40b38172008418e83eb079e02ca05dc5790af600e205cc3210052197c05c868325aa0e441ef80bb2a0e0e841d2871b0e3e049423692f3031102ee1c4831d016502e619080290cbe0e441c483df01720c7c18a802106d213b437c86f308b6292c39b90230f063a8c8dd81c881730c8497b80290cbe0b32059c733047d01f6059879b00fa0ee41d78c1c816730a46ac83ab19c500861f1802124e602cc0f683e505ee19d4a7a93a301ae02e403a874509ba02ec18e97a3082a03cc6c182bd1afe35b46b2841702f503ce1da859503c2352c1948d5481770f8c01080b9274602cc9dc819881730f8c01093a301664e0c12483e300424e8ca7a81a724e602cc1f280b916f219d45b884170e8a13745be938316fe0bdc185831d16862dec34b8504817300849c183e3274602cc10d407d82423372010c1e7017601d403e9383004101f63a283e507c6541c9da938b239a0cb46ea82a315da12f4c424021817601d419c81e7017202cc0f683e507c603cc0cc830b062e0c7402c89f7087a01f41da80211ab501f65118a1f1b064a34879904921a2053c12a957b09c2442403e8369068a129c20a402183321d1417b83b50b2a00846aa86c7021a105428682a3267608246a892bb0e5a18a451b8c2b0f1504365028a011d22096431481788177079c05c80b303da0f941f180a3170224d4499938316fe02ec5b6821b04920ebc1858317063a016463789f716f610f4879904921a2053c12a957b09c2442403e8369068a129c5be40bb816602ec8ce8b2281772dfc1dc984516a902e605980bb01720654086830b04932db473a8b7e821b02ec0da80b9032a02cc1f2810d043607e612782a2821b06d41f281f9021a046c08e805e821b07e41368499087a02ec0dd80b9032a02cc086821b96da2d541d78b7e821b0adc05983e507c60ce410d9485121204320fcc0bb0172065405983e5047e07e4295835683f308fc1a6831108222db20aac40b09025d5a086c05d205e43cc8688fc5200200f40aa82550219065605983e3036a4ef48c28b2316aa0ee45bf40b987c606d441a80bb036a0f940fc8195234602cc1f1824906164b2c05c8b231e0e2db2124c0bb03f206d41248733234602cc17b8b8116ee2df45bd8c6f136d09261f28195234602cc1f1831d062a494453792cb07a2137c05c83990792405c836833f16d502e681790f3217202e483841f983f2017a05dd383017506567bd8194817701d40da83e509820f8c03a81b5277a02cc05d819983320ed4bdd4199983a0ef46ac40bb823606d41f280ba82c33c3c83c40bb823a01d2059c3e507c605841248075017602cc18589f70626046c08e407780ee0ed436b411d84a21632059c11d0492058403a83e507c60664059927329ea4694a8a85451389066628682a303320c4c162d2f72a2906668d791c481ab158c2148606816704741f183e503da0584124810702ce110405d831500b603540cc82e7061e0bdc0e995150ac602cc15384050e421ae416290792672461c0ce807d14f23a44bca83c10c490b168ae840681670584124811b05c2047418a80bb020e059c03a83e523461cfc9f6940f0a2e1a04059419980ea0c4ca8a819906c6101c39f93ed281e172c33e86810589101ea5384050e42) (ReplayFast.packedGroup 6 0x101c0cc423f837a049201acb9b18b100c601081bb037a0a541e881eb03ce06d464a812504d229f4a2993ef04960914b2683a5006a00b4018858904060afc11f87332be63d441c9423f847e57cc1ad4295837a04940dd81b50042079c99696c505d6018c13482a9051e08fc1c48215032e03a4c50428f8e664fb41c94287aa2a052495a802b2b8909c63d2858c84cb0b5c775828c845708ac5bb93831af20ed41de8d51196e224a12cc5a50a9e3652115c07516ed088601c8309195908360d290a4840b0e1c1c28038839f431c7f982d11ff106be3478295052610c20d1c26904ca0a8a0cfc82912e2035a0bbc16b088905b620482da81d31dac3d5816d01d200841f0819f01de05dc92886ab0972463c26f80190756421c1608b228203040457141778f561dac074816d03da00840cf83e1000e0dcc1c997d10f7609bc134817705b64674252931b166505de077872b004245fc00386b31f36503c281931b02ee212c591419fa3460f8400393ed2f465614bbf8215281e0b6c1b682fb238a3e6c1e841779fca18a44ef40e983da008405183e1000e03a4048808904de09dc1c28177233a129498d8b232406457c14784b90a02212c7f28b3282ef03bc13b826f0ed61eac4bb852f047e0ebc18c84df127a4daca4a958904b20d8c094c58f0b4103a63b5816d072607b41f08021014607543d580e90a5e05dc09484111706164421f848517e504a6393876b0f560a64c0492b10252221a0bbc76b03da05b4010839301d214bc051874907a231bcb99890d0f8a4eb444340e987c2612c9da91cd036e0f449f788c2812714641d69398811f00945d3406b85d6010646183d0807b0be43824005807a00fc002902114f6023c2fd85fd008200ec7c78adb01261c1437f845b00d5023e020803d007e0014810803b1f1e29ec1ae902515b605dc049839d20725f143d090328083023c020809394d200f401f8005204200ec7c78a7b159a3f8c8a2903508be17ec1388b0d099645943338a830daa0ad2020ca690146023c01e803f000a408401d8f8f14f60104ac28ad50126165c92c4093844a17ec0d18704811f00ec01e80051f1e00fc1439020800b03a4002899701460ec4c228a3a800b00fc01d80931f5e03a41a6808f0082001499d97a315822b54724858f014600847d5409381d2023c00280a3050e0a8c1968a3b076a0ec456a97a3132d023e01f8041011e03a41a790bb069e145c05190c1033a06a4830977120fd023e01f803b1f5e0d3c074400581d200fc02080a3000a42ec28b90c10e7e2b542cb8a68800b028c00285170e7e2b541de83b5132e28ec1f8812503725b22002c34d0126001404793992346022caff9389074e529a049c03b00823f241f881250a26024c9e493cd154e54548a68ade812700ec0208fc90a26059c01f8faf069a2f344a6845f0bf609c43348afd02661854af981bd15be2a9a002c005007600fc0208fc92176028c03a808f826a0fc40498221281d01960de8ef8800b06bc020803f2176023c0cf84592226118c88b84652232001403296512239067e02090f5223e073c0cf9118839f010423092e9204e2b320d7c03f000e116c22e845f0e0a2b340d78bcd0f22023c86286e3217d023e1a7808e835f117c22d8705159a2b040208729035e24ac04788670a2e1cfc4808a690146269c56a408f807600f4048808f011608ac0168031026e03247c741af808200fc56090bb218a116c3188705159906ae59b8591164d055603a80ee81bb037c06e8296823f45140d591f481630d1c26184f8810b400ca508b0480f346ec9a1811f0745015e287832102d60c7c1b4805708ba119496a87a700960c742c595ff030a0f9c275404b80f2012c18f808502d6015c1b4846525aa1612042cc27009600840d7407980ea012c2c283210e8a146c28f813500ae01e422d92d480970084613835f0096309c010895e809700842878315010a07040e294b90b060494010859b063e0c84025847d12e25fe421380aa810b021403a95850b360c740c294a6810b0084287831d2c7202cc18a831f064225c4b13808507be46ec02588bf02d2489cac2815508b611542c186cd07fa0dc40e7862100ee0724c50838d034a0f2c62f40858042143c1f5802112e21be437980b1062a0c74042839f284201d2042c971041a428a02ad50100a9009e013908f30b2424a02acdbb0ce201542c6915d0d0203143ce8ef91e36462c09195a080ab1ccc33982cd02ea19c40778dbb00aa0f0c1e983d1010a1cbc10283af172a2db4bc28b8e810b2fbc5c995fb16fd01563998873014619cc16681751b7602145f38bef17262dfc35c984d2bf6238c488823f07a219e444182a93012033c5da84d100a9021639986730ce236ec10280851a8108162c789aa810b03bc3978dbb0f3a3be42b280851112048c19b89d30f3e081447d9153075e2db45c18b8f17fe0094b318c6e84e7221c5d341e390b20efa083c1ef0bb213dc27a802880930f848e6403383de041c2ba858f0bb613dc27a80330e6e1aa49839575009651d2019c38b0e6e147c0b48a1708f600cc02441079b6215d42c79475265e198413981e302ce041c1f8427383de333a083c58f0aea36c4a3a932f0df6333c083816705f1065e5c883b317d503be077819708e20d5c5b592212d59065e077916f01f203bc1ab8b6b0b1e))) (q (ReplayFast.packedGroup 6 0x1c8224ed3832fd9006e9c1801a89374e0c6df448da7063502242d3830a91120e9c1852e866b4e0c19a4481a7061b5a23fd38323c111f69c192d081734e0c05c447ba7064b72236d38328dd117e9c194a688bb4e0c9b5417ba70605ea229d383236911169c1915488834e0c625443fa70642ca21dd38314e10d569c18354886f4e0c69d4435a7063342219d3832cb910c69c18d7e88574e0c6b64427a7063302212d3831b55108e9c18e1088434e0c5f5441fa706396a206d3831c15102e9c18e2688134e0c71c4405a706377a1fbd3831c950fae9c18db687d34e0c59b43e7a7062dfa1f1d38317250efe9c18be0875b4e0c5d243a7a7062f9a1d1d3831ac90e869c18d86873f4e0c66b439da70639ba1ccd3831c3d0e4e9c18cb887234e0c66d438ba70638ca1b8d3831c790db69c18e3486c74e0c6c1435da706395a1add3831c450d5e9c18cd2869b4e0c7364337a70631d2188d3831bb50c269c18e60860b4e0c6f442f9a706381a178d3831b350bae9c18c4685cf4e0c60242d5a706314a169d38318790b3e9c18c68859b4e0c63642c7a7063802091d38322ea38f201ad383024600d215ad38300c233342c88272856713b425f417782ce05da155c1b706090666591938318520eec604984503310aa65cb802517610a86027814f1fb10a7e3b081628537443488785b7212d0a561028124851f0e54153879b1a8108fe3a5823e851b43f487c84831f7d09a635c87570dc90916439869a847f18bc2ce42198b5a21cc49380a0808309842288551304900b60168041040a05ac21941fb879e60d41f6930f070a3cdc8f441cf856e28ca0ded7ed1cd9010601c82050081058e2a0842b22ba060c0b141bb8ec2136a0d1c6290c62146411541818d3a2f520b8c44d2c9505b615b826d162a28ca0b0c2bb05660a7a0a9c4630dde12b428041498df6118c764412782e21e1c375411d82ba57b200ec15300390356238828d148a10b424d407780220282035c76709b5019658280251745018e78980a2809b05b404782da80830cbc10c40118ce600c40f6802103d601940208125037206fc1e7804d00c620342c6915d201200443bc846f1de605b41d8801909a9018e0268041024a0f4c1e781b900ca19cc01081eb28a64a1c1b6821503f201d2026c041024a0f4c01081eb009a00c401080070ce6010409283cf00ca46041e9806300ee06fc97d806b03721494017935d02660472031c041024a0f4c1e781bf0372019401080070ce6149401881ed01460f4403192fb01aa403c0798b810b4e457495840d585a641a4865814f0ced01ae0188065008204948c083d3079e06fc010800700ea05541e8806322aa086c1ba8af501e5018e020812507a600840f5804da8a64a1c15f404180ca00840f381eb07c20524020804d00ea5244035404d8ce64e2cbd182a9009a230c03b806a809b1b7ca298589057d01060a483e106e6019433980310042079c0f5804d00ea1d141c28205281e060406a804105d6018c14781c931421c8400c81612a2e1d9c21481270a8d0586118824303f607841b696a12e5a224a06ac161118603541254181806206048e684230d1e4bcc2a1416180ea19cc03b80d3234656141d88c911802300c603899f13b501360a483e100ca008400386730a4a00c403581a3281e0aac98d8f932a16013419c85531f1d05261f080650042001c339803103da079c0f584f1037602440908149251605840d182ab1f8a3e741cc8b9101d22e520b0c67300ea058414d81c90ac615bc20341498ce601940dd8091004200c40f381eb029201d43a285630a86114c290834f2a960afa0a4c1ed014619cc03281bb012205240f3802109e20484003803103d60e4c16d80930ac603542a180850cc611548a387df227106ee01081e703d600e41378ed303d6081403a81e7007209bc1f0803100424a2c1b681a3967203a459a406580ca04941c4807500a90526018802107ee1262091c5930b2a1522020c2eb047e3c5201ad49b179900c601a81bb037a00840d182eb006206d40209641048901060de8125036a01d4c258035037606f401081a305d60e24a7a8041118601da020c1b5053500d60dd81bd0042068c1758031036a00d40e783d100ea612c069839920f100d60dd81bd0042068c175803500ea010201ac1b503ce0524091951503da06ec0de8021034600c40f5803522ee375421b984b05d631c42c6915d0d0215c41478f8104d10a1e53381e0848b36ec638423f886a48ea0d1c23f037a068c93993a70249068e11f9453037a06ec01081eb03460afc2c486df0249068e11f8031037a06ec0da802103ce07ac0d182c714f9068ea29824503463ad2122c07502aa017c1e88ecf29964a1c16a8a728347093c0d1423f837a079c0f5823f14fa049211fc1bd024a06ec0de802101220aa403181b503da079c0f5828f052a01d41c4823f231a0bc211fcffd2d8a545c5f9858904d20582018c2b5006201d40f5823f040a0b1c99681bd006201d411f81bb03d6081415a81ed036a612c16382a900420e14122838903ce0a1ca8b8bf30b1209a41504287850e2f9424642c7a74e5934160c5632f9d09168bf8063274e0914b26820329fd0ad60dd81bd004200c411f81b505d601d41c4984b056a53d464a938300ed0ad6a8a848c85433f0c83742978f7a163423b803684d3) (q (ReplayFast.packedGroup 6 0x24c2d680c8812706b45e68093080a0e7413f879700ea1af420a87b111c624440ba889f03b2107c9f0849083b3146431494bb08f9024e03a81ad179a0bdc2ca83b51bc2024c1e184152f0a1cb46e586b11f2e4e641129831051602941f9808281270ed403a81ad05ee0fb409281eb03ce29b420a8093102e5e120d6c2f7032e300c59a849f00ea0f3cc25832d239a03746ea8200832f06b40cb82fb07a1065e14c81d9032e1b8400391f1308a5f42109c3df000d065e0d6819683b306b409283cf032d075e14c86e121123ffc7df81df2446492c04b82ad10220bbc85a929504da030419184cb021643e20e6c255054106b614c8dbb093d06761dc83ab0809059e5e08ce902ce53c40ce840883530f3c05041678812059c0cec3b51b69059e03a84090b2a059c48687c5271a0ef471889f318a1059e71d95c7276a32fa093d05d033a06a482f41178b36379206ec3ed036e230a06ac3db271601d2036c6d10d5a54345fd81cc80a718ac41e91fd1415012631586b717020e24114872d07a222dc85482370412230446391f31422484442887c911c22e546388325042609fc46494af05be1384a4640339a9200b6029806d1b3a1d540168d93006601246c880d503c223c434d8641022e2e0a06ac05305e201b46ce8755005a364c39680330092364435c862b01aa059c34d40d5892614948b7858f271a100448195871bad01266338052806701b46ce82f100663664029802d1b26124c3aa8a2b145e035434d80491b22153c2d28b830d3a1cb42ca853703ae076463c93790c6e18e493e85c281ab00cc6cc802d1b26014c0368d9d05e245bc478858f050d00ce6cb805300da367401987b101a601e605983d301be27843258f14806700b46c982f1121a1f149c6803300f2364201ec0b32b7100b601e802d1b320d440368d9d03c206bc61682f1077a2e0a016c0d51b2e049c01680dd03c100b6178872700a601b46ce93f70d3600b40b3d4b1146d049e06a8d9705e2049c61686a500a6124c0368d9d145628bc3148167035a0f2c06941ad80da3674178805301ba0784393834b0d3600b40d6864082cf1c9c3aa97850316277c13490b706ee059a06ec2f100da367402994b10e4e5eb4bc8978481ab01b46ce805301aa18a4322865903c23e1c06983150489035606a803d0e8a57c410f86a922f6014c367812708e21a4406e823b05661784472424587a62fca06ac0530d5201b46ce93f7048a0f2c06a80d2848b01b46ce869b00a61aa47f58d910b4a0bc40938c2d0d4a1c9c3b5875527be0ef415a4127807a1464314812700da3674178872700a6124c3aa8a2b145e06bcbd281e101a619146cb86972f0a062c4ef8269216e0bf40b3c15d0b7624a2093c05300da36741e58126807b339c01e82f0824f602406940c38662611a029cb83018607846c6806d1b3a0bc41de83bb185a339c3a281271b2e09146c881671222243445d88c50f8a06bc6c9872d195e56fc9c683ff0d36163c029424585e21a5c0368d9d14525bbc29c41afaf4a146454380d2824f07840368d9d246260346c991ad1436034c15397f11b31030e6c6806d1b3a1d540618b83024e365c1228d910b4e06bc912424580da36745c1875502ce06be17883bb19ce0ef408b8c2d2f4a364a0b3c06d1b3a4814122411785e21cb41dd8ce7121a1f14bd6858f022e13946cc41279706030c0368d9d1b1a1b143aa82f1077a0eec6168ce72d4e5e941e18d9323ee244445d968e819321cc05040c380da367406983cb0186365c0648d99170601b46ce82f117fe24343e283bb19ce045e3af82f1077a30b408b86011b22364c2ca938c819301b46ce80d307960bc40618d970ed61c9cbc282730b2a36440368d9d05e20f2c39397850b1e0862061c06d1b3a034c1e587551b1a1b1417880c31b2247dc48687c5019219143258d93271a165415a40c980da367406983cb0eaa363436282f1018636448fb890d0f8a03246c980792719032636586a90e825d5c8c594532da25f0a061c2450b5a149401640798b2a2e0a036c06d0cea4c9406982f110e63524a0e8d971de61a5c9c78d99270215ac0f0406d809219d434d938f1b3236442a7941d0d3636346c885a31b2e3bcc27c800d225d01262d6802c807b0eec5c1402d99d22e0a015c1eb03da0084061802b02ce00b4006867501921604ad193670a2a1bac289854b024a00f41b9806d074e2efc5828bb117ba18143938085052100b6093802d0056028c01080c30a26059c2c0850f0dd6115c14e812501d23b8c0d7804900f103a601081a7026e03a4582868b1fc90a763808584826f08a42cc8bec824f030c0b380c9824a0e243c28136805b030cad1846100520492015c021005a5dc4064802b0a1e0a72016c02d018706e4726403d807a308a016c07519d2144c28781330b0a45bc340868708ea11dc01b802d262215e42329333024e0aac06141278b2a164c206869b05f20b1c39883048187143c2898ce90b5a01d4092834f040a049c23080c287830f0415441f1ac5a0afcb7983192f66118c0f844bf879e0d6225ec16b06d112e6188832b06c506f69c181bc83574e0c0d54197a706065a20ad383082912ae9c198a088234e0c20841c9a706072203ed38300f9086e9c1821a857b4e0c15e438da7060e32203d383080d129e9c18b4a894b4e0c666449fa706) (ReplayFast.packedGroup 6 0xf4208835907120f4c092412b80c600f43b58410825304dc051411786aa2e9a014c1ef0166045c27a84f700520fc208bc0b30e0a01b40f7877b0bb101963af806c80c74e3ca0e81290cea149403282a907ae045c05184f900c6153c0728307226104a633a85c907ae045c93983bf283a4e3c1d384170d82028c2d184210a9e1c3206dc6970301027628c900280db027401e80b301b6041c09481a72a0204ac356950d14a601b4961930d1c86286a095c09d01b6041c01e8129034e540407783ab07d104a6b2f822907ce0f1c05185a5025203bc4c986290c960efc7398911118a23ac03c85c88253310c19c89f507560fa4bf5921900d9041eb2f822907ce1d5405980a3007a0f441538055034e1694744835912221ab446292c3077e129c27d90a881b700f41d782a701dd02762ba81071b6100f604e803d172a597c06d8128807b036c04e803d014604ac0ad877f020e04a60948b8e82b702040d3809d02561d7c0f080db170a00f40518a750c524cba095c03d0146027406d8b83004a2e3c0958575020d055e3af84af0f1504ae04e803d1b62028a04ec09d01b700f4100409d81b6027401e80a3170600945c792310255036e01e80a301b62e545c183e3170a00945c7846917221d243518b2510e6069c2d48f7102ad027606d8b9517060f8c5c28025171e11a45c887490d4600f40518b8b0bba02745928873034e16a40abc3f52f820f4204ecb83004a2e3c01e80a3013a04ae18e81ed301a0fc413790d51051027618e81ed013a307c144822309ae4d4c2e940db807a53340514081807a21cc051403d807a2e5433a803d172a036c5c780810065036e06d8b91007a597c5ca40db970a00f45ca83e3170600940728b8f298e069a029c32903c100f61f1803d1722014c5c28ec51705014e01e8b9100a60f8c3d58b83275a23ec8a980db0b4a069c47881e124360f0c6388471245a12cc37c826481b700f45c887490f5e495c36381e107a20d2c0d38033007a2e442a7874907c61c9c49e8939275a16444809379111e47b42e285c30eea113c07a89a304c6492201ec0db007a2e1206dc3e317061a8c06d859100a61b142d387af1222243443c87c517b2282c1ff92c5171500f602984df007a069c29a819a807b014c367803d11f6454c2d2898524ae1b1c0f083d125be2bbc121842d090d00f61f18b8300a6282c01e8b8a81b7014c26f87470ea61d440d381e10aca263a029cb8f01b62e440298129804a00ca06dc03307c6056c26c85910499014e02981e10ea21ae41f1869709be2e0c06d81a70aca1d843c481570c521cbc0ae40db87c6164426c86b90d2e24f449c85a5023204ac0fa8227113e15442a689ed04c26092029c05317161ae41f184df0ebe191c5c193f709b216440d385a50ea627ac0fa405387c61cb402981e111e2036c0d3405387c6014c019401b80360094094803307662c9c37082a90e4e03dc077876b009a08ccbd68903113e062c28492792db22e72119c01b004a04a401983b3164e03dc077858f05c61614340983080371dac33a801b18ce0ad200dc67502521c9cbd688fb109e006c5ca84ab170260241e896c11191087ec048c70803723ec8a98903118a19d43b5827302521ae43a491f7078631c4c04832702b6006a100cc6701450576757932882531b8415e876b0cea129207bc0f702520ebc0f0815d086e2e0c0adc025040223c40ad4201804a319c051859104b1062e28880a282bb00cc33a8024825304a40ae83d7086d05763b58482825303dc1df876b24e6129207bc33904020ce407b813d086e0d6439596a30462280c1e88237043503de317872b0d2e0ebc0c580f7022e028c10f96f111ea23bc44f87c524f204a43cf40f783160ebc49e89390d2e0ce41ac872b086e03dc10096a3047e0b4417b83d1050a057210fc33904030dd410d40f78d2e1e543a5862f0d6e1cac07b418b875e24f449c86970f2a1d2c31786b70e560f0c100843701ef1f4c62b8e5d216e09a44ef818b121e094c2dd80f706f60cec29383a884030f0c1ea8b6d12760f420aec62f2d465bc4642823111ea0bb4462889f0dba25145c2413d827a36ec1f1413d80320f9a057c3950d2e1d2400c876b0dc224cc49a8b790c5e087c0ae90b704360724057813d0be608aa0aec727111e5bc41b987490c5e18340ae86b923e65b9c221860f04aa1a5c1198019040220ac07b82690786049210fc6970d72006449a893304660f4431785df0f2e238448796c713da1f4cbba82f7098a0f0c1cb87d52ed612545b8420186020c0c39387490d7247cc44796e70c1a5bc41dc84fc80c32e3c1d3820100c250fa100cb8f074e03561d780ee80c32dec16d80d5117a018206ac5ad17d20e9c16d820117aa1cb406a4201af4a180428c83d1150e2f720ecd19d280503561d380a326522e82064c4d90d32032404981ad07a210845be8b91004a1af42c883c506560ebc07c80d52d8247aa06ac42110a6215444f89070dca4e34314851917ad03268ce81ac812706b403a8093073e32dc1da80d2812706b4370809301aa19d4064840508160f5c08b83a1179a0f1426881d90022059c2d184f9220d076617b856c8193024c17b83d707da024c0d680d50a222f342ca80750cea07540088167076a1a5c6d484d10b46171c45788ab113e1f1442b938d2df9024e03a81ad196e)))) (q (q (ReplayFast.packedGroup 6 0x11c014829907be00843708d6b03ad00a61ef8021211204b487c812b03be203c950804710224a543fc83cf0051011e0e38fff205643fa014d08901da05fc14c90f9016a411c014800f021e0304023902d0a2e0a32014d0472112488c014813e825b0f7c1e9802121120694076812b03be204494a817f055a42d4a2990cb00a209b41578299101e4a8440983cf00763d041eb83c30216589c191910104ae1be43798063025a292c87d8fff097a05944ff95bb2bd640b4117904708d2007408792990bda0dac630915b07720eac186412b87be008484480ed034a04ac87c814b063e43fc2d985b721fa43ec2878165205a3e641a090468297042c2d690ff0b6e46e487d410787be008484483d307ae02cc0838fbf034a03b40a581db1f320b14911414ba1123efc07681a51e8a3d041e1880f10224a8494a817f05320ab47938eff216a09b41a28f3721f23ffc0a595eb205656ec4ff8911051a124c9f8859b08dd05feaaa80bf20da025c0e28ffe820f0f7c01083cf020e09d418b824904460d62083c3d30166056c08183df1466055c20c82a3020e17ac0b7c16b00b1056e13681ce82af01d40a8c3cf07ae03bc01e8065075e0154252401f803e1b74191413d86a603ba09dc4d10d5e083c475413380220192095d0ff0b724222023cfbf008e43d2091d15d024504a686e805120f243fc85290dd1faa056412a803b031a11aa090d0a306d24b0208fc011021300ac03dcdbb00c900ae03d802b00ea0494074c1b9098101ee0f6816f00f604242308039071e01ec230801128e101ee008807a817700cc1da848480f701ec05d947100424ba406b917305e600ac09483e101d201d4c228021250e047c4d4817b08da3e043fa960681d305bc58380e9024206dc16183c0817707ac05d407b80f60464a78806480f70f84a3887bb004251c4a7892e905e600343df867d0d0e4bcc2c6928702fe01ec0bd412984ee119424c4119871201d205dc38f0175041e2f58465049103562d6887319d1029607a81db10224a5404b82ef099257aa04fcce900c9023e12a9242810f10d400c807c8107008476540658092069a031c04b0146012427781e9034d018602481a7003601545f6404980c601840248bed00ca006c5f4406580ca00a4030806303da4c04343828909190196024806100c604a2024c06100c600f40328229005201241c480d48093028c0248be9051e08a2024c04917c61d7c39b8e7725fa055c02c81eb07e10126114869717021adc04191f311c20ebc0778151024a2f6c1e9862b24f20122041c22901060f441d790a92cd65c6c0774083861660241e983ef176e00c48f78231062501960f6806300c208a4014803d00ca32cc06a406580c601845f48c67011d01860308065057a00f403083e701065bfc1e84083b01200a2032c061010600a403186ad063a01940439837020e0a1452b4087877e149425385c9010e0f42030c0610436020c1c4802900c21d4c0318b6f054e1a8c5bd86b9004a087c8fc8911121a227c3e28c6702a2028c505822a80c3020c01e83af01de0e241e3875300520a9c44480610afe18043af80a30b4a1ecc48687c5013e50945ea409f878e0cac3a985a50f66243c41f9685121a1f14488889f11760ebc07782f50e8a1e6435c809f12822e742ee872d271a09040ca858f0a0e162c0ba88e305060a043e0881910be029485b81f72d19029631986350806232c2fa409f8d7252ec26c85910c5233140fa4061810600f41d780ef054e027c1e887b1121a1f1401e95fb02ea018c030915d055200944d08b9e813f00a4185809f057e56bc62d409f80520c2c8d683d30415020e01e811907a204cc5be95fb0656020c0f6812b00520f243a986c723ee243403184a5075e03bc3e2890f107e244444f827f0f32001c1f88373070e0dbc631813b022a08c41298237046a5a1c5ef82d905b61a5c17f809f09a613142ec82e30b1e142c9c693990149027e4b3896b0c5214645eb872d092218cc120809f11fd04ce04181ed025600a401e811907a20f243a986c723ee018c25283af01de243c44780190e4e0fc41b982470ee6152c0d185d909ae0b6a095c03d02320f441e487530d8e47dc4868063094a0ebc07780830b5a1f14488889f00520bdc18e82db0d2e1eb43148519113e1b1c34b86e90f5a113c1e4883105ba09fc3cc80a5271a12444db849708f22df43f195fa810700a4041803d02320f441e487530d8e47dc4868063094a0ebc077831d0f8a3e7c05282b527190296115801917ad020e0518753007a04641e883c90d8e47dc48687c5121e223c488889f04fe00a403187990256129416d8697027a2df4afd817502b62f5c11280a50266020a0adc49108ce056a052c0a51141056e8b6938c827b1d4c00c854f03461832095c0ef08ba03dc22241198052018cc0483d32d4e0132020c13d084100a601e8029076604ac0204029808200a403184a4808301041d6804102320e9a020c04102b605761d9803c82330464020415b96662c9c08ccc67004900a60148041808200f41d9803d008209f40ad806304520e9c35c811902ea457415e411991c60f9a020c15b0146018c1f48b331246247c59c86b90d2e19043a985a5164e24440d584d9113e04640fa822700821b920adc15b0256018c01e84110766041a095c12b166a0a9c1ac415b80c6) (q (ReplayFast.packedGroup 6 0x27143a2805f002e012412d833d02b2002c01483d701060f4c77f81db101e204440992a110360004424837d07061dac01f8087014e55dc04685ed0c6e070c569965720f6451c808809b1efe273c0fe8493227244b43fb85cb0a761752053c76b1f6e28cc13a90df0c760b6a046c76b06ce55dc2f686372cae4162043ceff038e458404383672aee18dc82c4087a8163eda01fc15903b6205412d803f2492518c028805d038e410a041c3df026a0d4a02fc08305d2002c1ef805f13ee12fa02fc083038e0ba40e280ed01ea005c024825b067a002c0469627010e3f5c7c98fb71f3a0d9c02f408d82b2414c83980c121ad021e041800b2815020e7fb800b07a6589c1e784bf001600a41eb83df138a264c035c4110079017e033837f1001000640d9295067a0ab400080be80930f4c02490ad002e002c1e7805f001601ac77f801702b200a401081c3038e41840538ff11e56430c04d8f7f139e124c25090bf0fee42f429d882880d700a400b8321063e01ac0e181c7023901ae1e78049215a002c00b805fa0820d9c0e44049879e0b941ef89f70462012400b8159001600a41eb83c305ee10d403e875500be02cc035808701a61b1cb99827b23c501ae0ce80f880bf099c11882f7141e28cc1918ff11f5e042c04b82a5217e03444e788f68093002c01483d707be017c1ca804904ce0b9475a89090496021c101806b016603345078a332042492c046810680d710fc07c4049a15a005c0ac800b00520f7c010819906ce41040e181c720c2029c7f88f2b218652a404d8f7f01ce273c0248493094242fc08190bd023a14ec18f882928d9017e0058029002e008404190ad07a60f3c0cc83672082034c11b81c3038e07840538f2b00d6017a041c3df04ce0b9475a8231002e0564005802907ae0f0c0cc89090496080c0419021019a0f3c58c8c0a819b0f7c3af85e31b49020e19f81e317e2306c08781130f621d54474400b879e002a024c81102424a5405f8fae80170c741858317053200a400b83df004203ac0ac811b0092020c01f833d04b603340ed88111026206c424812d042e50641c181f3001617b43b597c70fa210f431b866d21bd048619e8811252a206c0968001283207cc05f97c71f6d0336024811b002e03ac0ac831d062e008407680cd124234dc7c98fcb038a3e7408a8fd50a6600bc09f8f8f100612f44468fd10c423aa2066c30b009207148ae95368107033407a80ed0105033682081c520c2056414c81db18fa203c40890ad0ff24a54170927b2aaa3ebc86182bb0a66186c85e40498242017408d801701d6056414c802907ae0f7c09c9019009200fc19e80cd01e6039c924843d00b204d40954049a08242b47f8836701ce0124009413987ae0c2c18b802907be3ad4095412d867a096c108412b807a019407783af25ee1292090c02907be0d4c0a8411b802e03ac18d831700520f7c0e181c7023a0cf409e801700520c5c18d80eb07ae0c2c0e181c7023a0cf401f83df063a046c80c805d02b200840af9515007214942b1843d10525f3c92480e724963fdc807900b0576052422d85b70c0640441a48e3f1ae504760ac8ff120c2029c861809b1efe057c4e784a1007242fc22a90bc8237071c0e18eb50236017c053411b867a03ba075c02120fe046c00b833d06360c2c18b829900520f7c01081c3038e417c7f490a5024242044c19419203a2064411815f2a2a4a8444680390a4a12a42b180eb087a5f3c84f909d2c4204748534121af8e092c0f98c97203a057ca8a82c10071046e00b802120fe0cf4185831700520f7c08d90af1d6a03ba08dc017004240fc0a7907f04b60cf414c802906fa211442387f91036084400a80490281041e7f88d7b1f5d03361be8845108e1fe440d821128320054526904281830d9c3e58066814f41847f894832041020e7d78161217d00a6010802900ea012c1ef895f07a6056c0fc4029804200a4037c5ad0f2633a2014c02100525e2c1af40298052071400b83df00420f4c03a80d7038627dc0378fab02ee4b0409083172d5d01be03a833901ae012c010850f033e58c47b5981d0c4200ec0d2857d207e42648408449039900a6025801707ae0f7c01092911f56143c014810b0386150c22a850280533eac287981d079e143c2c7817507a601d40e193c9283e25c45e682a308fe117c9db876f041217fa00bc3df0042422400b8881119e063c0d2906d1f7e07140e196310a1e488c79a90f90bb23f0406690fa802f0f7c010908900523efc08183cf002e07140e18fff21fe488c82380e703b6203c3fc806f21ee0124a8e8f5b001e40b417789cf092643e4032808310522c541bc408380ae1584053406f81ce076c40787f9094214cc177800f2a39005e1ef8021211241b400b9047038e3ffc87f80e70136020c06082ef28523e643f3811b2a2a217448b852521ee01bc28990f48183124c25095e721ed020e1ef8021211243fc87d8047905216dc051401787be0084844814d027241b408383d3079e00a47df90ff03965efc00b8047101e1fe493d85250a6643dc25884b7096a43e458185b900c628cc0419172808f0f7c0148fbf004242240ef81870b6643e487e8b150839005e87f9089029a43ec74c85b70a5a005a014c3df0042422407680b507a604ac09681df21f2203c40892a1252a05fc15690b504da) (ReplayFast.packedGroup 6 0x3c1b1401381aa0e9a007c00f308a01d41d3400f86da1d6c188800f069a06f41e38b0500260fdc2d283a7002a0d6c8ae847102ea04441ab80df0dba17e40588ed11461005617c859300ea1694acb86c5066a11a44428911019e21e4441924f2646128c1668309081e18043af835d0d3e5d94244848f06ae27d41ff80b507ba0bd419883fd006e097cafe40138d1a0e9a007c3d724e60c2433a835b06da0f5c188800f265a0d5a007c6c10eb613fc11b88c70f92210c6e0400580020492001c00100060c74a65835880070004c22831d009602cc032803d29ea1042000c00100062924136802907ae0f7c1e182f7079e001418d831d00ca05140868059001e089416d84a501b6018441790b70c520214214964e801f000c000800507be00a41e78065028a09b418d810d07ae00f4246821b00321112002c3df07ae00a41e7803d00ca4bdc2084003803a000400282b7063a0c2c14c8021002e3034136802907ae0f7c011822d000600fc7d28fe90076025c27480bf09261f743f887fd1d66050c80e8525001e429c009909b091659d41fd8aaa802711940b7400f809e098c4e38c21213a12f484f4003809e0adc14c9283101e1fe43eb800f1efa01140098a4d28fa000c00a84930072149412a823d24921824209843d08723f2a022c3670071003e4089295101e1fe405f800f012e2934a2980f2804700740008005056e0c2c1368029002e00840e2802300d2011407689211f3a514c7db836700ce09443fc8f8f101e12f431081de808b000400282b70042008c8268069038a007415882b906360c2c00b8c0d04da00a41ef803f20be42741288115095a40741c080e1097a02b499e882902a5008e0e2801d0002001415b830b053200a400b83df0042008c01f8fa520be0454aaa92851499008e0118f9d18fa00e6a298fb680474a0c4089295101e1fe405f9557001e29341b3945320d100760008005056e0a640108017181a00a481f8f9301da076c4089295017e555c04b903d038a3f7a002c017003a008c821825500a2008481f80051f2603b401d83d3181a0004136802903b611ac4088813087a4a543f780391fbe025c17795eb0926131c829810b2c4e4164a5a948708964154827945d209500e681f81c51e6e40f482b897f202605ac023905480470f4ca298000803b0f4c0009453002e008c12a826300d200741e98005000200a486f8fb72c4e435c01c8ff52506025c40892952b862c348694039802e008c12a83d304c6437cb1390d700e20074002800104da0f7c01080fd038a0c8c37b86f114960f3c09485b900c5008e00e80050042005c606800107be00e496591c51976008c1b38fb701da00ec7908f1d009e0004136802907be0084941846b101e204421e92a1252a01147fa809713fe56ecaf580bf23961b2423482a50cf61f243d44045826a3cda01cc01d07a600140108017181a0004136802900723c9c77f83231e6e038c08580492506204c424804506f901260278c0d06ce514c7db90d71fea00ec052907d2106434c2fd90de8073007402783d3000a008400b8c0d000209b4014832100460d9ca298fb7007603b4941846b102210f43f780391d6640940b590d9089a114486b962721bd008e00e80050042005c6068029004608b4022837d10925182022c339079e01f2011c0010052005c0e2802306fa0ce4b2c949900f9008e42288490ff2204c02291d11f3900761e980050042005c606800104da0f7c01f801d01fa0714191905f022a008c1e78a4d00fa08e4400402384aa01248e29080803b00840008017003a0954a299080803b00847d2803b045a007484e8fe9012e013c0008029002e094480e8023214e015c2268447213e144c84c405780761f34abd92950672570c79690988047008484e8fa51fd208b401d8029002e0f7c314844f138e47743ee933d2bd6143c92d401d809e00041368029002e0f7c010810b2c4e0c8c853826304a2407402b909f267a11448ee4005802e00a41ef805f000a0b2c17282e900d603cc0108c0d01a20254a84400580be0004014801707be056ca058083003a514c079816d01ce02cc010802306ce435c941881110261fbc759902500ae176486c85c1000a2f341bb8170804701740108c0d20860954043802300ae404cb1c833f0bca40f2043d05329921aa42f686e103ca41f4409904b10da17ec82c86fd089e1b3c31f91db0c150076000815b2816020c02f8017005200747ef80e702da5324717904304aa021c0469242810f00840118057202658e419f9115292d0076000805f0052005c041963902b605b47fb8a3d010e007402b9016810f056c0108087011b0ce456d40879fee532451e8e2f20d2296c04740838206031cc42405f8042005c606800107be40fc01f806b02b6502c02f8fe92c72417c08a8a4d1002213404192cb238a0ce4840825506f9020e00b8a4d0ffe00041ef802100920e0499e85fb2c4e426450c909c80d70f340e4405f80420004014801707be056c02b901d2912043c573804984c6095485390810c8a38ba01fca49215d002e1ca8410800300fc1ef802100020a8c19797c7001642bc0e1824e80170f7c01f82a3065a002c0e4403f802e0084000907f067a00a407740018052005c024833d01de002c01483d707be0a8c1968001016601aa000c02107be0a8c19797c7065a))) (q (ReplayFast.packedGroup 6 0xfe0048727004a01b43d5925304e500ee9948b268013009402d8025001201b405980ef0076163c01f862900922f6c6e98085167100fe012806d0027004c0c283cf0749002601d859b0146002409b8bc4801300ec01f80cd007a010400483b304290026314802500061464c3b876729fe0114031808306620144217800900d101065f6803f019a2e043a7803b0b36028c5d393ad1202223c481887911761a8c393858f004a000c3b98373008208549db8bdb30320824027962d016a3a2c8cb8bb68083057401fcbed0076166c0518ba7275a24044478903118a21e4351858f004a467459c8041009a2f6c01f8b81009660cc5f1871d01dd01366e980ef065a28743a385f2808300ec2cd80a317da46745d393ad120621e4351858f0c5200fcc3b88cd093500fe012803f26660ffc5ec915f176d00ee020817d008245bc5db8873014600945f687270b0e16145d386810d1e1a1c1aa86a3264e1324481890110f2223cb0a83ff002200ec2a5818505c60334197809f29fe2f6c0bc8be280774e4401d960a8083249c032402580f60094026822900aa0102026d321014d009602a804d004a19cc030402590e6028ca788bed022e2e9c01284d924e223c45f1404d8f5636ec066803d009a23c401180af00b22df204bc0c7040e413c2969126802b483406a8185002901763148519088101660668cd9032e2ffc48888c500b20ed45ef821507a23e1c314809c80b3065c0698c3b03c259acb7e8f8680771944348403981a2033a00dc0430006017400280590142025c2ec400187c2000401c8675079e0f4c0ab8389099e00a4109803b020a0afc1a7835f003609cc06480a28077081422d84610e8a051cb658520807300e401d83cf040a0332070c00307d9036e03684a481b316345628f8080db01b403240cd80ea055401e83af019a01d40328155007a0ebc07b8055084103360328673094a01b63b0806c80530f3c1e9800107ae00a4066806101aa331c00340cd879e0364066845e81b30f3c1e980010786001c0d687d3121a1f140688d0f08be163c10c801481a306b424082fb033200641694029879e0f4c00083d7078600a400381ad09561f4c48687c501a200640cc82fb07661202068c0d3007a0bec16985951a1d00a61c485ad079e0f4c00083d707861d14003950100ca00140dc81e7021200c40df81eb005212ac0e493cd0f2217aca0889c517fe297c31482210412244445a839b11761694091968d0719033e19b82fb072103361e7855903520052063c40f1cd651cc1034067846246b446d862900cd007e370801e801f07c4007406d80da003a03cc079001d03167cf800e8183064c00740b18dc202c205fc271001d0136370804c81670a9c00740a78dc20af200ec01d001d029691b800e8143135c0074017802e003a001c003001d027e479800e81370d8400740998dc2172a04bd143001d02560c4800e811f5a9c007408d8dc20d1a043c6e10a5102160ff800e810757dc00740818dc2402203ecc37001d01de99b800e80e71b84b12407187f2003a035c0d9001d004e009800e80d30d0c0074067abe2003a031c64d001d017e370985680bb48c4007405ba83a003a02cc319001d015e529800e80a358f4007404f91a6003a025c645001d012632a800e808f192c00740458d96003a021c6ad001d00fe354800e807713cc007403989da003a01bc7270e5e03e2016d845008500a61f081090f19009e03b81328013166c004401d94b20aca00bc00300e5004e0019874801f00ec00980d7002600dc007802d0071003e01f8901111e00dc00b800f00522c143938013003a3aac02280490b22039402380271bba012c8ae40278026009c007403f806e005c0078b05002600749d6803e8097153c2d28cc906ca0c3a024c017160a026400e4047802e2c1400e8e250032369a022c037002600b633a8065001e00740238045076a00b2023c00f00260ed46d94045802e003c58280e5076a369a014c00f188a011465b8028808b003c3518013003a00fe013802c8077483c2d68013013d00e600b8b05002600746d980191c6d005e00b8037b08a00a603a81d9001d009e1da8064802f1174009801d001e4e3c032817b01420ed42ca8b0f1b66377400b8dc90d3a1cb49c6941311f611b48a99809240a369a00bc1af0c020782009c01d0ce636ec00b88731b76003c4e68873005236ec33980110026003c5828727017605ec1da86a3161e3774a0983c3279611b2009cdbb10e6004c0b9874500221d842b2891904ba1e2414f8459018a13e4078802700b611b2014c00f0b2a37ea00ecdbb001e00745bd40238e8a0044a9082d7148a0cbc2ae401d876a355200bc05505b5001600283f0802b07b43c980648027003c03a8155075e0202007c3a70026003c03a874506c600541a6984508a612743aa831109722c140dd873d02ea0cbc8b5835705ae0d6c36287b7121a214479182cd00220e2496b4015801e1d1400994f10eca4c9432e8a9f062212e450a8357086605d40c1832f23d6214c46280150da62ba200ac35706c6003c18491e5046e0644867840f2fbd004e1d38b0f001e004c992835704fe19d41ad86c90eca0e5403a84db02ea0d8c21988c910a620c44629381061208dc0c884a105bd004e5878395001e0d3400983f70b4e0d6c1d38075037a2c142b2829e801f) (q (ReplayFast.packedGroup 6 0x714000400d80160384002c00b019a0044015800d03da0012006c38900190016005805b0022042400381b9019a00b40488007036e00440da81d5004600140058499012a007404b81670d36009462e871506e100162ca859309090006037800b03a2008c0018007000a22fc15f8fab007a07242878001080e08343104007801e002c0038043231a01f4b588100800f03548c680752786001c005800f002200ac009941100b64dd40e4915d080d004e0078075000e00c40f5928b07c203a2007c3b7000f48342c3800b00ea143c0098169069e00541f2984b02320e1402d83e1006207ac0088095001e001c04b928b2636127c0d984aa802b01d4009984b0712008c01e80750026002c001834f0b1a519cac0895e8027002c00281eb0006457405f400d80e21e42005c015001a0f5c005400d801600cc006801f0042001c9958092801b002c33a80270066002ca7880230036004c9398019001a168c3398028801b00cc00594f1004619cc006913f0a9e00a61f5800b0ce649cc1c5801f03d600849438131057e109c8d68a028033002ca7880cd0066017401184310ce610ac2d1813a8027002ca7880190016004c9398399060a1a642b5932d0725006e019800b29e2008c2ca83b50036352c939867303c20ccc6cf401b8036002a013c00b29e219d401b8027003749cc00d40278066002ca788023003e009c33a8037005253c4008927307d607842d1862f027500a600594f103920ec40ba8033004600dc93982cf05d618bcbc7985f05ce5cec16a4027801653c40198023003e49cc33a8011006e003400d802707620b542a7805f05d5009e0f083eb082e168c2a7812f2249006e019800b29e2008c2ca83b500a5002e00f800b003606dc04080272ee202c401081b0804f002c01380810036061406b8033003e568c0db81b9036a1314010800700e60b2404680b10122332c04b86d50072024c34d824b0b2a49c44618cbc804f004400f401b804e002e03a8033003e002c01080110062006c01481d322ba00d4056802f01f500d6005858c805f163417a87690186527414b401b803e008406c800b803e047c00f800b002202aa005c01b003e06e40058bf68037007c0db81b9036a01d40198023007e00ec0108011000e2fdc00d9053200e44dc898802f206a0ce40928ebf069e42fa00dc00709a200d422c801a807f047c00f4035812e00d201dc01f037201d4016c1eb0529007e0ee801f0066008c01f802d12e200f401d91aa805b007c013c0810b19007e06687450066008c01f858f003e07040e28027008a25c414d84c52c62021c07f80410c42150c04b80b919b2049401686971a1e081435c890308b6227c34d85210dd202f445f82f7057e267a013c01f01be01140198023059225c200fc047007e00cc011804512e2009cb188583019a070ca8a809902c614fc2618125070a22fc1f694df003d011e022803f0066008c4b881d10132000400240278066008c0228026805f14b40174045807e143c1af803f0a1e00cc01d9631213a068481a40418cea02a201fc075006600fc02080230156159c2b181fa80833eac4f38126807f428c7d58075024e00cc011919d2c7200a41f6403589760092019c033006a008403a81b901b200a201ac119024900ce08c8004804f184c4b840238e8600d43a18bcd08f6543c1da8033179a1c9c05580cd1a9e26d406989a711f6454c481889f110621e448080231b42009c05b867e804f2f3405580270e4e00cc4d38901120621e447d9153019a353c4da80d307a6008c6d0803f08d2231435187430e8a000c022949d04d6010401d9195186501166a7879703c25b9453382791ae2019c052403f81a603346a7888f006628ec51f87490b0a1a0423b82f52f3a032c3b38c330cfe02f48ca80031f463ee426384cd13462e3201ecb1f12e100ee08f8dbb0076143c01e80cd22ba4a1c12797bf043a0bca01ec0090f6a00ee287803b05e64a1c1af8008807736ec066850b0306160c01d80130ac611cc0668009098a001405d8205070a1364264806b000600dc9cc80768077004c08f80090a1e142c5e6854b0b1e01d406b8dbb1abe11ec351803b0b1a060c239841b007a374401f86290c5a026c6b8403f979a31e423d403d88f60ed40f0403b801201d42c182f50f6a14f4c104037801210ec1de83b1084900b66dc8d6f078a330a012cd9f076a108a00dc7df1b1100661d183b51a95004e33a874300b61364268830529e201fc1da80088017008491783c300160cb49de91cd0526612406e802c801701d4004c00b001200946dd80da8017009402d4009801601948ce800900362caa004c00b00ca0094001919d001200540518013130a481436383d1276a0f6407783b91651004e009801900160194c2280368033002c032801900370ee4c2280ee80330054051890d0f8a4ca40058065233a2c9a009c0150146002c032802501660214077872f002624343e283b90075004e012800b00ca002400a80a3003216944c29257240a1b1c1e88079175e011c0094019804a002c03280b301de02141dc8b2a801736ec00487ab004a01b401e800b019a00f4012806d0022000c004804300364e1c05182e30b1e010402280c50092006401f8b78809300245ef941517ad011601283c3011e31ba020c745008a1d9c9ed84db05ea0cc40c1805715d1) (ReplayFast.packedGroup 1 0x240ee800700025a6cb18800b0006010c0668005002e5124044808b018a0302000c00506be00340058005019a005c003805b0386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40861 : (runProg 6 (evenMask 217) (s40861,get4 s40861 0) p40861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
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
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h102 h106 h109 h111 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s40861 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R (R Z7008 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4313 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,Z5069,Z1718,Z1718⟩,⟨Z2608,(R Z5696 u102 102),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z165 68),Z3683,(R (R Z7422 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),Z4520,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z5202,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z5994,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3876,(R (R Z7732 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1195,Z4705,Z1195,Z1195⟩,⟨Z2081,(R Z5357 u102 102),Z2081,Z2081⟩,⟨Z2908,Z6378,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z639 79),Z4124,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1419 u32 32),(R (R Z4812 u78 78) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,(R Z5502 u91 91),Z2293,Z2293⟩,⟨Z3092,Z6733,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7094 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z901,(R Z4362 u91 91),Z901,Z901⟩,⟨Z1792,(R Z5093 u91 91),Z1792,Z1792⟩,⟨Z2661,Z5746,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3746,(R Z7483 u111 111),(R u65 Z202 65)⟩,⟨(R u30 Z1081 30),Z4548,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1995,Z5229,Z1995,Z1995⟩,⟨(R u53 Z2760 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3978 u78 78),(R Z7820 u111 111),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R Z4752 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5388,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u121 Z2943 121),(R (R Z6447 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4169,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4845 u78 78) u102 102),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u106 Z2386 106),Z5535,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6787,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,(R (R Z7214 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,Z4396,Z950,Z950⟩,⟨(R u4 Z1825 4),(R Z5129 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z5841,Z2690,Z2690⟩⟩,⟨⟨Z250,Z3786,(R (R Z7563 u64 64) u128 128),Z250⟩,⟨(R Z1124 u94 94),Z4649,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2028 u111 111),Z5283,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2818 53),Z6190,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z517,(R (R Z4001 u78 78) u102 102),(R (R Z7848 u64 64) u128 128),Z517⟩,⟨Z1302,(R (R Z4772 u78 78) u102 102),Z1302,Z1302⟩,⟨(R (R Z2236 u105 105) u111 111),Z5414,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6529 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4200,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u30 Z1526 30) u32 32),(R Z4873 u78 78),(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,⟨Z2472,Z5569,Z2472,Z2472⟩,⟨Z3317,Z6852,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3633,(R (R Z7319 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z4420,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z5180,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,Z5864,Z2710,Z2710⟩⟩,⟨⟨Z330,Z3828,(R (R Z7642 u64 64) u128 128),Z330⟩,⟨Z1156,Z4674,Z1156,Z1156⟩,⟨Z2050,(R Z5323 u91 91),Z2050,Z2050⟩,⟨Z2859,Z6306,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R Z4032 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1343,(R Z4793 u78 78),Z1343,Z1343⟩,⟨(R u106 Z2269 106),(R (R Z5452 u91 91) u102 102),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),(R (R Z6670 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4258,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),(R Z4896 u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5585,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z6919,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R Z7028 u111 111),(R u1 Z9 1)⟩,⟨Z864,(R (R Z4322 u91 91) u102 102),Z864,Z864⟩,⟨(R u106 Z1746 106),(R Z5073 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,(R Z5704 u102 102),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z169 68),Z3690,(R (R Z7443 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z4529,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1945,Z5207,Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z6018 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R (R Z7786 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R Z1208 u32 32),Z4714,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z5361 u102 102),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u57 Z2914 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4134,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1433 96),(R Z4819 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5507 u91 91),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3099 u128 128),Z6742,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R (R Z7117 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z913,(R Z4368 u91 91),Z913,Z913⟩,⟨Z1799,(R Z5100 u91 91),Z1799,Z1799⟩,⟨Z2666,Z5752,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3758,Z7492,(R u65 Z212 65)⟩,⟨Z1088,Z4594,Z1088,Z1088⟩,⟨Z2002,Z5233,Z2002,Z2002⟩,⟨(R u117 Z2780 117),Z6118,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z440,(R Z3982 u78 78),(R (R Z7829 u64 64) u128 128),Z440⟩,⟨(R u57 Z1242 57),(R Z4757 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2193,Z5402,Z2193,Z2193⟩,⟨(R u57 Z2948 57),Z6478,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u30 Z668 30),Z4178,(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R Z1499 u125 125),(R Z4850 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2418,Z5539,Z2418,Z2418⟩,⟨(R (R Z3209 u94 94) u125 125),Z6798,(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,(R (R Z7264 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),Z4403,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z5139,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2695,Z5846,Z2695,Z2695⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3795,(R (R Z7577 u64 64) u128 128),(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1128 u94 94),Z4654,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2032,Z5300,Z2032,Z2032⟩,⟨(R u53 Z2822 53),(R Z6222 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4008 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1316,(R Z4778 u78 78),Z1316,Z1316⟩,⟨(R (R Z2241 u105 105) u111 111),(R (R Z5419 u91 91) u102 102),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R u57 Z3000 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4220,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1568,(R Z4884 u78 78),Z1568,Z1568⟩,⟨Z2491,Z5573,Z2491,Z2491⟩,⟨Z3339,(R (R Z6862 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R (R Z7331 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R Z4485 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z5185,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z5868,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z340 4),Z3837,(R (R Z7677 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1163,Z4682,Z1163,Z1163⟩,⟨Z2056,Z5329,Z2056,Z2056⟩,⟨(R Z2883 u64 64),Z6325,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4038 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,(R Z4797 u78 78),Z1358,Z1358⟩,⟨Z2273,(R Z5477 u91 91),Z2273,Z2273⟩,⟨(R Z3050 u91 91),(R (R Z6686 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z791 79),Z4271,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z4900 u78 78),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5661 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R (R Z6945 u64 64) u128 128),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R (R Z7036 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z885,(R Z4342 u91 91),Z885,Z885⟩,⟨Z1770,Z5079,Z1770,Z1770⟩,⟨Z2639,Z5723,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z173 68),Z3719,Z7457,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z4534,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1950,(R Z5216 u91 91),Z1950,Z1950⟩,⟨(R (R u117 Z2752 117) u125 125),Z6030,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z3884,(R (R Z7796 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1215,Z4722,Z1215,Z1215⟩,⟨(R u106 Z2176 106),Z5368,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),Z6418,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨(R u96 Z1439 96),(R Z4823 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2362,(R Z5525 u102 102),Z2362,Z2362⟩,⟨(R Z3103 u128 128),Z6750,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R Z7151 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z917,(R Z4376 u102 102),Z917,Z917⟩,⟨Z1808,Z5106,Z1808,Z1808⟩,⟨Z2677,Z5804,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z219 65),Z3762,(R (R Z7511 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1103,Z4604,Z1103,Z1103⟩,⟨Z2010,(R Z5252 u102 102),Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z6146,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3988 u78 78),(R (R Z7836 u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R u121 Z1271 121),(R Z4763 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5406,Z2198,Z2198⟩,⟨(R u57 Z2955 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u30 Z672 30),Z4186,(R u30 Z672 30),(R u30 Z672 30)⟩,⟨(R u30 Z1508 30),(R Z4855 u78 78),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2456,Z5554,Z2456,Z2456⟩,⟨(R Z3233 u64 64),Z6806,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R Z7280 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5162,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2700,Z5852,Z2700,Z2700⟩⟩,⟨⟨(R Z302 u15 15),Z3803,(R (R Z7604 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨Z2038,Z5306,Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z6250,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4016 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1329,(R Z4782 u78 78),Z1329,Z1329⟩,⟨Z2249,(R Z5425 u91 91),Z2249,Z2249⟩,⟨(R u57 Z3010 57),(R Z6642 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4238,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u96 Z1583 96),(R Z4888 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5577,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3353,(R (R Z6877 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3649,(R (R Z7369 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4494 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5190,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2724 53),Z5954,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,(R (R Z7687 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1179,Z4692,Z1179,Z1179⟩,⟨Z2065,Z5335,Z2065,Z2065⟩,⟨Z2892,(R Z6338 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z592 68),(R Z4042 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R (R Z4802 u78 78) u91 91),Z1367,Z1367⟩,⟨Z2278,(R Z5488 u91 91),Z2278,Z2278⟩,⟨(R Z3073 u64 64),(R (R (R Z6705 u64 64) u111 111) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4291,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5057,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2581,(R Z5676 u102 102),Z2581,Z2581⟩,⟨Z3415,(R (R Z6958 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7076,(R u1 Z18 1)⟩,⟨Z892,(R Z4350 u91 91),Z892,Z892⟩,⟨Z1787,Z5086,Z1787,Z1787⟩,⟨Z2649,Z5737,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R (R Z7467 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1076,Z4542,Z1076,Z1076⟩,⟨Z1982,(R Z5223 u102 102),Z1982,Z1982⟩,⟨(R u53 Z2756 53),Z6054,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3959,(R (R Z7811 u64 64) u128 128),(R u1 Z405 1)⟩,⟨Z1221,Z4728,Z1221,Z1221⟩,⟨(R u106 Z2182 106),Z5372,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2932 121),Z6430,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4162,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1450 30),(R (R Z4840 u78 78) u102 102),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z5529 u102 102),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6773,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R (R Z7172 u64 64) u128 128),Z35⟩,⟨Z938,Z4388,Z938,Z938⟩,⟨Z1816,Z5111,Z1816,Z1816⟩,⟨Z2681,Z5814,Z2681,Z2681⟩⟩,⟨⟨Z243,Z3778,(R (R Z7538 u64 64) u128 128),Z243⟩,⟨Z1115,Z4614,Z1115,Z1115⟩,⟨(R Z2024 u111 111),Z5266,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,(R Z3993 u78 78),(R (R Z7842 u64 64) u128 128),Z493⟩,⟨Z1288,(R Z4767 u78 78),Z1288,Z1288⟩,⟨Z2215,Z5410,Z2215,Z2215⟩,⟨(R u121 Z2976 121),Z6509,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4196 u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u30 Z1518 30),(R Z4869 u78 78),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2463,Z5558,Z2463,Z2463⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z6825,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3601,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z4414,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5176,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z5859,Z2705,Z2705⟩⟩,⟨⟨(R u79 Z316 79),Z3809,(R (R Z7626 u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨Z2044,Z5311,Z2044,Z2044⟩,⟨(R u117 Z2846 117),Z6286,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4024 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R Z4787 u78 78) u102 102),Z1338,Z1338⟩,⟨(R Z2265 u42 42),(R Z5429 u91 91),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3014 57),Z6654,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z773,Z4248,Z773,Z773⟩,⟨(R u79 Z1593 79),(R Z4892 u78 78),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5581,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3372,Z6899,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1023,(R Z4506 u102 102),Z1023,Z1023⟩,⟨Z1926,Z5194,Z1926,Z1926⟩,⟨(R u53 Z2735 53),Z5970,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,(R (R Z7722 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1185,Z4699,Z1185,Z1185⟩,⟨(R Z2077 u102 102),Z5339,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2901,Z6358,Z2901,Z2901⟩⟩,⟨⟨(R Z620 u15 15),(R Z4046 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1404,(R (R Z4808 u78 78) u91 91),Z1404,Z1404⟩,⟨(R u106 Z2282 106),(R Z5497 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3077 u64 64),Z6717,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z833,Z4302,Z833,Z833⟩,⟨(R u65 Z1689 65),Z5064,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2601,(R Z5687 u102 102),Z2601,Z2601⟩,⟨Z3422,(R Z6979 u111 111),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R Z7015 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4314 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z5070,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,(R Z5698 u102 102),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z166 68),Z3684,Z7428,(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z4525,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,Z5204,Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6002,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,(R (R Z7781 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1198,Z4708,Z1198,Z1198⟩,⟨(R Z2082 u102 102),(R Z5358 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2909 u128 128),Z6379,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4126,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R Z1420 u32 32),(R (R Z4814 u78 78) u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2330 109),(R Z5504 u91 91),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3093,Z6734,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3496,Z7098,(R u65 Z24 65)⟩,⟨Z903,(R Z4363 u91 91),Z903,Z903⟩,⟨Z1793,(R Z5095 u91 91),Z1793,Z1793⟩,⟨Z2662,Z5748,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z206 65),Z3753,(R (R Z7485 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1082,Z4550,Z1082,Z1082⟩,⟨Z1998,Z5230,Z1998,Z1998⟩,⟨(R u53 Z2761 53),Z6106,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3979 u78 78),(R (R Z7822 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1231,(R (R Z4753 u78 78) u91 91),Z1231,Z1231⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5399,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6466,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z665,Z4170,Z665,Z665⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4846 u78 78) u102 102),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2406,Z5536,Z2406,Z2406⟩,⟨(R (R (R Z3206 u94 94) u125 125) u128 128),Z6789,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,(R (R Z7226 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z4398,Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5131 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2692,Z5842,Z2692,Z2692⟩⟩,⟨⟨Z251,Z3787,(R (R (R Z7565 u64 64) u111 111) u128 128),Z251⟩,⟨Z1125,Z4650,Z1125,Z1125⟩,⟨(R Z2029 u111 111),Z5284,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2819 53),Z6206,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4002 u78 78) u102 102),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z518 u15 15)⟩,⟨(R u30 Z1305 30),(R Z4773 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2237 u105 105) u111 111),Z5415,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u121 Z2981 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4206 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,(R Z4874 u78 78),Z1553,Z1553⟩,⟨(R Z2475 u64 64),Z5570,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3319,(R Z6853 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3635,Z7320,(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z4470 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5181,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z5865,Z2713,Z2713⟩⟩,⟨⟨Z334,Z3829,(R (R Z7659 u64 64) u128 128),Z334⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨Z2052,(R Z5325 u91 91),Z2052,Z2052⟩,⟨Z2878,Z6314,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),(R Z4034 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R Z4794 u78 78),Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R Z5457 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3036 121),Z6674,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4266 u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1640 96),(R Z4897 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5586,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R (R Z6931 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R (R Z7030 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z877,(R Z4326 u91 91),Z877,Z877⟩,⟨(R u106 Z1752 106),Z5074,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2623,(R Z5705 u102 102),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z170 68),Z3691,Z7453,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z4530,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1946,(R Z5208 u91 91),Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6022,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7788 u111 111),(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),Z4716,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2173 106),(R Z5362 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2916 57),Z6402,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z653,Z4136,Z653,Z653⟩,⟨Z1435,(R Z4820 u78 78),Z1435,Z1435⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z5508 u91 91),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R Z3100 u128 128),Z6744,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7122,(R u65 Z28 65)⟩,⟨Z914,(R Z4373 u102 102),Z914,Z914⟩,⟨Z1802,(R Z5101 u91 91),Z1802,Z1802⟩,⟨Z2667,Z5798,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3759,Z7494,(R u65 Z213 65)⟩,⟨(R u30 Z1090 30),Z4596,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2004,Z5234,Z2004,Z2004⟩,⟨(R u117 Z2781 117),Z6122,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z461,(R Z3983 u78 78),(R (R (R Z7831 u64 64) u111 111) u128 128),Z461⟩,⟨(R u57 Z1248 57),(R Z4759 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z5403,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R Z6482 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u30 Z669 30),Z4181,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u30 Z1505 30),(R Z4852 u78 78),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5540,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3211,Z6799,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z7271 u64 64) u128 128),Z88⟩,⟨(R Z968 u91 91),Z4404,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),Z5141,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2697,Z5848,Z2697,Z2697⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3797,(R (R Z7587 u64 64) u128 128),(R (R Z279 u78 78) u102 102)⟩,⟨Z1129,Z4656,Z1129,Z1129⟩,⟨Z2033,Z5301,Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z6226,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4013 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R Z4779 u78 78),Z1317,Z1317⟩,⟨Z2242,(R Z5420 u91 91),Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4226,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1571,(R Z4885 u78 78),Z1571,Z1571⟩,⟨Z2493,Z5574,Z2493,Z2493⟩,⟨Z3341,(R (R Z6868 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R (R Z7342 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z4486 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),Z5186,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2717,Z5869,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R (R Z7681 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1176,Z4683,Z1176,Z1176⟩,⟨Z2061,Z5331,Z2061,Z2061⟩,⟨(R Z2884 u64 64),Z6326,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4039 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1361,(R Z4798 u78 78),Z1361,Z1361⟩,⟨Z2274,(R Z5478 u91 91),Z2274,Z2274⟩,⟨Z3052,Z6694,Z3052,Z3052⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4278,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z4901 u78 78),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5662 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,Z6946,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R (R Z7052 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z887,(R Z4344 u91 91),Z887,Z887⟩,⟨Z1773,Z5081,Z1773,Z1773⟩,⟨Z2645,Z5732,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z174 68),Z3721,(R Z7458 u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),Z4536,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,(R Z5219 u91 91),Z1977,Z1977⟩,⟨Z2753,Z6038,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z395 1),Z3885,(R (R Z7802 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u96 Z1216 96),Z4724,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),Z5369,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2927 57),Z6422,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z657,Z4154,Z657,Z657⟩,⟨(R Z1444 u91 91),(R Z4824 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2363,(R Z5526 u102 102),Z2363,Z2363⟩,⟨(R Z3104 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R (R Z7157 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z924,Z4378,Z924,Z924⟩,⟨Z1813,Z5108,Z1813,Z1813⟩,⟨Z2678,Z5809,Z2678,Z2678⟩⟩,⟨⟨Z225,Z3763,Z7516,Z225⟩,⟨Z1105,Z4606,Z1105,Z1105⟩,⟨Z2013,(R Z5253 u102 102),Z2013,Z2013⟩,⟨(R u117 Z2788 117),Z6150,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z3989 u78 78) u91 91),(R Z7837 u111 111),(R u106 Z476 106)⟩,⟨(R u121 Z1279 121),(R Z4764 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5407,Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R (R Z6491 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z674,Z4188,Z674,Z674⟩,⟨(R u30 Z1509 30),(R Z4856 u78 78),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2458,Z5555,Z2458,Z2458⟩,⟨(R Z3234 u64 64),Z6809,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z4411,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5163,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2701,Z5855,Z2701,Z2701⟩⟩,⟨⟨(R Z303 u15 15),Z3805,(R (R Z7611 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1135,Z4663,Z1135,Z1135⟩,⟨Z2040,Z5308,Z2040,Z2040⟩,⟨(R u117 Z2843 117),Z6266,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4021 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1335 u94 94),(R Z4783 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2259,(R Z5426 u91 91),Z2259,Z2259⟩,⟨(R u57 Z3011 57),Z6646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4243,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z4889 u78 78),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2502 u111 111),Z5578,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3355,(R (R Z6880 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3651,(R (R Z7387 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4498 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1913 117),Z5191,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z5958,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R (R Z7704 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1180,Z4693,Z1180,Z1180⟩,⟨Z2066,Z5336,Z2066,Z2066⟩,⟨Z2895,Z6342,Z2895,Z2895⟩⟩,⟨⟨Z595,(R Z4043 u78 78),Z595,Z595⟩,⟨Z1394,(R (R Z4804 u78 78) u91 91),Z1394,Z1394⟩,⟨(R u106 Z2279 106),(R Z5490 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3074 u64 64),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z811,Z4293,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5058 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5677 u102 102),Z2582,Z2582⟩,⟨Z3417,(R Z6968 u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,Z7078,(R u65 Z20 65)⟩,⟨Z895,(R Z4354 u91 91),Z895,Z895⟩,⟨Z1788,Z5087,Z1788,Z1788⟩,⟨Z2658,Z5741,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R (R Z7473 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1077,Z4543,Z1077,Z1077⟩,⟨Z1984,Z5224,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6078,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3963,(R (R Z7814 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),Z4730,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z5385,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R u121 Z2934 121),Z6442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z661,Z4164,Z661,Z661⟩,⟨(R u30 Z1455 30),(R (R Z4842 u78 78) u102 102),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z5530 u102 102),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3158,Z6775,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,Z7175,(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,Z4393,Z940,Z940⟩,⟨Z1817,Z5112,Z1817,Z1817⟩,⟨Z2683,Z5815,Z2683,Z2683⟩⟩,⟨⟨Z244,Z3780,(R (R Z7545 u64 64) u128 128),Z244⟩,⟨Z1118,Z4616,Z1118,Z1118⟩,⟨(R Z2025 u111 111),Z5279,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2809 53),Z6174,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z503,(R Z3994 u78 78),(R (R Z7845 u64 64) u128 128),Z503⟩,⟨(R u30 Z1289 30),(R Z4768 u78 78),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2224,Z5411,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z6510,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4197,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u30 Z1519 30),(R Z4870 u78 78),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2465,Z5566,Z2465,Z2465⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z6828 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,Z7301,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z4415,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5177,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z5860,Z2706,Z2706⟩⟩,⟨⟨(R u79 Z321 79),Z3823,(R (R Z7629 u64 64) u128 128),(R u79 Z321 79)⟩,⟨Z1151,Z4670,Z1151,Z1151⟩,⟨Z2045,Z5312,Z2045,Z2045⟩,⟨(R u117 Z2847 117),Z6294,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4026 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1339 u94 94),(R Z4788 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2266 u42 42),(R Z5430 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3015 57),(R Z6662 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4250,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u79 Z1595 79),(R Z4893 u78 78),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2506 u128 128),Z5582,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3373,(R (R Z6900 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R (R Z7397 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z4508 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,(R Z5196 u102 102),Z1928,Z1928⟩,⟨(R u53 Z2736 53),Z5974,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,(R (R Z7726 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1186,Z4701,Z1186,Z1186⟩,⟨(R Z2078 u102 102),(R Z5352 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2904,Z6366,Z2904,Z2904⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4047 u78 78),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z1410,(R (R Z4809 u78 78) u91 91),Z1410,Z1410⟩,⟨(R u106 Z2284 106),(R Z5498 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z840 65),Z4303,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5066,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z5689 u102 102),Z2602,Z2602⟩,⟨Z3424,(R (R Z6981 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R (R Z7021 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4315 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),Z5071,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,(R Z5700 u102 102),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z167 68),Z3686,(R (R Z7433 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z4526,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1940,Z5205,Z1940,Z1940⟩,⟨(R u117 Z2742 117),Z6006,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,Z7782,(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z4710,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),(R Z5359 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2910 u128 128),Z6382,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4130 u91 91),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 Z1431 96),(R Z4815 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z5505 u91 91),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3094,Z6735,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7106 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z908,(R Z4364 u91 91),Z908,Z908⟩,⟨Z1794,(R Z5096 u91 91),Z1794,Z1794⟩,⟨Z2663,Z5749,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z207 65),Z3754,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u65 Z207 65)⟩,⟨(R u30 Z1084 30),Z4552,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2000,Z5231,Z2000,Z2000⟩,⟨(R u53 Z2762 53),Z6110,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3980 u78 78),(R Z7824 u111 111),(R u65 Z430 65)⟩,⟨Z1235,(R Z4754 u78 78),Z1235,Z1235⟩,⟨Z2189,Z5400,Z2189,Z2189⟩,⟨Z2946,Z6470,Z2946,Z2946⟩⟩,⟨⟨(R u30 Z666 30),Z4172,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4847 u78 78) u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2407,Z5537,Z2407,Z2407⟩,⟨(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z6792 u64 64) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z3207 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),Z4401,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5134 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2693,Z5843,Z2693,Z2693⟩⟩,⟨⟨Z257,Z3789,(R (R Z7566 u64 64) u128 128),Z257⟩,⟨(R Z1126 u94 94),Z4652,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,Z5296,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6210,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4004 u78 78) u102 102),(R (R Z7851 u64 64) u128 128),(R u79 Z526 79)⟩,⟨(R u30 Z1307 30),(R Z4775 u78 78),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R Z2238 u105 105) u111 111),Z5416,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z6531 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4208 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1564,(R Z4875 u78 78),Z1564,Z1564⟩,⟨(R Z2477 u64 64),Z5571,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3331,(R (R Z6855 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3637,Z7321,(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z4472 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,Z5866,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z335 4),Z3830,(R (R Z7666 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1160,Z4678,Z1160,Z1160⟩,⟨Z2053,(R Z5326 u91 91),Z2053,Z2053⟩,⟨(R Z2880 u64 64),Z6318,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4036 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,(R Z4795 u78 78),Z1347,Z1347⟩,⟨(R u106 Z2271 106),(R Z5462 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3037 121),(R Z6678 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4269,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1649 96),(R Z4898 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5657 u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z6934,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R (R Z7033 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z879,(R Z4328 u91 91),Z879,Z879⟩,⟨(R Z1761 u102 102),(R Z5076 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2634,(R Z5707 u102 102),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z171 68),Z3696,Z7455,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z4532,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R (R Z5210 u91 91) u102 102),Z1947,Z1947⟩,⟨(R u117 Z2748 117),(R (R Z6025 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3882,(R (R Z7790 u64 64) u128 128),Z387⟩,⟨Z1212,Z4718,Z1212,Z1212⟩,⟨(R u106 Z2174 106),Z5364,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2917 57),Z6406,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z654,(R Z4142 u102 102),Z654,Z654⟩,⟨Z1436,(R Z4821 u78 78),Z1436,Z1436⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z5521 u102 102),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3101 u128 128),Z6746,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R (R Z7127 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z915,(R Z4374 u102 102),Z915,Z915⟩,⟨Z1803,(R Z5103 u102 102),Z1803,Z1803⟩,⟨Z2668,Z5800,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3760,(R (R Z7500 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u30 Z1093 30),Z4598,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2007,(R Z5247 u102 102),Z2007,Z2007⟩,⟨(R u117 Z2783 117),Z6126,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z3984 u78 78),(R (R Z7832 u64 64) u128 128),(R Z462 u42 42)⟩,⟨(R u121 Z1268 121),(R Z4761 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z5404,Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z6486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z670,Z4182,Z670,Z670⟩,⟨(R u30 Z1506 30),(R Z4853 u78 78),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2454,Z5541,Z2454,Z2454⟩,⟨Z3231,Z6801,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R Z7275 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u91 91),Z4406,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,Z5849,Z2698,Z2698⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3799,Z7600,(R (R Z280 u78 78) u102 102)⟩,⟨Z1131,Z4657,Z1131,Z1131⟩,⟨Z2034,Z5302,Z2034,Z2034⟩,⟨(R u117 Z2834 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4014 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1322,(R Z4780 u78 78),Z1322,Z1322⟩,⟨Z2247,(R Z5422 u91 91),Z2247,Z2247⟩,⟨(R u57 Z3002 57),Z6630,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4228,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u96 Z1581 96),(R Z4886 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2495,Z5575,Z2495,Z2495⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3645,(R (R Z7352 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4490 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),Z5188,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2718,Z5871,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R (R Z7684 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1177,Z4686,Z1177,Z1177⟩,⟨Z2062,Z5333,Z2062,Z2062⟩,⟨(R Z2885 u64 64),Z6330,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4040 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R (R Z4799 u78 78) u91 91),Z1363,Z1363⟩,⟨Z2275,(R Z5479 u91 91),Z2275,Z2275⟩,⟨Z3066,(R (R Z6698 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4286,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z4902 u78 78),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2560,(R Z5674 u102 102),Z2560,Z2560⟩,⟨Z3412,Z6953,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z7062,(R u1 Z15 1)⟩,⟨Z888,(R Z4346 u91 91),Z888,Z888⟩,⟨Z1776,Z5082,Z1776,Z1776⟩,⟨Z2647,Z5734,Z2647,Z2647⟩⟩,⟨⟨Z175,Z3725,Z7459,Z175⟩,⟨(R u117 Z1069 117),Z4538,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1979,(R Z5220 u91 91),Z1979,Z1979⟩,⟨(R u53 Z2754 53),Z6042,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3894 u78 78),Z7806,(R u1 Z398 1)⟩,⟨(R u96 Z1217 96),Z4726,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2178 106),Z5370,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6425,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4156,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1447,(R Z4825 u78 78),Z1447,Z1447⟩,⟨Z2364,(R Z5527 u102 102),Z2364,Z2364⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6767,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,(R (R Z7162 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z928,Z4380,Z928,Z928⟩,⟨Z1814,Z5109,Z1814,Z1814⟩,⟨Z2679,Z5812,Z2679,Z2679⟩⟩,⟨⟨Z228,Z3775,(R (R Z7521 u64 64) u128 128),Z228⟩,⟨Z1108,Z4610,Z1108,Z1108⟩,⟨Z2016,(R Z5256 u102 102),Z2016,Z2016⟩,⟨Z2806,(R Z6158 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z3991 u78 78) u91 91),(R (R Z7839 u64 64) u128 128),(R u106 Z482 106)⟩,⟨(R u121 Z1280 121),(R Z4765 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5408,Z2210,Z2210⟩,⟨(R u121 Z2974 121),Z6498,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4190,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u30 Z1510 30),(R Z4857 u78 78),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2459,Z5556,Z2459,Z2459⟩,⟨(R Z3235 u64 64),Z6812,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),Z4412,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5164,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2703,Z5856,Z2703,Z2703⟩⟩,⟨⟨Z310,Z3806,(R (R Z7617 u64 64) u128 128),Z310⟩,⟨Z1137,Z4665,Z1137,Z1137⟩,⟨Z2041,Z5309,Z2041,Z2041⟩,⟨(R u117 Z2844 117),Z6270,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4022 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1336 u94 94),(R (R Z4784 u78 78) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2263 u42 42),(R Z5427 u91 91),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3012 57),(R (R Z6650 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z758,Z4244,Z758,Z758⟩,⟨(R u96 Z1588 96),(R Z4890 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5579,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3357,(R (R (R Z6882 u64 64) u111 111) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3671,(R (R Z7391 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R Z4502 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5192,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2728 53),Z5962,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R (R Z7711 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1181,Z4697,Z1181,Z1181⟩,⟨Z2073,Z5337,Z2073,Z2073⟩,⟨Z2897,(R (R Z6346 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z599,(R Z4044 u78 78),Z599,Z599⟩,⟨Z1398,(R (R Z4806 u78 78) u91 91),Z1398,Z1398⟩,⟨(R u106 Z2280 106),(R Z5492 u91 91),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3075 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4294,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5059,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2585,(R Z5678 u102 102),Z2585,Z2585⟩,⟨Z3418,(R (R Z6970 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7081 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z897,(R Z4359 u91 91),Z897,Z897⟩,⟨Z1789,(R Z5088 u91 91),Z1789,Z1789⟩,⟨Z2659,Z5743,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z188 1),Z3730,(R (R Z7478 u64 64) u128 128),(R u1 Z188 1)⟩,⟨(R u30 Z1078 30),Z4544,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1986,Z5226,Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6082,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3966,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),Z4732,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5386,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R u121 Z2936 121),(R (R Z6445 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u30 Z662 30),Z4166,(R u30 Z662 30),(R u30 Z662 30)⟩,⟨Z1473,(R (R Z4843 u78 78) u102 102),Z1473,Z1473⟩,⟨(R u109 Z2377 109),(R Z5531 u102 102),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u30 Z3177 30),(R (R Z6778 u64 64) u128 128),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,(R (R Z7187 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,Z4394,Z941,Z941⟩,⟨Z1818,Z5113,Z1818,Z1818⟩,⟨Z2684,Z5816,Z2684,Z2684⟩⟩,⟨⟨Z248,Z3782,(R (R Z7551 u64 64) u128 128),Z248⟩,⟨Z1121,Z4618,Z1121,Z1121⟩,⟨Z2026,Z5280,Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6182,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z3995 u78 78),(R Z7846 u111 111),(R Z514 u15 15)⟩,⟨(R u30 Z1299 30),(R (R Z4769 u78 78) u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2225,Z5412,Z2225,Z2225⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6514,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4198,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u30 Z1520 30),(R Z4871 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2467,Z5567,Z2467,Z2467⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6833,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3620,Z7303,(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z4416,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5178,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z5861,Z2707,Z2707⟩⟩,⟨⟨(R u79 Z322 79),Z3826,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u79 Z322 79)⟩,⟨Z1153,Z4672,Z1153,Z1153⟩,⟨Z2046,(R Z5313 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2848 117),Z6298,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4028 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1340 u94 94),(R Z4790 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2267,(R (R Z5445 u91 91) u102 102),Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z6666,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4252,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u79 Z1599 79),(R Z4894 u78 78),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5583,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R Z6914 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3680,Z7402,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4510 u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z5199,Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z5978,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,(R (R Z7729 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1189,Z4702,Z1189,Z1189⟩,⟨(R Z2079 u102 102),(R Z5354 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2906 u128 128),Z6370,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4048 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1415 u32 32),(R (R Z4810 u78 78) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2285,(R Z5499 u91 91),Z2285,Z2285⟩,⟨Z3087,(R (R Z6730 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z843 65),Z4306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u105 105),Z5067,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2605,(R Z5691 u102 102),Z2605,Z2605⟩,⟨Z3425,Z6986,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R (R Z7026 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z859,(R Z4316 u91 91),Z859,Z859⟩,⟨(R u106 Z1740 106),Z5072,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2611,(R Z5703 u102 102),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z168 68),Z3689,Z7438,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z4528,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1942,Z5206,Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z6010,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,(R Z7784 u111 111),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),Z4712,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2099 57),(R Z5360 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2911 u128 128),Z6394,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4132 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1432 96),(R Z4817 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z5506 u91 91),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3098,Z6740,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z7107,(R u65 Z26 65)⟩,⟨Z911,(R Z4366 u91 91),Z911,Z911⟩,⟨Z1796,(R Z5098 u91 91),Z1796,Z1796⟩,⟨Z2665,Z5750,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3756,(R (R Z7488 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u30 Z1087 30),Z4593,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2001,Z5232,Z2001,Z2001⟩,⟨(R u53 Z2763 53),Z6114,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z436 u105 105),(R Z3981 u78 78),(R (R Z7826 u64 64) u128 128),(R Z436 u105 105)⟩,⟨(R u57 Z1239 57),(R (R Z4756 u78 78) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2191,Z5401,Z2191,Z2191⟩,⟨(R u57 Z2947 57),Z6474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z667,Z4174,Z667,Z667⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4848 u78 78) u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2409,Z5538,Z2409,Z2409⟩,⟨(R (R (R Z3208 u94 94) u125 125) u128 128),Z6795,(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,(R (R Z7247 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,Z4402,Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5136 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z5845,Z2694,Z2694⟩⟩,⟨⟨(R Z275 u78 78),Z3792,(R Z7575 u111 111),(R Z275 u78 78)⟩,⟨(R Z1127 u94 94),Z4653,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2031,Z5297,Z2031,Z2031⟩,⟨(R u53 Z2821 53),Z6214,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4006 u78 78),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u79 Z532 79)⟩,⟨Z1312,(R Z4777 u78 78),Z1312,Z1312⟩,⟨(R Z2239 u105 105),Z5417,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z2999,Z6578,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z748 79),Z4218,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1566,(R Z4883 u78 78),Z1566,Z1566⟩,⟨(R Z2478 u64 64),Z5572,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,Z7325,(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4478 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨Z2715,Z5867,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),Z3831,(R (R Z7672 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1161,Z4681,Z1161,Z1161⟩,⟨Z2055,(R Z5328 u102 102),Z2055,Z2055⟩,⟨(R Z2881 u64 64),Z6322,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4037 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,(R Z4796 u78 78),Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R Z5474 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),Z6682,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4270,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z4899 u78 78),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5660 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,Z6940,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R (R (R Z7035 u64 64) u111 111) u128 128),(R u1 Z12 1)⟩,⟨Z882,(R Z4334 u91 91),Z882,Z882⟩,⟨Z1765,Z5077,Z1765,Z1765⟩,⟨Z2635,Z5718,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z172 68),Z3697,Z7456,(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z4533,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,(R Z5215 u91 91),Z1948,Z1948⟩,⟨(R u117 Z2751 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),Z4720,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2175 106),Z5366,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2918 57),Z6414,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u30 Z655 30),Z4146,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u96 Z1438 96),(R Z4822 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2348,(R Z5523 u102 102),Z2348,Z2348⟩,⟨Z3102,(R (R Z6747 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R (R Z7144 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z916,(R Z4375 u102 102),Z916,Z916⟩,⟨Z1805,Z5104,Z1805,Z1805⟩,⟨Z2671,Z5802,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z218 65),Z3761,Z7501,(R u65 Z218 65)⟩,⟨(R u30 Z1096 30),Z4600,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2009,(R Z5249 u102 102),Z2009,Z2009⟩,⟨(R u117 Z2784 117),Z6142,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3986 u78 78),(R Z7834 u111 111),(R Z464 u42 42)⟩,⟨(R u121 Z1270 121),(R Z4762 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2197,Z5405,Z2197,Z2197⟩,⟨(R u57 Z2953 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u30 Z671 30),Z4184,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u30 Z1507 30),(R Z4854 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2455,Z5552,Z2455,Z2455⟩,⟨(R Z3232 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4408,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,Z5850,Z2699,Z2699⟩⟩,⟨⟨Z281,Z3801,(R Z7602 u111 111),Z281⟩,⟨Z1132,Z4658,Z1132,Z1132⟩,⟨Z2035,Z5305,Z2035,Z2035⟩,⟨(R u117 Z2835 117),Z6234,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4015 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,(R Z4781 u78 78),Z1328,Z1328⟩,⟨Z2248,(R Z5424 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3003 57),Z6634,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4230,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z4887 u78 78),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2498,Z5576,Z2498,Z2498⟩,⟨Z3352,(R (R Z6873 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3647,(R Z7367 u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4493 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),Z5189,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z5872,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u4 Z346 4)⟩,⟨Z1178,Z4690,Z1178,Z1178⟩,⟨Z2064,Z5334,Z2064,Z2064⟩,⟨Z2891,Z6334,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z590 68),(R Z4041 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1364,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1364,Z1364⟩,⟨Z2276,(R Z5480 u91 91),Z2276,Z2276⟩,⟨Z3072,(R Z6702 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u96 Z803 96),Z4290,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z4903 u78 78),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2576,(R Z5675 u102 102),Z2576,Z2576⟩,⟨Z3413,Z6957,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3481,(R (R Z7067 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z890,(R Z4349 u91 91),Z890,Z890⟩,⟨Z1782,Z5084,Z1782,Z1782⟩,⟨Z2648,Z5736,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z176 1),Z3726,(R (R Z7460 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1070,Z4540,Z1070,Z1070⟩,⟨Z1981,(R Z5221 u91 91),Z1981,Z1981⟩,⟨(R u53 Z2755 53),Z6050,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3895 u78 78),(R (R Z7807 u64 64) u128 128),(R u1 Z402 1)⟩,⟨(R u96 Z1219 96),Z4727,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2180 106),Z5371,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2930 121),Z6426,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z659,Z4161,Z659,Z659⟩,⟨(R u30 Z1449 30),(R (R Z4838 u78 78) u102 102),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2368,(R Z5528 u102 102),Z2368,Z2368⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6768,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u65 Z34 65)⟩,⟨Z935,Z4386,Z935,Z935⟩,⟨Z1815,Z5110,Z1815,Z1815⟩,⟨Z2680,Z5813,Z2680,Z2680⟩⟩,⟨⟨Z237,Z3776,Z7533,Z237⟩,⟨Z1114,Z4612,Z1114,Z1114⟩,⟨Z2022,Z5259,Z2022,Z2022⟩,⟨(R u53 Z2807 53),Z6162,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3992 u78 78) u91 91),(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z487 u78 78)⟩,⟨(R Z1282 u91 91),(R Z4766 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2214,Z5409,Z2214,Z2214⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6506,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4192,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u30 Z1517 30),(R Z4858 u78 78),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2461,Z5557,Z2461,Z2461⟩,⟨Z3237,(R (R Z6817 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3598,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z4413,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5175,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z5858,Z2704,Z2704⟩⟩,⟨⟨(R u79 Z315 79),Z3808,(R (R Z7622 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1143,Z4666,Z1143,Z1143⟩,⟨Z2042,Z5310,Z2042,Z2042⟩,⟨(R u117 Z2845 117),Z6274,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4023 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1337 u94 94),(R Z4785 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2264 u42 42),(R Z5428 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),Z6653,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z771,Z4246,Z771,Z771⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z4891 u78 78),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z5580,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3359,(R (R Z6883 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3672,(R (R Z7394 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z4505 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5193 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2729 53),Z5966,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R (R Z7717 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1182,Z4698,Z1182,Z1182⟩,⟨Z2076,Z5338,Z2076,Z2076⟩,⟨Z2898,Z6350,Z2898,Z2898⟩⟩,⟨⟨Z605,(R Z4045 u78 78),Z605,Z605⟩,⟨Z1403,(R (R Z4807 u78 78) u91 91),Z1403,Z1403⟩,⟨(R u106 Z2281 106),(R Z5493 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3076,Z6716,Z3076,Z3076⟩⟩,⟨⟨(R u1 Z817 1),Z4298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z5061 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,(R Z5679 u102 102),Z2598,Z2598⟩,⟨Z3420,Z6976,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7083,(R u65 Z22 65)⟩,⟨Z899,(R Z4361 u91 91),Z899,Z899⟩,⟨Z1790,(R (R Z5090 u91 91) u102 102),Z1790,Z1790⟩,⟨Z2660,Z5745,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),Z3732,(R (R Z7482 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1079,Z4546,Z1079,Z1079⟩,⟨Z1990,Z5228,Z1990,Z1990⟩,⟨(R u53 Z2759 53),Z6094,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3977 u78 78),(R (R Z7817 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),(R Z4751 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5387,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R u121 Z2938 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z663,Z4168,Z663,Z663⟩,⟨Z1487,(R (R Z4844 u78 78) u102 102),Z1487,Z1487⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5533,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨(R Z3179 u64 64),Z6784,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R (R Z7201 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z944,Z4395,Z944,Z944⟩,⟨(R u4 Z1822 4),Z5114,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,Z5838,Z2689,Z2689⟩⟩,⟨⟨Z249,Z3784,(R (R Z7556 u64 64) u128 128),Z249⟩,⟨(R Z1123 u94 94),Z4620,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2027 u111 111),Z5282,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2817 53),Z6186,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3996 u78 78),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z515 u15 15)⟩,⟨(R u30 Z1300 30),(R Z4770 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2235,Z5413,Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z6526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4199,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z4872 u78 78),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2469,Z5568,Z2469,Z2469⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z6838 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3632,(R (R Z7306 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4418,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5179,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,Z5862,Z2709,Z2709⟩⟩,⟨⟨(R u79 Z327 79),Z3827,(R (R Z7632 u64 64) u128 128),(R u79 Z327 79)⟩,⟨Z1155,Z4673,Z1155,Z1155⟩,⟨Z2047,(R (R Z5315 u91 91) u102 102),Z2047,Z2047⟩,⟨Z2857,Z6302,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z574 68),(R Z4029 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1342,(R Z4792 u78 78),Z1342,Z1342⟩,⟨(R Z2268 u42 42),(R (R Z5447 u91 91) u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),(R (R Z6669 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4254 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),(R Z4895 u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5584,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R (R Z6916 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,(R (R Z7410 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z4518,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,Z5201,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z5986,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 Z367 68)⟩,⟨Z1192,Z4704,Z1192,Z1192⟩,⟨(R Z2080 u102 102),(R Z5356 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2907 u128 128),Z6377,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),Z4122,(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1418,(R (R Z4811 u78 78) u91 91),Z1418,Z1418⟩,⟨Z2287,(R Z5501 u91 91),Z2287,Z2287⟩,⟨Z3088,Z6732,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z845 65),Z4310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5068,Z1712,Z1712⟩,⟨Z2607,(R Z5692 u102 102),Z2607,Z2607⟩,⟨Z3427,(R (R Z6991 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40861 ok40861)
