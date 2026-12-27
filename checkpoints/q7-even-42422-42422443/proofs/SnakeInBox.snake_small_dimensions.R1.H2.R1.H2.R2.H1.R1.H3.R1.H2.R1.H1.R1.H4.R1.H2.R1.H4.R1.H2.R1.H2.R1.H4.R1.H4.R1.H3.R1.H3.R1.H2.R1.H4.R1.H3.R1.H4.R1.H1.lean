import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s38830 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 1153024868095590412) (lf 90117)) (node (lf 90673421238057828838834188) (lf 1035945571099918422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 1135039055815114804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205353373736) (lf 828740403405979662) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155085) (lf 3440955) (lf 1153025968546758682) (lf 1155085)) (node (lf 31339772698647) (lf 136347495333932) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810649) (lf 8043744288718243676218) (lf 1810649) (lf 1810649)) (node (lf 15906676941) (lf 124805575901216) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627467) (lf 3342697) (lf 1153024869706203172) (lf 12550627467)) (node (lf 2072765) (lf 819750793317351470) (lf 2072765) (lf 2072765)) (node (lf 51133398212635) (lf 9372062994310682837068) (lf 51133398212635) (lf 51133398212635)) (node (lf 1859795) (lf 1022438072832983078) (lf 1859795) (lf 1859795))) (node (node (lf 88858040197222780681601030) (lf 963865983540641799) (lf 1153025970828460092) (lf 88858040197222780681601030)) (node (lf 12027736550504451858438) (lf 9371981913024715604014) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345474265) (lf 9372063007504822370404) (lf 141302345474265) (lf 141302345474265)) (node (lf 2072701) (lf 972885278296047684) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3293467) (lf 1153011674090078222) (lf 1597579)) (node (lf 97318524477583) (lf 131956428824688) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 8043699250522946633782) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579048063176) (lf 693636812631130134) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745239183) (lf 3342661) (lf 1044931877552914464) (lf 11745239183)) (node (lf 135801968320663) (lf 981886979388424236) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 1035951072080609338) (lf 65427317907479) (lf 65427317907479)) (node (lf 16040911023) (lf 118753900298272) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819062935) (lf 3473779) (lf 1153029267886997542) (lf 12819062935)) (node (lf 1564847) (lf 9150404811357684154414) (lf 1564847) (lf 1564847)) (node (lf 191321265094732) (lf 9150621006130030886998) (lf 191321265094732) (lf 191321265094732)) (node (lf 2007269) (lf 990888681689284656) (lf 2007269) (lf 2007269))) (node (node (lf 8486322024707362447494) (lf 136347495333895) (lf 1153043563014766652) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 1144014369366392884) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 138001460781118) (lf 1859779) (lf 1859779)) (node (lf 14093884496544365527102) (lf 140750776721478) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204807) (lf 3326247) (lf 8191345238716696985614) (lf 204807)) (node (lf 62125695672361) (lf 1144040757645852679) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206733) (lf 8855419040162426601526) (lf 15101206733) (lf 15101206733)) (node (lf 614443) (lf 1022425977131155478) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3211609) (lf 1044942872669356064) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 1035945568885194796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 9372026955618059157562) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419314385) (lf 1022418281489170468) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 158331889188880) (lf 3539325) (lf 1153029268558086192) (lf 158331889188880)) (node (lf 12685090993) (lf 8855355985369596788782) (lf 12685090993) (lf 12685090993)) (node (lf 16980353229) (lf 9298185953719744233562) (lf 16980353229) (lf 16980353229)) (node (lf 17114783975) (lf 1044936275599843384) (lf 17114783975) (lf 17114783975))) (node (node (lf 15637749927) (lf 1144014369970962486) (lf 1153042464039993412) (lf 15637749927)) (node (lf 1663051) (lf 1080976068271767604) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 792710506875322380) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 6936615359831718608908) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 109962438246534) (lf 3391797) (lf 1153024868766679062) (lf 109962438246534)) (node (lf 3959857203) (lf 981880382318559276) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 9371981917422762115126) (lf 1728595) (lf 1728595)) (node (lf 9224444023323630321834) (lf 828747000475746330) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 3375461) (lf 7010555471708161441828) (lf 2214797335)) (node (lf 105016045559987) (lf 138553498501164) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272279) (lf 1080987069562355788) (lf 15101272279) (lf 15101272279)) (node (lf 974899) (lf 140754334023716) (lf 974899) (lf 974899))) (node (node (lf 29140078338083) (lf 15032745991) (lf 1153029269094957112) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 9298140893534214635566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070935) (lf 1080990369439416422) (lf 14967070935) (lf 14967070935)) (node (lf 141303956054201) (lf 1130525564877914172) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11745452171) (lf 1144016568389681159) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140421) (lf 125359358771252) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 1022439170599796748) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 7969732107153134878732) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 3260687) (lf 1153040261258608652) (lf 155655)) (node (lf 34637904994343) (lf 123159933149274) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 1144052852273938484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608659625) (lf 882783598934523918) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887797121270329483268) (lf 3244349) (lf 792723697592205344) (lf 9887797121270329483268)) (node (lf 93696104730988573316399126) (lf 918834384642424876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810629) (lf 8855401027962940342330) (lf 1810629) (lf 1810629)) (node (lf 7584211047) (lf 124806381305888) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698373275) (lf 3457387) (lf 8560280132286187012132) (lf 14698373275)) (node (lf 69823216705583) (lf 981880382318608430) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 9371927891819419615318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007157) (lf 828759095103651888) (lf 2007157) (lf 2007157))) (node (node (lf 96218610196643) (lf 123156980359214) (lf 8191246184813662093372) (lf 96218610196643)) (node (lf 127008023060679) (lf 9298276001523035996206) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 9298276032309361573990) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050138345532) (lf 999906876060319812) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 303109) (lf 3277089) (lf 1153022669206519822) (lf 303109)) (node (lf 131404458746023) (lf 139653010145285) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074081079438) (lf 8855355989767643299894) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052579047833768) (lf 1022407285433204758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1433743) (lf 3260743) (lf 1044936275599491104) (lf 1433743)) (node (lf 9076626847213796245654) (lf 1080966172666970156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1144037463137697850) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1974385) (lf 122052435230752) (lf 1974385) (lf 1974385))) (node (node (lf 14966841499) (lf 3408249) (lf 1153022671488221232) (lf 14966841499)) (node (lf 12819325111) (lf 7896044228741662457902) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 9298239994716249522262) (lf 15101305051) (lf 15101305051)) (node (lf 8121147479) (lf 140752723509296) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288670247) (lf 138547525812276) (lf 1153030369009254462) (lf 3288670247)) (node (lf 7047159881) (lf 123157785034804) (lf 7047159881) (lf 7047159881)) (node (lf 59930162274341) (lf 639588119544446988) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358756543) (lf 1044959922079203408) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335889) (lf 3522861) (lf 8559982887014198624278) (lf 335889)) (node (lf 11216124826914795094032) (lf 1144046255808168048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948553) (lf 1035951071812173878) (lf 16174948553) (lf 16174948553)) (node (lf 2056429) (lf 1022438071759241238) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3342681) (lf 990906273405468704) (lf 14026940557)) (node (lf 136901614297257) (lf 1144031961552699436) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076770979996205891734) (lf 1008923977966075980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445818464107210014928) (lf 1022421580024102948) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 158331889188880) (lf 3441023) (lf 1153035865627951152) (lf 158331889188880)) (node (lf 104466222612656) (lf 1008923975952810030) (lf 104466222612656) (lf 104466222612656)) (node (lf 1826911) (lf 9371981937213971415130) (lf 1826911) (lf 1826911)) (node (lf 16577781943) (lf 855787289937690684) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416589993) (lf 981886979388424197) (lf 1153042464845299792) (lf 12416589993)) (node (lf 13758980235) (lf 123159664312372) (lf 13758980235) (lf 13758980235)) (node (lf 108203214755541699262988326) (lf 846753702403866636) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141303956250849) (lf 1153003977374351372) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1812062219) (lf 3408183) (lf 1153035863883120662) (lf 1812062219)) (node (lf 12550824099) (lf 1116988373152940076) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 9298276005921082507318) (lf 6107586579) (lf 6107586579)) (node (lf 7584194637) (lf 855768598240018458) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 3506533) (lf 8560081973902582349860) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1117018059967332396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930391) (lf 8486529206778466173004) (lf 136904298930391) (lf 136904298930391)) (node (lf 111830139851395718072385586) (lf 1022418281623388198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274378863047984037892) (lf 136347495268359) (lf 8560226100085774745656) (lf 88255274378863047984037892)) (node (lf 13490495683) (lf 1080987067549089838) (lf 13490495683) (lf 13490495683)) (node (lf 17114587355) (lf 1117024664016584816) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812229816) (lf 140752723607612) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33538393350187) (lf 123158993141767) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132458639373) (lf 138553498501172) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243913) (lf 140752723214348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3547567) (lf 7674638245168773726220) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 675618011578810382) (lf 286739)) (node (lf 91276186993368266130636814) (lf 1144034160575987717) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415695) (lf 1008908583326662710) (lf 14027415695) (lf 14027415695)) (node (lf 136904835915945) (lf 972855591482097678) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3309887) (lf 140748494503968) (lf 1171471)) (node (lf 105015777091735) (lf 1026920777309929516) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1008926175781404730) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 124807186710560) (lf 7449927727) (lf 7449927727))) (node (node (lf 12684845197) (lf 3408241) (lf 8560081975002093977638) (lf 12684845197)) (node (lf 1432213954964668462) (lf 1144009971319865390) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 104576584825607806998102042) (lf 1117015867252473942) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566565) (lf 855780692867924016) (lf 8389566565) (lf 8389566565))) (node (node (lf 127005875314855) (lf 1144009971924451374) (lf 8191291220809935880252) (lf 127005875314855)) (node (lf 15503909063) (lf 918834384642424884) (lf 15503909063) (lf 15503909063)) (node (lf 1153045214430691536) (lf 9372063014101892137072) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 9445872513900345000124) (lf 140750642503748) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 188423) (lf 3227941) (lf 8191201123528620867598) (lf 188423)) (node (lf 8781442908838841073806) (lf 1035953267681312868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 1008923976489680950) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 1022413882503069718) (lf 1007725) (lf 1007725))) (node (node (lf 3288473615) (lf 3178833) (lf 972880879511109664) (lf 3288473615)) (node (lf 31339772813337) (lf 123158993141804) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 9298185936127558189114) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510795824) (lf 17180680224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14966841487) (lf 3187075) (lf 8560136023695180660784) (lf 14966841487)) (node (lf 17114325175) (lf 8486340039101441851438) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 9372081014206750490710) (lf 14832853197) (lf 14832853197)) (node (lf 8523800631) (lf 1022421581366280248) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825541157) (lf 918834388602028086) (lf 1153040264614051902) (lf 3825541157)) (node (lf 15638012103) (lf 1116994970222805044) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 693631315072991244) (lf 130307766132933) (lf 130307766132933)) (node (lf 9445881521099197104318) (lf 1044959922616074328) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 598057) (lf 3457327) (lf 1153011674626949142) (lf 598057)) (node (lf 11879702673) (lf 1144052852273938437) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 1144037462869262390) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056431) (lf 140752723296278) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 3473755) (lf 999920069864292384) (lf 5570256915)) (node (lf 34638710399003) (lf 1080983764853276716) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882121) (lf 9298122895628379537484) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445818464106941382832) (lf 1022425978070679588) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11208532131) (lf 126452897726469) (lf 1153043562209460272) (lf 11208532131)) (node (lf 140750106329264) (lf 9150548926545760272430) (lf 140750106329264) (lf 140750106329264)) (node (lf 192422991355990) (lf 9298276025712291807322) (lf 192422991355990) (lf 192422991355990)) (node (lf 13872496543863466164312) (lf 891816086956720188) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400875) (lf 123157785665594) (lf 1153049062854688862) (lf 1400875)) (node (lf 14698504387) (lf 1135024762163740724) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 882782499422896140) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 738667307118886924) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11476770955) (lf 3178809) (lf 1153011674895384602) (lf 11476770955)) (node (lf 64325255864357) (lf 102258474123308) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698602707) (lf 8043699252721969889338) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 972862188551864346) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738707979) (lf 3424615) (lf 7674674287159932289060) (lf 50031738707979)) (node (lf 68723570860085) (lf 1135033558256893996) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930377) (lf 8855473095452583051340) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007251) (lf 1022421580158320678) (lf 2007251) (lf 2007251))) (node (node (lf 125355601207458) (lf 139646432804871) (lf 8560280143281303289912) (lf 125355601207458)) (node (lf 125907840344261) (lf 8486529190285791756334) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 1144050659827368056) (lf 2089183) (lf 2089183)) (node (lf 1024123) (lf 1022425979815510078) (lf 1024123) (lf 1024123))) (node (node (lf 26941055082509) (lf 1035940073541779532) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1117018059967332404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 78071969611790) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 792711602964267022) (lf 1138823)) (node (lf 91277957943850287122137102) (lf 125359359058020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966988943) (lf 9150422830154240180278) (lf 14966988943) (lf 14966988943)) (node (lf 136904835899593) (lf 1044959917650018318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1215997189164187654) (lf 3195205) (lf 855780690384781344) (lf 1215997189164187654)) (node (lf 105015642841239) (lf 1135007169977434156) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 9150566947541339553850) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974511) (lf 124807723647008) (lf 1974511) (lf 1974511))) (node (node (lf 1810573) (lf 3539313) (lf 7010609516003201613862) (lf 1810573)) (node (lf 17114325179) (lf 1008906383766503470) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 9150611998930776129622) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712114405) (lf 1022425978875985968) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005875364007) (lf 15032811527) (lf 8191327249606954909756) (lf 127005875364007)) (node (lf 5436416071) (lf 1035927976698888244) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 16845135904) (lf 811075) (lf 811075)) (node (lf 69826975096895) (lf 1022438074980466758) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1237127) (lf 3211559) (lf 1153030365788028942) (lf 1237127)) (node (lf 1450033) (lf 1144039658738401380) (lf 1450033) (lf 1450033)) (node (lf 12396716465226405969936) (lf 9298122883533751631926) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 909387) (lf 1022420479572934678) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3342673) (lf 140750105313312) (lf 5435957261)) (node (lf 66524279119913) (lf 1135019264605519916) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415255) (lf 9298194943326812946490) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 1022408385884373028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122058542629006) (lf 3416479) (lf 1153025970023153712) (lf 122058542629006)) (node (lf 17248542909) (lf 9371783754641110941742) (lf 17248542909) (lf 17248542909)) (node (lf 1843421) (lf 1117015867520909402) (lf 1843421) (lf 1843421)) (node (lf 17114800375) (lf 1022425979412856888) (lf 17114800375) (lf 17114800375))) (node (node (lf 7046897705) (lf 1135007169977434117) (lf 7674737355146901635140) (lf 7046897705)) (node (lf 14564335817) (lf 981896874993221684) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 738667311346778124) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067257) (lf 140752723869788) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1646727) (lf 3244337) (lf 1153018271696814102) (lf 1646727)) (node (lf 16174686353) (lf 819750793317302316) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 9298185933928534933558) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859755) (lf 1022407285701640218) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 3277149) (lf 7010510435711887654948) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 125359358771244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1549304248486510616) (lf 9298140910026889052236) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 958547) (lf 1022438072698765348) (lf 958547) (lf 958547))) (node (node (lf 12013854883) (lf 100059182366725) (lf 1153024871048380472) (lf 12013854883)) (node (lf 14161600707) (lf 8412697177994545545262) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 1080989269927788644) (lf 15101321431) (lf 15101321431)) (node (lf 136905775325369) (lf 972880880249536572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959775267) (lf 1135009369000722437) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921869) (lf 1080983764853276724) (lf 44535388921869) (lf 44535388921869)) (node (lf 8781695141208057757862) (lf 1022431474018287628) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260675) (lf 936825693675978764) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624270987) (lf 3309881) (lf 1153022670011826202) (lf 13624270987)) (node (lf 11363716799950764785700) (lf 15032811564) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1777875) (lf 8855355991966666555450) (lf 1777875) (lf 1777875)) (node (lf 16175177957) (lf 1044919782925426714) (lf 16175177957) (lf 16175177957))) (node (node (lf 1270064576834265098) (lf 3211625) (lf 7010609514903689986084) (lf 1270064576834265098)) (node (lf 1423205656064065580) (lf 1144046255204073516) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 52233044189259) (lf 9150666036628746534988) (lf 52233044189259) (lf 52233044189259)) (node (lf 2023635) (lf 1022425978204897318) (lf 2023635) (lf 2023635))) (node (node (lf 1368103) (lf 837765192095219717) (lf 7231979464182001549372) (lf 1368103)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 9371981942711529554020) (lf 123710025179345) (lf 123710025179345)) (node (lf 2072827) (lf 140752723623998) (lf 2072827) (lf 2072827))) (node (node (lf 90671650296583557193433100) (lf 1144026463994478597) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1117019159478976564) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 747675610113163278) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178765) (lf 7010609501709550452748) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1153025967607234572) (lf 155653)) (node (lf 90673421238059478307602444) (lf 1135024762163740677) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1144046255204073524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404901) (lf 1022418280012775438) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887652990688889487364) (lf 3473723) (lf 1153035864151556122) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 138546787024940) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449541) (lf 1008923976758116410) (lf 16443449541) (lf 16443449541)) (node (lf 16980484301) (lf 91266109194272) (lf 16980484301) (lf 16980484301))) (node (node (lf 14698373275) (lf 3359083) (lf 1153030367264423972) (lf 14698373275)) (node (lf 1564735) (lf 837765192095268910) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 9372081008709192351820) (lf 52232909905947) (lf 52232909905947)) (node (lf 1859763) (lf 1044926379995193382) (lf 1859763) (lf 1859763))) (node (node (lf 88859811084653856798556166) (lf 963865986829303854) (lf 8191237177614407335996) (lf 88859811084653856798556166)) (node (lf 13490512067) (lf 9150666020136072118318) (lf 13490512067) (lf 13490512067)) (node (lf 141302345474257) (lf 9372081021903331885156) (lf 141302345474257) (lf 141302345474257)) (node (lf 14020088513050675347548) (lf 1022435875822960708) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597603) (lf 3178785) (lf 1153012773601722382) (lf 1597603)) (node (lf 105015240155279) (lf 136354475335800) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040648847) (lf 1008918478931460150) (lf 16040648847) (lf 16040648847)) (node (lf 9150666052579048063144) (lf 82470016122902) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3162439) (lf 140749299908640) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 123157785034796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1080987068354396218) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089199) (lf 124809065988128) (lf 2089199) (lf 2089199))) (node (node (lf 14966546583) (lf 3539315) (lf 1153035864956862502) (lf 14966546583)) (node (lf 17114325167) (lf 9297978763947629002798) (lf 17114325167) (lf 17114325167)) (node (lf 191323345494092) (lf 9298194958719975735382) (lf 191323345494092) (lf 191323345494092)) (node (lf 2023543) (lf 1022438073504071728) (lf 2023543) (lf 2023543))) (node (node (lf 8486322024707295297670) (lf 136348502523956) (lf 1153049060572987452) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 918836583665713204) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 138001863434308) (lf 1859747) (lf 1859747)) (node (lf 115457101795695841518534718) (lf 140752723689542) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335879) (lf 3375405) (lf 1153042460416114702) (lf 335879)) (node (lf 62125695672337) (lf 1144040758250029158) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 9298140897932261146678) (lf 16174948557) (lf 16174948557)) (node (lf 109412288176133264657432618) (lf 1022431474689376278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3227993) (lf 140750642249760) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 1080981565829988396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 9298276008120105762874) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419314353) (lf 846766896543399972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 19327623192) (lf 3359103) (lf 8560181059691454447664) (lf 19327623192)) (node (lf 17248526521) (lf 9150503890549486485550) (lf 17248526521) (lf 17248526521)) (node (lf 1810637) (lf 9371972930014716657754) (lf 1810637) (lf 1810637)) (node (lf 17114783959) (lf 1044959920468590648) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879653541) (lf 918836587625283642) (lf 1153049061109858372) (lf 11879653541)) (node (lf 6107537483) (lf 1117004865827602484) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 1022413881831981068) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304224686305) (lf 7674485122781442850828) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1138699) (lf 3424565) (lf 8117423158830949711894) (lf 1138699)) (node (lf 3959873587) (lf 123156979630124) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9150666024534118629430) (lf 6107619411) (lf 6107619411)) (node (lf 1941613) (lf 1022418280818081818) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 3391845) (lf 7231916400593078714404) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 139653010145324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384969) (lf 1117015866581385292) (lf 14564384969) (lf 14564384969)) (node (lf 811091) (lf 792724800526483494) (lf 811091) (lf 811091))) (node (node (lf 29140078370853) (lf 15033491500) (lf 1153030368606601272) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 9371927869829187059758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 14967070935) (lf 1117019166458445926) (lf 14967070935) (lf 14967070935)) (node (lf 136904835801273) (lf 1044938474623098940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550758563) (lf 1144016568994218042) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 126458870415412) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 1044912086344032268) (lf 66527500755045) (lf 66527500755045)) (node (lf 3449251) (lf 1153011673955860492) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 8191345237617185357836) (lf 155659)) (node (lf 26941189316623) (lf 1026940570868416602) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 7527109351664846848054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803303) (lf 1022424877082640398) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472331) (lf 3309885) (lf 828752495148040224) (lf 13758472331)) (node (lf 101717107957927) (lf 963870381587218476) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007261) (lf 9150548933142830039098) (lf 2007261) (lf 2007261)) (node (lf 8523751535) (lf 101161713991712) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269901) (lf 3539307) (lf 1153049058962374692) (lf 1269901)) (node (lf 69823216672815) (lf 123156979679278) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 1026943874704900182) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389599349) (lf 1022418282294476848) (lf 8389599349) (lf 8389599349))) (node (node (lf 100616656707747) (lf 1080959577141149742) (lf 1153030368875036732) (lf 100616656707747)) (node (lf 14430036163) (lf 9372062977818008420398) (lf 14430036163) (lf 14430036163)) (node (lf 1153045214564942040) (lf 9372063008604333998182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 114852565098911132447113276) (lf 1022439174357893188) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 565253) (lf 3326241) (lf 7010609502809062080526) (lf 565253)) (node (lf 131403384938639) (lf 139653010145287) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065159822) (lf 9150503894947532996662) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9150666052578913616040) (lf 747680008159674390) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1187857) (lf 3293511) (lf 140749836845088) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1116994970222805036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 8486529196882861523002) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 124809468690464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819030159) (lf 3424633) (lf 7010609521500759752752) (lf 12819030159)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9372026971011221946454) (lf 14832853197) (lf 14832853197)) (node (lf 8121147447) (lf 140754334122032) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825541159) (lf 139646432870405) (lf 8117504245614475083838) (lf 3825541159)) (node (lf 13490512069) (lf 1026922976333217844) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106334) (lf 140752723771472) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 598033) (lf 3359023) (lf 792716001010778134) (lf 598033)) (node (lf 11216124826914660876304) (lf 1144050653250650117) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16175079633) (lf 1080987068085960758) (lf 16175079633) (lf 16175079633)) (node (lf 1941707) (lf 1022439171270885398) (lf 1941707) (lf 1941707))) (node (node (lf 14027202705) (lf 3359067) (lf 1044949469739221024) (lf 14027202705)) (node (lf 16711622825) (lf 123159932780588) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 8486466156383682871372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445818464107210014896) (lf 882795693562429476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1335331) (lf 3473791) (lf 1153040263674527792) (lf 1335331)) (node (lf 140750240579768) (lf 8412679163596036030510) (lf 140750240579768) (lf 140750240579768)) (node (lf 69825364451415) (lf 9150666044325327929434) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577650871) (lf 1022421581634715708) (lf 16577650871) (lf 16577650871))) (node (node (lf 15637815465) (lf 981886979388424199) (lf 1153042465382170712) (lf 15637815465)) (node (lf 1663171) (lf 1035945568885194804) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 1022420478901846028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249018097) (lf 6493947545257412608012) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 5033385995) (lf 3424567) (lf 1153049058022850582) (lf 5033385995)) (node (lf 102266796662946) (lf 1135002771930857516) (lf 102266796662946) (lf 102266796662946)) (node (lf 1761491) (lf 9372062982216054931510) (lf 1761491) (lf 1761491)) (node (lf 7584194605) (lf 882790196004290586) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 3539301) (lf 1153018272636338212) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1135032458745249836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 8855464088253328293964) (lf 15101272265) (lf 15101272265)) (node (lf 2023669) (lf 846767996055027750) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414891845003001860) (lf 138546786959365) (lf 1153035866164822072) (lf 88255274414891845003001860)) (node (lf 13758931139) (lf 1117015864568119342) (lf 13758931139) (lf 13758931139)) (node (lf 17114587351) (lf 1135039062526099568) (lf 17114587351) (lf 17114587351)) (node (lf 9187586568371679461560) (lf 140754334220348) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26941055131661) (lf 123158993625164) (lf 26941055131661) (lf 26941055131661)) (node (lf 59929625468941) (lf 139653010145332) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129454243881) (lf 675618016075104270) (lf 62129454243881) (lf 62129454243881)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7305586271203111387150) (lf 548883)) (node (lf 91277957943850287122169894) (lf 1144034160575987719) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 8412553067204515938358) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803301) (lf 1022435872199081998) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215980696489771014) (lf 3350935) (lf 140748628738080) (lf 1215980696489771014)) (node (lf 101717107859607) (lf 1035927976698888236) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 8412697184591615311930) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735087) (lf 104460248924192) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832328845) (lf 3441009) (lf 1153018272770555942) (lf 14832328845)) (node (lf 12819325111) (lf 7527091332868290822190) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1135030265761988694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566517) (lf 1022421580829409328) (lf 8389566517) (lf 8389566517))) (node (node (lf 100617059360931) (lf 100064618266676) (lf 8560226102284798001212) (lf 100617059360931)) (node (lf 8486466154191170060422) (lf 981884780365135924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 9372081028500401651824) (lf 1859683) (lf 1859683)) (node (lf 9445872513899808129212) (lf 140752723673156) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 319495) (lf 3309861) (lf 1153024868229808142) (lf 319495)) (node (lf 8781505959783715651726) (lf 1117018059967332359) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 8412679167994082541622) (lf 62127843418185) (lf 62127843418185)) (node (lf 893003) (lf 828744801452490774) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 3211601) (lf 990895278289027104) (lf 5435957263)) (node (lf 66524279136309) (lf 1026932871938015276) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653084887) (lf 9371972912422530613306) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 17181728800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 104463940632718) (lf 3219847) (lf 1153024870511509552) (lf 104463940632718)) (node (lf 17114325167) (lf 8855274920576303972398) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1026943874973335642) (lf 16980353243) (lf 16980353243)) (node (lf 7986798679) (lf 882806688678707256) (lf 7986798679) (lf 7986798679))) (node (node (lf 7046766629) (lf 963870384875814966) (lf 8191345265104976052286) (lf 7046766629)) (node (lf 14027399365) (lf 1135009369000722484) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644005) (lf 1022401787203895308) (lf 134705812644005) (lf 134705812644005)) (node (lf 9408965512754617893054) (lf 140751984681048) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869320014184452) (lf 3522863) (lf 1153012774138593302) (lf 79791760605869320014184452)) (node (lf 16174686383) (lf 1144052852273938439) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 8486529194683838267446) (lf 132505178579145) (lf 132505178579145)) (node (lf 1958091) (lf 84669039378458) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 3490139) (lf 140752253059104) (lf 1237015)) (node (lf 33539064487979) (lf 1117012562409111596) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882073) (lf 9371909871923351961676) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445818463007429755056) (lf 1022431475628900388) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11476967587) (lf 3490021381) (lf 1153049059767681072) (lf 11476967587)) (node (lf 1597507) (lf 9298122879135705120814) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 9372063002007264231514) (lf 15101321435) (lf 15101321435)) (node (lf 13872496543863466164280) (lf 1022425979681292348) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154485291) (lf 1035930177937129530) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 1144031961552699444) (lf 14698504331) (lf 14698504331)) (node (lf 135805189808295) (lf 1022424876948422668) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162371) (lf 792710503452639244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3211577) (lf 1153012774407028762) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 112155286732844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1008918479199895610) (lf 14430134467) (lf 14430134467)) (node (lf 8389501005) (lf 1022435873004388378) (lf 8389501005) (lf 8389501005))) (node (node (lf 1270046982567772170) (lf 3457383) (lf 8117396144929766834212) (lf 1270046982567772170)) (node (lf 68723570860077) (lf 1144040757645852716) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454570696) (lf 9150621000632472748108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007219) (lf 882796793074057254) (lf 2007219) (lf 2007219))) (node (node (lf 125355601207458) (lf 139647037456428) (lf 1153042463234687032) (lf 125355601207458)) (node (lf 15369576645) (lf 8855464071760653877294) (lf 15369576645) (lf 15369576645)) (node (lf 123710025212121) (lf 1144052858850623612) (lf 123710025212121) (lf 123710025212121)) (node (lf 1040507) (lf 972881979761164350) (lf 1040507) (lf 1040507))) (node (node (lf 33538393350157) (lf 1117004866834595916) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1135032458745249844) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227529) (lf 124804099473422) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260681) (lf 7674674273965792755724) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 846754799298019342) (lf 1335431)) (node (lf 91277957943849737030778894) (lf 126458870415367) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040730767) (lf 9297996782744185028662) (lf 16040730767) (lf 16040730767)) (node (lf 136904835899561) (lf 140747018625038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387275) (lf 3227973) (lf 882802288551657504) (lf 96216999387275)) (node (lf 100617327796375) (lf 1144014369366392876) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470487) (lf 9298140900131284402234) (lf 52232641470487) (lf 52232641470487)) (node (lf 16175194287) (lf 108858295500832) (lf 16175194287) (lf 16175194287))) (node (node (lf 1810621) (lf 3359091) (lf 8117414160427787976742) (lf 1810621)) (node (lf 12819292335) (lf 8412535048407959912494) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 9298185951520720978006) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2040053) (lf 1022431476434206768) (lf 2040053) (lf 2040053))) (node (node (lf 6715398561535624495238) (lf 15033491508) (lf 1153040264479834172) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 1080963973643681844) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 137999715950628) (lf 811043) (lf 811043)) (node (lf 14093884496544902529118) (lf 1022439174492110918) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1368199) (lf 3227943) (lf 8117504219226196017166) (lf 1368199)) (node (lf 62125695688749) (lf 1117019159478976517) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884049936) (lf 9371909859828724056118) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 909355) (lf 882787996981035030) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3424599) (lf 140750239547424) (lf 3288604689)) (node (lf 66524279119897) (lf 1144026463994478636) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 9371981919621785370682) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347153) (lf 792723701014855716) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 122058542596238) (lf 3441021) (lf 7305793455477668479024) (lf 122058542596238)) (node (lf 12819308721) (lf 7896125293534955274286) (lf 12819308721) (lf 12819308721)) (node (lf 139103322218701) (lf 1135030266030424154) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712130791) (lf 972878681226281016) (lf 16712130791) (lf 16712130791))) (node (node (lf 11342766245) (lf 1135007169977434119) (lf 8560181070686570725444) (lf 11342766245)) (node (lf 15638077641) (lf 123158993141812) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 1022407284762116108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 17249067249) (lf 140753059471464) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1384593) (lf 3260721) (lf 8117396137233185439766) (lf 1384593)) (node (lf 1080961229026295952) (lf 837765192095219756) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353737) (lf 9371972910223507357750) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056395) (lf 747682207182929946) (lf 2056395) (lf 2056395))) (node (node (lf 10256777044238889312262) (lf 3162463) (lf 1153012775078117412) (lf 10256777044238889312262)) (node (lf 94905178124558541550600218) (lf 126458870415404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495359512) (lf 9371927886321861476428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 958515) (lf 1044925280483565604) (lf 958515) (lf 958515))) (node (node (lf 12013887651) (lf 100059182366727) (lf 1153025970560024632) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8486484154289517969454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 1117018066946818148) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238713) (lf 1022435875286089788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959775243) (lf 1135009369000722439) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688581) (lf 1117012562409111604) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076843046387410583718) (lf 972854491970469900) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293443) (lf 990868890009731084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11476885643) (lf 3326265) (lf 8117414153830718210074) (lf 11476885643)) (node (lf 1499191) (lf 125351036878892) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 9150503897146556252218) (lf 1810643) (lf 1810643)) (node (lf 16980517101) (lf 1044959918455324698) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269899) (lf 3228009) (lf 7674692301558441803812) (lf 1269899)) (node (lf 1548475) (lf 1135043453861691436) (lf 1548475) (lf 1548475)) (node (lf 52233044189211) (lf 9298239989218691383372) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023603) (lf 1022431475763118118) (lf 2023603) (lf 2023603))) (node (node (lf 30239724216359) (lf 837765197262700590) (lf 7674701321951836094524) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 8855473078959908634670) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345490649) (lf 9298240002412830916708) (lf 141302345490649) (lf 141302345490649)) (node (lf 2089211) (lf 891820485003231300) (lf 2089211) (lf 2089211))) (node (node (lf 90673421238059478307651620) (lf 1144026463994478599) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 1135033558256894004) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 1022408384407977998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195149) (lf 7674692288364302270476) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1153029266142167052) (lf 548869)) (node (lf 1433647) (lf 1135024762163740679) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1135043453861691444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835916005) (lf 846754801915494414) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797105876965343236) (lf 3506491) (lf 1153042461221421082) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 139646432870444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777861) (lf 8412679170193105797178) (lf 1777861) (lf 1777861)) (node (lf 1135039063399366860) (lf 124805710135328) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 12550627467) (lf 3391851) (lf 1153035864822644772) (lf 12550627467)) (node (lf 34638576148527) (lf 918829986595897390) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 8855419057754612645974) (lf 52232909840411) (lf 52232909840411)) (node (lf 1728691) (lf 1044959919260631078) (lf 1728691) (lf 1728691))) (node (node (lf 88859811120682653817520134) (lf 981880385338818606) (lf 1153029269363392572) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 9298239972726016966702) (lf 14430052551) (lf 14430052551)) (node (lf 141302345441489) (lf 9298240003512342544486) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020088513050675347516) (lf 990899676805562436) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 106663500660870) (lf 3211553) (lf 8560081961807954444302) (lf 106663500660870)) (node (lf 96218744414351) (lf 138553498501127) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159878) (lf 8412634131997808754742) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855486620552901755048) (lf 124804636344342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171595) (lf 3211591) (lf 846777889042399264) (lf 1171595)) (node (lf 9076653869361651925158) (lf 1026922976333217836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1117015865373425722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718383) (lf 120952923586592) (lf 17114718383) (lf 17114718383))) (node (node (lf 12819062927) (lf 3252619) (lf 1153049059096592422) (lf 12819062927)) (node (lf 2089151) (lf 9371765740242601426990) (lf 2089151) (lf 2089151)) (node (lf 15101305051) (lf 9371981935014948159574) (lf 15101305051) (lf 15101305051)) (node (lf 8523817079) (lf 1044931877553332272) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384489) (lf 138546787024901) (lf 1153029269497610302) (lf 1384489)) (node (lf 5973352521) (lf 963872580610506804) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 138004279394403) (lf 1876069) (lf 1876069)) (node (lf 141304358953183) (lf 1022435876628267088) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598023) (lf 3440941) (lf 1153043559927758862) (lf 598023)) (node (lf 11215841098488869093392) (lf 1144046255204073477) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027432081) (lf 9371927874227233570870) (lf 14027432081) (lf 14027432081)) (node (lf 1958125) (lf 972859989528608790) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3277145) (lf 1044943972181000224) (lf 14026940559)) (node (lf 12416639145) (lf 1117010363385823276) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 9372062984415078187066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506789224625) (lf 1022420480512458788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 19327623184) (lf 3383707) (lf 1153030368069730352) (lf 19327623184)) (node (lf 17248526513) (lf 9298077843139431333934) (lf 17248526513) (lf 17248526513)) (node (lf 2072797) (lf 8855473103149164445786) (lf 2072797) (lf 2072797)) (node (lf 17114783927) (lf 140749837197368) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416524453) (lf 963872580610506759) (lf 8560226107782356140102) (lf 12416524453)) (node (lf 1679563) (lf 1135019264605519924) (lf 1679563) (lf 1679563)) (node (lf 108203214782563847118798918) (lf 828739303894351884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249050865) (lf 1152999579327774732) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1006739467) (lf 3473717) (lf 1153025968278323222) (lf 1006739467)) (node (lf 12550856883) (lf 1026916379263352876) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 9298239977124063477814) (lf 5839151171) (lf 5839151171)) (node (lf 7584194661) (lf 846761398985261082) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893719) (lf 3424613) (lf 7674638258362913259556) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 1035953265466703916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885015) (lf 1135030265090900044) (lf 16711885015) (lf 16711885015)) (node (lf 811059) (lf 1022413883576811558) (lf 811059) (lf 811059))) (node (node (lf 55528894341157) (lf 125353386082348) (lf 7969930289725995352120) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 1026943872020545582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114587355) (lf 1135033564967960678) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812360920) (lf 1044959920737026108) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550758539) (lf 963882479503720524) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 131956428636212) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731273498697) (lf 1044959917515800588) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 6494001588452941152268) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 1153042460281896972) (lf 286731)) (node (lf 34637904994319) (lf 1117012563415990362) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027415751) (lf 7896044233139708969014) (lf 14027415751) (lf 14027415751)) (node (lf 132506789404873) (lf 1022425976594284558) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758505101) (lf 3162431) (lf 846766893925957664) (lf 13758505101)) (node (lf 101717107957911) (lf 981884780365135916) (lf 101717107957911) (lf 101717107957911)) (node (lf 2007237) (lf 9298122885732774887482) (lf 2007237) (lf 2007237)) (node (lf 7584210991) (lf 124806918242336) (lf 7584210991) (lf 7584210991))) (node (node (lf 1548443) (lf 3285391) (lf 6789194543922755797030) (lf 1548443)) (node (lf 1432213954964701238) (lf 1116988373152989230) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 104576584825608357357895706) (lf 1035951073959657558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131109) (lf 846773493613166640) (lf 8121131109) (lf 8121131109))) (node (node (lf 127004935774371) (lf 1135002772669693998) (lf 7969930291925018607676) (lf 127004935774371)) (node (lf 15503777987) (lf 9372080992216517935150) (lf 15503777987) (lf 15503777987)) (node (lf 1153045214564942032) (lf 9372081023002843512934) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131228) (lf 1044942872669610052) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3178789) (lf 7674692289463813898254) (lf 1105927)) (node (lf 7010555477762724118670) (lf 139653010219134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065127054) (lf 9298077847537477845046) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909421) (lf 1022408384944848918) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3342663) (lf 855787287454646304) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 1135009369000722476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110882003) (lf 8855464078357723643962) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992464) (lf 127550328954912) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14966513807) (lf 3449251) (lf 7674692308155511570480) (lf 14966513807)) (node (lf 17114325179) (lf 1008908582789791790) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 9298276023513268551766) (lf 16980353243) (lf 16980353243)) (node (lf 8523800679) (lf 846777891659677752) (lf 8523800679) (lf 8523800679))) (node (node (lf 7046766631) (lf 139646432870407) (lf 1153035866567475262) (lf 7046766631)) (node (lf 14027399367) (lf 1035930175722176564) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 675616916563476492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099734106302) (lf 1022439175700070488) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335897) (lf 3408175) (lf 140747554947094) (lf 335897)) (node (lf 11879702697) (lf 1144050653250650119) (lf 11879702697) (lf 11879702697)) (node (lf 15101206673) (lf 1117015865104990262) (lf 15101206673) (lf 15101206673)) (node (lf 1941675) (lf 1044917583902171158) (lf 1941675) (lf 1941675))) (node (node (lf 936845489248256140) (lf 3391835) (lf 140751447654432) (lf 936845489248256140)) (node (lf 136351858475176) (lf 1026940568519524396) (lf 136351858475176) (lf 136351858475176)) (node (lf 9076798001593970114710) (lf 8855401037858544992332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8892402629997261095088) (lf 1022424878559035428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2617548835) (lf 3506559) (lf 8191345257408394657840) (lf 2617548835)) (node (lf 140750240579760) (lf 8486466139891008454702) (lf 140750240579760) (lf 140750240579760)) (node (lf 192420910940246) (lf 9298239996915272777818) (lf 192420910940246) (lf 192420910940246)) (node (lf 2039929) (lf 882808887701962812) (lf 2039929) (lf 2039929))) (node (node (lf 15637881001) (lf 981886982408585274) (lf 1153043564893814872) (lf 15637881001)) (node (lf 1794251) (lf 1080981565829988404) (lf 1794251) (lf 1794251)) (node (lf 135805324288167) (lf 855760901658624012) (lf 135805324288167) (lf 135805324288167)) (node (lf 17249018081) (lf 8559982881516640485388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597722763) (lf 3473719) (lf 140747823382554) (lf 9597722763)) (node (lf 31339638579237) (lf 1144009971319816236) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794259) (lf 9372080996614564446262) (lf 1794259) (lf 1794259)) (node (lf 8389501029) (lf 1022424877887946778) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 3359079) (lf 6936804524210208047140) (lf 1269787)) (node (lf 1548349) (lf 1144039658134208556) (lf 1548349) (lf 1548349)) (node (lf 16711950553) (lf 9150611993433217990732) (lf 16711950553) (lf 16711950553)) (node (lf 2056437) (lf 1022420480646676518) (lf 2056437) (lf 2056437))) (node (node (lf 125905424130211) (lf 138546786959367) (lf 1153040264211398712) (lf 125905424130211)) (node (lf 15369543875) (lf 1135030263077634094) (lf 15369543875) (lf 15369543875)) (node (lf 1827031) (lf 1144046261780856944) (lf 1827031) (lf 1827031)) (node (lf 9445854497302006923448) (lf 882809987213590590) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33538124898341) (lf 1026932871938015239) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 1035953265466703924) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755017) (lf 1022399588314824718) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178761) (lf 8560081960708442816524) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 1153003977508569102) (lf 548899)) (node (lf 91277957880799342247591950) (lf 1144034161180262490) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730823) (lf 8486340043499488362550) (lf 16040730823) (lf 16040730823)) (node (lf 132506789388489) (lf 1022438071222370318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 828759092217905184) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 1080963973643681836) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775721031) (lf 8486484160886587736122) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194343) (lf 124807320944672) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832607387) (lf 3457393) (lf 8560118003799113007142) (lf 14832607387)) (node (lf 12819325103) (lf 7896026214343152943150) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 1144037465016746070) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852564533) (lf 882802290632196144) (lf 7852564533) (lf 7852564533))) (node (node (lf 127005338427555) (lf 102258474123271) (lf 1153035866433257532) (lf 127005338427555)) (node (lf 1646665) (lf 123157516566580) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 9372081032898448162936) (lf 827491) (lf 827491)) (node (lf 9335178535360133824700) (lf 1022431477910601798) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 581639) (lf 3326245) (lf 1153025967741452302) (lf 581639)) (node (lf 8781505959783715618958) (lf 1144039658134208517) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 8486466144289054965814) (lf 62127843418129) (lf 62127843418129)) (node (lf 892971) (lf 1022418280549646358) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 3244369) (lf 999902477677985824) (lf 2214731789)) (node (lf 66524279136297) (lf 1080976068271767596) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610110881943) (lf 8855473085556978401338) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419363505) (lf 17181925408) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122056126677134) (lf 3375485) (lf 7305766433879904206896) (lf 122056126677134)) (node (lf 12819341497) (lf 9150422825756193669166) (lf 12819341497) (lf 12819341497)) (node (lf 15101305037) (lf 1035951074228093018) (lf 15101305037) (lf 15101305037)) (node (lf 7986798647) (lf 1022424879901212728) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825606697) (lf 981884783385329718) (lf 1153042463637340222) (lf 3825606697)) (node (lf 14564270277) (lf 1144016568389681204) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 76972457984012) (lf 128108474179749) (lf 128108474179749)) (node (lf 17249067261) (lf 140752723837016) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1187975) (lf 3178801) (lf 6789194535126662774806) (lf 1187975)) (node (lf 132503030849681) (lf 1144052852877934716) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353741) (lf 8855464076158700388406) (lf 132506252353741) (lf 132506252353741)) (node (lf 1958059) (lf 124804904779802) (lf 1958059) (lf 1958059))) (node (node (lf 10256632912558071889926) (lf 3539291) (lf 140752387293216) (lf 10256632912558071889926)) (node (lf 33539064422427) (lf 1135026961187029036) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549304248486510664) (lf 1008926176989364300) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 974965) (lf 972867686110003236) (lf 974965) (lf 974965))) (node (node (lf 12013838499) (lf 3490021383) (lf 7674692312553558081592) (lf 12013838499)) (node (lf 4765294659) (lf 9371909855430677545006) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 9372081016405773746266) (lf 15101321435) (lf 15101321435)) (node (lf 13872496543863466033208) (lf 936852083230507068) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959791659) (lf 1080966174210916410) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 123159932780596) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 891789698677653516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 846753699786391564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403045515) (lf 3227961) (lf 6936768489915630878746) (lf 10403045515)) (node (lf 11363716799950966136882) (lf 117653515960364) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698569923) (lf 8412634134196832010298) (lf 14698569923) (lf 14698569923)) (node (lf 8389500973) (lf 990876587061379098) (lf 8389500973) (lf 8389500973))) (node (node (lf 1270064574753816586) (lf 3539303) (lf 8560118002699601379364) (lf 1270064574753816586)) (node (lf 68723570810925) (lf 1117024657037197356) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 9298194953222417596492) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 1022424878693253158) (lf 2056439) (lf 2056439))) (node (node (lf 15302172834) (lf 95666571739182) (lf 1153043562746331192) (lf 15302172834)) (node (lf 15369609413) (lf 9150611976940543574062) (lf 15369609413) (lf 15369609413)) (node (lf 123710025212113) (lf 9150621013826612281444) (lf 123710025212113) (lf 123710025212113)) (node (lf 1007707) (lf 1044939574134726718) (lf 1007707) (lf 1007707))) (node (node (lf 33538124849165) (lf 1135019264605519877) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 1144039658134208564) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 738668410858405902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293449) (lf 8117396131735627300876) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 936826793187606542) (lf 1597575)) (node (lf 97318524510375) (lf 126458870685798) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966939847) (lf 9371783759039157452854) (lf 14966939847) (lf 14966939847)) (node (lf 136905372803273) (lf 140752723230734) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11745239183) (lf 3260741) (lf 936845484885409824) (lf 11745239183)) (node (lf 105015642742935) (lf 918836583665713196) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 9371927876426256826426) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718439) (lf 124807857881120) (lf 17114718439) (lf 17114718439))) (node (node (lf 120958896783500) (lf 3391859) (lf 1153024869840420902) (lf 120958896783500)) (node (lf 1564855) (lf 8486322024702932336686) (lf 1564855) (lf 1564855)) (node (lf 1810525) (lf 9371972927815693402198) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 972874283179769904) (lf 16980549861) (lf 16980549861))) (node (node (lf 8486285992611741450374) (lf 125351036878855) (lf 8191345264005464424508) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1116992771199516724) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 138000521257008) (lf 1876195) (lf 1876195)) (node (lf 14093884496544902529086) (lf 1044943972181237830) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1630343) (lf 3260711) (lf 1153035863346249742) (lf 1630343)) (node (lf 62125695688745) (lf 1117019160485757030) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716465226405969936) (lf 1008926175512969270) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811083) (lf 1022424877619511318) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3473751) (lf 936856480001851424) (lf 5436088337)) (node (lf 11511025036863824265240) (lf 123159664312364) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 9150666026733141884986) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419347121) (lf 1022413883442593828) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581216882830) (lf 3473789) (lf 7674728336952530599984) (lf 999903581216882830)) (node (lf 17248542905) (lf 8043699246124900122670) (lf 17248542905) (lf 17248542905)) (node (lf 15101305037) (lf 1144037465285181530) (lf 15101305037) (lf 15101305037)) (node (lf 16712130775) (lf 1022435875017654328) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879653543) (lf 1144014369366392837) (lf 8560226106682844512324) (lf 11879653543)) (node (lf 15638143177) (lf 1026932871938015284) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 747674510601535500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067233) (lf 639588115048153100) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1646737) (lf 3309873) (lf 1153022669743390742) (lf 1646737)) (node (lf 1466419) (lf 918829986595848236) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056363) (lf 792718203456716826) (lf 2056363) (lf 2056363))) (node (node (lf 14429905047) (lf 3244383) (lf 6789194542823244169252) (lf 14429905047)) (node (lf 94905178115550791936065562) (lf 131956428636204) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495359512) (lf 1026943874033811532) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 974947) (lf 1044959919126413348) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 100064618266668) (lf 7674728341350577111096) (lf 8338730055520019054755)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 1135032465456332900) (lf 1843423) (lf 1843423)) (node (lf 141303956185305) (lf 1022438074309378108) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11745452195) (lf 1135009369739460666) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1135026961187029044) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 1022435872064864268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 140746883858444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 3359035) (lf 1153024869035114522) (lf 13624369291)) (node (lf 34638441930791) (lf 126450682724396) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728709) (lf 9298077849736501100602) (lf 1728709) (lf 1728709)) (node (lf 16175177933) (lf 140747823931418) (lf 16175177933) (lf 16175177933))) (node (node (lf 1532059) (lf 3260777) (lf 7969840206738331500580) (lf 1532059)) (node (lf 16980091067) (lf 1144050653250650156) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 9372026965513663807564) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056419) (lf 972868785621631014) (lf 2056419) (lf 2056419))) (node (node (lf 56628003266595) (lf 918829990555516974) (lf 7969849227131725791292) (lf 56628003266595)) (node (lf 12027736542807803314182) (lf 9150620984139798331438) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345490641) (lf 9372026978707803340900) (lf 141302345490641) (lf 141302345490641)) (node (lf 2056411) (lf 1022425980218163268) (lf 2056411) (lf 2056411))) (node (node (lf 90673421184014633310388236) (lf 1144026464598868044) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1144040757645852724) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807456308923179341512744) (lf 792711606386950158) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244301) (lf 7969840193544191967244) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153035863212032012) (lf 90119)) (node (lf 26941189349415) (lf 1144031962157006934) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1144050653250650164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108608659657) (lf 1022420479036063758) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887797121270128132100) (lf 3522875) (lf 1153049058291286042) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 837769590141796396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007257) (lf 8486466146488078221370) (lf 2007257) (lf 2007257)) (node (lf 1957999) (lf 96763667415072) (lf 1957999) (lf 1957999))) (node (node (lf 14698111115) (lf 3441003) (lf 1153040262869221412) (lf 14698111115)) (node (lf 69823216705591) (lf 963865983540690990) (lf 69823216705591) (lf 69823216705591)) (node (lf 50033349713947) (lf 9298140915524447191126) (lf 50033349713947) (lf 50033349713947)) (node (lf 9224480056518695862450) (lf 140752723427366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88859811120685952352403462) (lf 123156979630087) (lf 7674737350748855124028) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 9372026949020989390894) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191888) (lf 9372026979807314968678) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050675216444) (lf 1022438074846249028) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 106501) (lf 3244321) (lf 1153018271159943182) (lf 106501)) (node (lf 105015105872015) (lf 138553498591356) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 8486421108292781178934) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150634525732254580904) (lf 738672808904917014) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745222795) (lf 3227975) (lf 855785088431357984) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1035930175722176556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1135030263882940474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958063) (lf 124809334456352) (lf 1958063) (lf 1958063))) (node (node (lf 14966546575) (lf 3375481) (lf 8560118009296671146032) (lf 14966546575)) (node (lf 105015911309487) (lf 7527109347266800336942) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709890977997) (lf 9150666042126304673878) (lf 123709890977997) (lf 123709890977997)) (node (lf 8121147495) (lf 1044959919931719728) (lf 8121147495) (lf 8121147495))) (node (node (lf 2751782949) (lf 138546787024903) (lf 8117459209618201296958) (lf 2751782949)) (node (lf 7047094345) (lf 981886979388424244) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 17181925475) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358887647) (lf 1022438075651555408) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 204817) (lf 3457325) (lf 1153049057485979662) (lf 204817)) (node (lf 91882494582086001678942224) (lf 1144046255204073479) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206729) (lf 1026943872557416502) (lf 15101206729) (lf 15101206729)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3293529) (lf 140750776483872) (lf 11879456909)) (node (lf 16711622839) (lf 1135024762163740716) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 9372080998813587701818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419117745) (lf 855774095798157348) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 158331889188880) (lf 3408255) (lf 8560226095687728234544) (lf 158331889188880)) (node (lf 17248493745) (lf 8043744282121173909550) (lf 17248493745) (lf 17248493745)) (node (lf 16980353229) (lf 9298194960918998990938) (lf 16980353229) (lf 16980353229)) (node (lf 16577781975) (lf 140752723574840) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637749925) (lf 963872583899070522) (lf 1153049061244076102) (lf 15637749925)) (node (lf 14698520779) (lf 1144026463994478644) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 17249050849) (lf 8559964867118130970636) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1812045835) (lf 3522869) (lf 1153030366324899862) (lf 1812045835)) (node (lf 12282388643) (lf 1080959575597105196) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 9372026953419035902006) (lf 6107586627) (lf 6107586627)) (node (lf 8389533805) (lf 1022420479841370138) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825475609) (lf 3457381) (lf 7969786163542802956324) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 1080989262411497516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509769) (lf 1144037464345657420) (lf 123709622509769) (lf 123709622509769)) (node (lf 679987) (lf 828753597545512998) (lf 679987) (lf 679987))) (node (node (lf 88253503491431971867082756) (lf 126450682658823) (lf 8117504242315940200504) (lf 88253503491431971867082756)) (node (lf 11953940561512800755716) (lf 1035951071275302958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1827035) (lf 1144040764222718054) (lf 1827035) (lf 1827035)) (node (lf 9445854497302812360888) (lf 140750105632828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 837765199679471754) (lf 981896878013235276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625468997) (lf 136354475212852) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642343) (lf 140746884407308) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 1153012773467504652) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 1153049057351761932) (lf 548875)) (node (lf 34637770711055) (lf 1135026961925505114) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966989003) (lf 8043618185729653817398) (lf 14966989003) (lf 14966989003)) (node (lf 136904835915977) (lf 1022431474152505358) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112159850864778) (lf 3211583) (lf 1044925280483049504) (lf 112159850864778)) (node (lf 105015777091751) (lf 123157516566572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854691524) (lf 9371909862027747311674) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523735143) (lf 103360737280032) (lf 8523735143) (lf 8523735143))) (node (node (lf 1810587) (lf 3375473) (lf 8191147093527231856678) (lf 1810587)) (node (lf 1432213954964701230) (lf 1135002771930906670) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 104576584816600607743361050) (lf 1080987070233444438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121131061) (lf 1022420481317765168) (lf 8121131061) (lf 8121131061))) (node (node (lf 100617059377319) (lf 1144009971319816199) (lf 8117504244514963456060) (lf 100617059377319)) (node (lf 127008023044291) (lf 837769590141796404) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153045214564909264) (lf 9298276037806919712880) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 9445872513900345131196) (lf 1044959921273897028) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 122887) (lf 3195173) (lf 8117414147233648443406) (lf 122887)) (node (lf 8781505959783715651750) (lf 1035953265466703879) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978770662473870) (lf 9371864823832450269238) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893027) (lf 792716004433461270) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 3457357) (lf 882808885621522464) (lf 2214731791)) (node (lf 1515577) (lf 1144016568389681196) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 9150611983537613340730) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992432) (lf 127558583386144) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14966841495) (lf 3473785) (lf 7969840213335401267248) (lf 14966841495)) (node (lf 12819292335) (lf 8412553062806469427246) (lf 12819292335) (lf 12819292335)) (node (lf 1810651) (lf 9372062999808240975958) (lf 1810651) (lf 1810651)) (node (lf 8523800663) (lf 1022420481854636088) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288670245) (lf 139647037456436) (lf 8117540274411494113342) (lf 3288670245)) (node (lf 14564270279) (lf 1080966172666970164) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 1022399588180606988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9445881521099733975230) (lf 1044953867785887832) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598041) (lf 3440943) (lf 8560027923010472411158) (lf 598041)) (node (lf 132503030849705) (lf 1144050653854679160) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948497) (lf 1135030263614505014) (lf 16174948497) (lf 16174948497)) (node (lf 1958115) (lf 1044959918186889238) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3440987) (lf 140751984590880) (lf 1812127763)) (node (lf 1531963) (lf 1035947767908483116) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 891802892817186852) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2886000675) (lf 3539327) (lf 1153042462697816112) (lf 2886000675)) (node (lf 140750240546992) (lf 8855401021365870575662) (lf 140750240546992) (lf 140750240546992)) (node (lf 192422991355994) (lf 9372026973210245202010) (lf 192422991355994) (lf 192422991355994)) (node (lf 66527500640313) (lf 1022424880169648188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8560118009301034123428) (lf 123157785034759) (lf 1153043565162250332) (lf 8560118009301034123428)) (node (lf 1663115) (lf 1117010363385823284) (lf 1663115) (lf 1663115)) (node (lf 128108608413863) (lf 1022421578413490188) (lf 128108608413863) (lf 128108608413863)) (node (lf 17248952545) (lf 1153006176397639692) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10403029131) (lf 3522871) (lf 6493992588950267789338) (lf 10403029131)) (node (lf 33538930286629) (lf 100059182432300) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 7896125300132025040954) (lf 1728707) (lf 1728707)) (node (lf 7315693645) (lf 1022431474957811738) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738707987) (lf 3408231) (lf 7010591500505180471332) (lf 50031738707987)) (node (lf 33539064504365) (lf 1080990361923141676) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711885001) (lf 9371972922318135263308) (lf 16711885001) (lf 16711885001)) (node (lf 2007267) (lf 855775195309785126) (lf 2007267) (lf 2007267))) (node (node (lf 11275640994) (lf 139646432804869) (lf 8191345261806441168952) (lf 11275640994)) (node (lf 13758963909) (lf 1144037462332391470) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 1135043460572610680) (lf 17114587351) (lf 17114587351)) (node (lf 9445854496202495295672) (lf 1022424880303865918) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33538393350181) (lf 1026932874287022156) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 1080989262411497524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500754985) (lf 693632414584619022) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 1153018271025725452) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 1153006176531857422) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169870) (lf 125359358771207) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 8855274924974350483510) (lf 14027382927) (lf 14027382927)) (node (lf 132506789388457) (lf 1044913185855660046) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1215997189231337478) (lf 3178821) (lf 846773490995822624) (lf 1215997189231337478)) (node (lf 105015642841255) (lf 1116992771199516716) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 8855419042361449857082) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114734831) (lf 107758783856672) (lf 17114734831) (lf 17114734831))) (node (node (lf 1548429) (lf 3482023) (lf 1153022670817132582) (lf 1548429)) (node (lf 1564859) (lf 8043600166933097791534) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029609626) (lf 8486529212276024311894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980582645) (lf 1022424879364341808) (lf 16980582645) (lf 16980582645))) (node (node (lf 127005875298467) (lf 15032811525) (lf 8117540273311982485564) (lf 127005875298467)) (node (lf 4899528773) (lf 1026920777309929524) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 137998105337868) (lf 843875) (lf 843875)) (node (lf 2089087) (lf 1022435875957178438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3162407) (lf 1153029266276384782) (lf 1171591)) (node (lf 8781505959233624260750) (lf 1144039658134208519) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 9150548930943806783542) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 909411) (lf 846759199962005526) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3260753) (lf 1044938474622779424) (lf 3288473613)) (node (lf 66524279136281) (lf 1117004865827602476) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441649815) (lf 9150620990736868098106) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 747687704741068836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122058542629014) (lf 3391869) (lf 8560145030894435418160) (lf 122058542629014)) (node (lf 12819341489) (lf 9297996778346138517550) (lf 12819341489) (lf 12819341489)) (node (lf 16980386013) (lf 1080987070501879898) (lf 16980386013) (lf 16980386013)) (node (lf 7986667575) (lf 891813887933464632) (lf 7986667575) (lf 7986667575))) (node (node (lf 7046832169) (lf 123157517230134) (lf 1153049060707205182) (lf 7046832169)) (node (lf 15638012101) (lf 963882476215304244) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 124803965255692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969585) (lf 1044959922884509788) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1384583) (lf 3211569) (lf 7010555464011580047382) (lf 1384583)) (node (lf 16174686377) (lf 95661001654316) (lf 16174686377) (lf 16174686377)) (node (lf 123709085556881) (lf 9150611981338590085174) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859787) (lf 738675007928172570) (lf 1859787) (lf 1859787))) (node (node (lf 10256777027746147745798) (lf 3195229) (lf 140753058463776) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 1144034160575987756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1549287205854838808) (lf 8855419052257054507084) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 958563) (lf 1022435873675477028) (lf 958563) (lf 958563))) (node (node (lf 11476983971) (lf 9060122668) (lf 8117414170323392626744) (lf 11476983971)) (node (lf 13356277955) (lf 1008926174976098350) (lf 13356277955) (lf 13356277955)) (node (lf 15101321431) (lf 1035953273654001764) (lf 15101321431) (lf 15101321431)) (node (lf 136905775456441) (lf 1022431477239513148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959808043) (lf 1116994971229945914) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921925) (lf 1035947767908483124) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 1022425976460066828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 882782497342226444) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11476787339) (lf 3277113) (lf 1153018271965249562) (lf 11476787339)) (node (lf 11363716797751741530148) (lf 119852807651372) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564352197) (lf 8486421110491804434490) (lf 14564352197) (lf 14564352197)) (node (lf 7315497005) (lf 1022438072027676698) (lf 7315497005) (lf 7315497005))) (node (node (lf 1270064576834265106) (lf 3178857) (lf 1153022670682914852) (lf 1270064576834265106)) (node (lf 1423171021246464044) (lf 1135039055815114796) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 52233044189267) (lf 9371981929517390020684) (lf 52233044189267) (lf 52233044189267)) (node (lf 2023651) (lf 891803992328814630) (lf 2023651) (lf 2023651))) (node (node (lf 15302197413) (lf 819750798753185838) (lf 1153049060304551992) (lf 15302197413)) (node (lf 1026932878649893058) (lf 9298185929530488422446) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345490653) (lf 9298194966416557129828) (lf 141302345490653) (lf 141302345490653)) (node (lf 1007675) (lf 1044959920871243838) (lf 1007675) (lf 1007675))) (node (node (lf 59927477723173) (lf 1135019265344110668) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1080990361923141684) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 1022407284896333838) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326217) (lf 1153022669072302092) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3277083) (lf 140747018076174) (lf 1335435)) (node (lf 105015240155303) (lf 131956428636167) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966939791) (lf 7896125297933001785398) (lf 14966939791) (lf 14966939791)) (node (lf 136905372803241) (lf 140754333843470) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187983) (lf 3293509) (lf 990888681219162144) (lf 1187983)) (node (lf 135802505322647) (lf 963872580610506796) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1026943872825851962) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958119) (lf 124808529051680) (lf 1958119) (lf 1958119))) (node (node (lf 10403111055) (lf 3424627) (lf 1153025969352065062) (lf 10403111055)) (node (lf 17114325175) (lf 8855256906177794457646) (lf 17114325175) (lf 17114325175)) (node (lf 68725718605901) (lf 8855473100950141190230) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072821) (lf 1022435874480783408) (lf 2072821) (lf 2072821))) (node (node (lf 8486322021408760414342) (lf 126450682724359) (lf 1153042463503122492) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1135007169977434164) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 138001326563388) (lf 1892579) (lf 1892579)) (node (lf 14093884496544902398014) (lf 1044959921408114758) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 139271) (lf 3309863) (lf 1153040261392826382) (lf 139271)) (node (lf 62125695688721) (lf 1144040757645852677) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432137) (lf 8412697182392592056374) (lf 14027432137) (lf 14027432137)) (node (lf 811051) (lf 891795196235792406) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3178841) (lf 990899676335603744) (lf 5436219409)) (node (lf 94300641405253634983526424) (lf 1026938369496236076) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 9298239979323086733370) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057660081) (lf 828752498033885220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 158331889188880) (lf 3506557) (lf 8560172052492199690288) (lf 158331889188880)) (node (lf 17248542897) (lf 1008918478394589230) (lf 17248542897) (lf 17248542897)) (node (lf 16980386013) (lf 8855464095949909688410) (lf 16980386013) (lf 16980386013)) (node (lf 16712130743) (lf 1022438074040942648) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416524455) (lf 1144014369366392839) (lf 1153035866970128452) (lf 12416524455)) (node (lf 8560262142083443769540) (lf 1035940071326974004) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074083391570215076) (lf 1022408384273760268) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224751857) (lf 6493893502061884063756) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1646761) (lf 3375413) (lf 8117414151631694954518) (lf 1646761)) (node (lf 3691421747) (lf 963865983540641836) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609772716176) (lf 9298194941127789690934) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1663147) (lf 1022413882771505178) (lf 1663147) (lf 1663147))) (node (node (lf 117659959222406) (lf 3318163) (lf 6936768495413189017636) (lf 117659959222406)) (node (lf 94905178124557991190806554) (lf 136354475212844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1549304248486395928) (lf 1035951073288568908) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 974931) (lf 140752723410980) (lf 974931) (lf 974931))) (node (node (lf 1351717) (lf 112159246352428) (lf 8117450199120411656248) (lf 1351717)) (node (lf 11953832472922519257092) (lf 9150566940944269787182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114603743) (lf 1144039664711090276) (lf 17114603743) (lf 17114603743)) (node (lf 141303956185273) (lf 999902478013808700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550791339) (lf 1144016568389681157) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 1144034160575987764) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 1022438071088152588) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7453250302387237781643) (lf 3391803) (lf 8117423161029972967450) (lf 7453250302387237781643)) (node (lf 34638441930775) (lf 131948911951916) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 9371864826031473524794) (lf 14832836805) (lf 14832836805)) (node (lf 16980484325) (lf 90166597550112) (lf 16980484325) (lf 16980484325))) (node (node (lf 1794203) (lf 3309929) (lf 8117414159328276348964) (lf 1794203)) (node (lf 16980091067) (lf 1144052852273938476) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278171) (lf 9298276018015710412876) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056371) (lf 1022435873809694758) (lf 2056371) (lf 2056371))) (node (node (lf 56628540203047) (lf 963865983540641797) (lf 8117423179721670639676) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 9298194936729743179822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 9298276031209849946212) (lf 123709890961617) (lf 123709890961617)) (node (lf 2056379) (lf 1022431477776384068) (lf 2056379) (lf 2056379))) (node (node (lf 90673421238059478307651596) (lf 123159664713814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 1117024657037197364) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 1022413881966198798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293453) (lf 8117414146134136815628) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p38830 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f6c5f383cd0212109428b8583069d07a63a580dd054d063632886550d46301c0c6830303d22ec43538b0d06162e7413291f283d306343518c0708460c1c184927c831b063460281e90cea2a02114d25f128507a6322864f084607040dd818d180a47a43518c07117a1dc40de81a50d0e194c32881790f3a250c4a389490fd61f843f18935120a247443587850f06147454082f3176249e45f885950452097438282650dd22e74142828901c60b0c43c87dd118e07a45ed81030a3107a63b884fd08c6190c5f38bcf09b207a40f684e121cd08a6322864f0ca2195421181c103760634602877123d21a1c3518c07117a1e744a187eb126a1e141768a8105e62ec44a587e510a205e41718229161a499493951e98e121c442dc8bf090a71c1426647e98fd2214a0c6c423031a1a8c60388bd8e5a1cc45fc81911739063693a818d084606ec0e0926717e21654343817913461a645ff869f0d4e2fe40d18b0d23d222f42e38bb111e224b4184884f250949f6586818f173922f613282fd24f90636939815908460624586818b173a22f40c68bf90e6a06ec0e0926717e21654343817923d24a142e39289909e4a1e49688f0917b0c0c18288bca50b1a1c0bc927fa4ca2a0293dc1d7042549960e9823b0425108e211927a917b22f45d851e98bbe17849338bf0917b195432882fd05c521fe8f486428847108c93a47a591e6245c45e4423840a1e945ed89a310fe15242a58bcf17ce1a7c21181a0a4c7165c34386530f3a250c4a4894b0fd61f8c3f2890f11e221442e5821304320de431a8091084e10c4358442381ba1d2c18e813b0846027c26584e700c121fe932927f040a1e945ed877502b21a1c0bc89a30d3e1a640d08bff24c621fc320928524b64a02942d26524fe05e40ac87a517b61dd434c820513461a7c0d0926306124a0a931cbff24b61a1c931927d17620c24940527f8e5a1cc45fc8197173921fe17687a517b61dd434382fb1762075c18487a3128e1f8443f82d70dca49fc540528385f62ec2940c7a324b34964109527f83a61dd418487a3128e1f8448286430cea0c04602527d8caa194493bc32905c51e963d2869f17f149c613182d6a4df075c13182de8f4b1e9439692748f4b49cc3d28c050b8249940a886a924e249dc384871124de2fc2938c7a5180a1dc493281590d0e24d43f589430d46301c3ce927124f71a9c58652778b821e94602927b0a92199c354859724ca0544343817924ee49bc5f885e10b8e23b43f588e1121e49f293bc6670ee2194c32886f124ed49be327864524dd49ee2cb868702f249fc5f8927b0bbe171c47887e312921e6c93a527f8f4a301434c8bff0cce165c34381790bc21c442e388ed0fd62384487893524fb16b433387710d0e1e1435781ef150149ee93281510c9e191493cc7210b7149de289851d0f0549d63518c068f4b165c932815902a21a1c0bc87a50b8e177c9338bf10bc249ca933c64f0c8a499a938c6550ca249c23d2c8f10fc625243d252738d322ffa938c30306122ec408482ea8f4b1a1c32986510c9e1914236871f0a5a1c1c311878d0f4a1524603879b8ee61e6a937c5b923e216fa936c4310d5949ae29b92698e3e1e32933c71d0b71499635389a30d3e0672931c1d315014986465925f928a24d292ec91710a1496e11d8a80a4b3214448b894aa4af1cfc163876aa4ab0b0402988770fe724343f950cb8376432a238c03b037a087c0cd40f99266209207bc4710a2903ce07c800b01ed002605a813e800f001c00480f2a3ab1d248ea52518df61c1426144ad895a12cc383524b8b9e0ec492550cb82a205c2860d25121820e7c865525382ae079a928c3a7074642f2927c69f078a1982925c03b2495493600680010362059a925c19f00460e4a924c03d07620182923d0d70d56433284cc33d068e4262922c3bb0ebe1b04314482f926620ba921c03b00c149060dd803b02a2067a91fc03b037e018291ec03b037a0682451c931114548ee3bd8739247511462288060a4771a9419187aca4730b2c03052378776018291ad2330f1624d43f5887d12360b5c31f86e8a46718bc31a86e905ae48c648f892d110148be276858aa45b11b4915c525240f1df42a99206a4531a9c2174107820e0092913c94510f948963b982630e620b7c8fe879ca447063c1268234a4431f844a3521f83c607948ebd1d70a3548761c58024a2f345e47fc83e322f5486e0548232a4331dcc184869303ae1e848fe82daa3eb165438a867123e9485e32682e2a42b037426352138efa14bc90945318efa14c490952118a6603fc3bc9210a42703fc908c567079a145a2dbc59d0b6d483e17282e70de619343ca520d81ba04da905c0a9027148262a287908ac31df42388561240f0f3428952058efa11c42b083cd0a35480e2ce83750b7d4806389867505ea1e128ffc7730f3e1e8436a862d0f0947f64a391fb927221fa8fcc26105ad47de2a2878ca3eb05942d751f385f60b8a8f8c3b70c5147be3b988cb119a1fac3f08935128e1e0c316879aa3db1dcc34981d30f3a47ae321894723d324e448251e78e1619cc3c251e58ef61ef419287b0a3c7098c16e51e184ca09a40cf51df928a250a8eec71f0f29476e28c870505d1476628c91d788ea00928eac59f0d4206642ee51d38e8a1eca311c52d0a251886310805f0c45) (ReplayFast.packedGroup 6 0x6345d887730c9a1914478879b0f424b5c39187310e5e0c0c1848bf9173a2f3c586819901ba08bc1a382aa91e34a9c603818d17621dcc3318943128a24d447892f397861a0c89a8a8105e63012478c94b122e24249538c070d164ba45ed818d17621dcc33183c311e2301433f8bf1150216540ea8642a5e306345d887730f361e8496b830917f24b6c58652ef928621f4976c7730f3a1b8416b52e988da192c324856725d14bae5ed864b0c9211b4974c52f0a254b9e9138934a5cb1abc11c822ea5c7192c324851d01fe145a970c6490c8a0cc48e952df8eee198c3c492dd85e62a02482c7b512094b6e3978731179e415c5ce52d985f64a7a96bc72d0d1e1e6a96ac6570e021462907c3cd0cc11f8e3f1920ea5a71bcc13492d1891e0dac01252cf8cf61f143c752cd8d0e1a3c965c23703322fe2964c44308514b1e1e28400a58b0edc03051db878e11b42958518a3b31dfc8ec82e923b609a494652178efe1e443c986f3242d20664988818831b2f9c2ae818ca58705041cd92c190524afe3f98052a3b31dfc32f81e303ca476295ec82710eb249443a52bb85f649d295cc2fb256f03f494f487991be21e2253c463094d4ad6270858a8fd71fac42152b38cfa1b22958c68b0f354abe34d86cea55b242432152ab8d3608ba945c7430f5524de3bf870504d24a2c28d47e18fc224da463c775078619cc46352a98fd624d43c2529f8efe077c18a82e6a4ff02a4215527786ea100293ac0fd221d487e220858891972514465520f8eea1434285863924fd48263b987a0a3e72f3c82bc39123a9241617f877f119b1c7c90448af8efe483a428c6970f611f96398879e8fc71dc44a189470fd61f8449a88cd0a1a142c31986d90f05063618b818d0cbe1dfc07e88ae831b063407e877f20ad132e3bf826524ed063607e81df161a132c5ed8775031a2414603869305f6443c5ce873106161e8c4a4894b0fc61f944358851062e077c5868905180e443c5ce830b0e621a4c0e8877f05ca097409b813901a602441438217055e08e41a4510f8efe099419482e4920b077c5868a8103c619540c6877f13460cb442691d30f621bec3a08b9d05ca2fe40d1817f0f760d145ff823b221d11be2378024909b1dfc19687b289971dfc4d181090a36145c382851d243e06343bf82eb05d20c0c196832b05da301c58687730d261e844a187eb126a0bfc6028a810cea1e220c6cbe70996077c5869275180e1a4c3b98a8103ca078c32f86590caa07442a489a3062e47cc5ed854b179e03f409c8137012203745ce802506164a7c1c5821b084a213422584410fc22ffc5e18905031a19ac1e18eef0c8547ce3bf91f2a4eb132c32a877f0632152495387b0a3e704248eb44cba4ea132c60385490efe0cb43d986fb23e549d62659274a54f1ef45f3525b8e96037415644cb8efe0c5c92d91f2898b132c37c84c4a4c71a4c3b9873106161e7292dc9a304d24a3c07e8705254e2f3c1328b9d0e6209a418b87730a92268c5f392a9004a0e2c928813901522c3418592ab084a1a7c34c8bf917fe05fc92d9262a55709945ce830b0e06106c2258585253e2ffc0c6911ea553152418b80a502714a9e2a4877f0a964a9c28d8bdaa54f152c0848bdaa54b1dcc3c1822925471dcc396868f0f39172e2cb85caa53f05e40bf929f17f14a862cf869f253f0e443a385dca53b13842c4529b838206ec2dc52998b3e168c0ce5297a3d61e6a94ac7eb1206190a469c643126a251448147e78fce234a949c93911994a460a881bb02dd4a3e1e783cb00494a361e9928b87a20092910d22111994a162f085c6a5034a1c4a4527f8dbe1e6a93ec5a10b46009289ac6830d02301493f8bf0a0af0c5c457c2fb05cd212e48b88ae8a77252c3cd44238a761a0c3c9418d862e108c5fc927d03a2197c0ef81e303ca2a04586823b0cd6167c345818d02f2268c012838d20ae17542ef86af121e1fac4258943042a024421785490ada1e6c3978bcea0af2c343b9817913461c8c3a38749179e2e740cd830b037a44d494080df093e415a93ec6a90efe06344d182fb05c60b9c93e86fb0e0a05640de92790b3e0f2c1c6835b0cc217541db85b10c5549f63bf82e304ca0b9c0ac86fb0b3e06344d1927d0baa070423a819aa4ff1c443c2527d93460e3493cc105004949ce49b89391221499e8ef890ea3d319ac93286af1096251448748f187861dcc463c9470fc223344a187eb126a147c3c186d90a1113f62cf84fc917b1a2c3eec7730f3913f6325927888471f742e089a3084647843bf84fd03be47ca3eec9a30b82108c27e91e10efe06740ab91f289fb0cac19481a088471cb43458773031a05e40de842308ea2c343ce894b0fca214493f44758152077c1958232884706f40c6830308462c3405481df0465108e18181bf037a108c60282fd0691108e0df830306162e7413281e9179e017c39685c10d161dfc0c689a30cce108c3f5890f0fba23c43f189490f3615242a58bdb079a042427e851b08ea0e4a3eec72d0b2e1a2c3b9877f031a05e42e5837909fa2f6c2a584630f36251c4a587e10fca233442887dd0782197c28880ed05d51f760c681791502074c11d86b1042a10c4048842889fb0f342b38425150210c411d86b088470c0c0df81bd0e5a165c345877f031a05e447689430b961e6c1bc85490a96)) (q (ReplayFast.packedGroup 6 0x1e0e3b887828f171dc43c547898ee21e228f3c77123cd488e18d92228f471dcc3d1450d8eea1432288c7750a2114263ba85088a1f1dd428745ad8b2a16b22d7c5950b5d1dee3bd936aa69b1dec9a653458b3e4d129b9c67d26e521463bd8850a59f1de4967528b8ef64a2a8eec77923b923363bc88cca537167494d44758d4e11d2211c779084503de3be80f6a49707049255245839a49120cdc03b0335067601d819c833f00ec0cf41a38076068a1c9c03d07251ebe3bd87ae8f5b1dec3d647b18ef61ec23d5c77b0f551ece3bd87b2a3a71dec8e941a1807606828f0c03b23c1145e3be85168a2b1df428a42eb8efe0baa28dc77d0a35144e3be85128a331df428c46238efa188a3c8c7790f2105762d1815c86b716841ad45dd8b3e177206fc03901bd16e62ce85b88b7b16742de45db8b3e176a2ecc59f0bb1175e2cf85d68bab167c2ea42e38efe0b8a172c77f05c90b9e3bf82e685d31dfc17452018ee248022ddc59d0b7516fe2ce85be8f2b1de43ca47938ef21e4a3c7c7790f1d1e363bc878ca7231dc49c8538d8ee24e328edc77d23b54b563be92d4a53300ec94c523b8f7248ea9d2c87905814e8e0f981ef1fc51f4e3e98016a7431c6c3b3407980f219829cfc3930b420d64383539d8cb207940f18707273711cc01253998cb2195c03f927ca72f0a9409782a8a72b1a3c2e353938dde1bdc3b253918eea1ddc64d538f8ce205940fd538d8eea1dcc6aa538b807a13129c4c72d0e5e348a90ac55924294e1e81a820b223d4e1639e871b270713943b4476f8d261a3c5bf476d8eda1bac3b75381a6fa16429bfc3cf014a01fa9bec4f100c14dee38d846d0e0d4de61648060a6ef015c00d8172a6eb00e401d82aca6e71a6422186cea6c31c6c2778764a5d31a649744887910e22549b052a98ee24aa292fc5970d221cd492f534b8e7e4d2a92fc17f0b8d21f63b8925e8fd71fac43e53718de212bc3b45289a512084a9b7c59511c2217c2d682730bbe0abc3b3536d8e2219b43c2c7710f094dae39c934ca6d309cc0fd886590ca211e48b8846a6cf1a64225842c8f0f1dc43c351f983ae47e2977c69908961b3a285c4630a96142a92fc78524be4bba9b2c54b0f354aa6954887ca6c71ddc0eb830505ad4d864a792a2a6bf09cc473c8e7122e21929aec1fb26b723944968844a6b34974441491f925a118448f5231a4621ba29abc5570b1d4d560b28ec4a6a7069c782531ba636014a9a8c053263602229a7c2c706260a929a6c6970f594d2e163831d05494d26163831d069d4d1e34c844b0d914d1634a85d6a6871a6c12986caa6830b1c39f8766a67f1394261533d922e239a99dc55d0b1d200e01789311006024a99cc829028d4cde34785c4a66b20ac21d47f1924a1fc4029482b91720504449882aa66710ec96fd2df00a54cc6472892d12754cbe10f819ca65b12c425b813aa65722fc407c931101d247649c891d0dd14ca617882f312ad4c9e0a09301a6022042992c51f19cd4c8e1788aa2a6432a1498fc2f1155d4c761d084dea6374bec3f748c39186249498cc82702914c5e6b993159a76152c68947fb827e03e607c87faa6271174030531186162cda97acc1b25ea31b2987c26104c62e7a986c94910d724b4435530b8e2a4c26496891f923e1ba2430c93910c14c1e49288c2a60b208c981c93110054c064928826a5ff23cc44152fd860a31b23d2c733094a1e942e252fb92661fea97cc0c300c14bde18392f586122c8a979c037007a10a2978c3b90ec94bae5d582f515494ba622786ce9417282c03047f380a61fcc46252dfa5be1fc2971c3a501d2137c21e92e191864b7e49288b4a5b700dc11b4831924a20c2966ca3900c14b2e1a08766a50b03140305271889e0182935c25904ae0182934c69b046547de3bc854523b947ce443889511a947963bb83070fc914b63be852d24d144d63bc926a91771de438f91f68d771aec0c68bb08f3324b445d462388da188a35dc799180a1aec32483011199250e345854b0e5e4a5a484c0cb00c1240e44a88868f331e6454048f3922e23ca3d0c55f23c91e663cc8945126a0bcc3bb866325be44d45e1851f17ce2f6c2aa92e28f331e645ed85670f324baa3cec777060e49c23ccc87d03aa0bcc3bb86bb0c9219143cc8c070ae21ec4970830324e22e723ccc1d50eee19343ce8303060e0c245ce8b0d0f3202a4966479992060c0c4a188ed0c9a19143d08bc30d0219f45f88bff0b2a02a497882370f3205e40cc928517f11e86331864d0c8a0f0c321859701524b2a3cec1d505e621f43bb82d704c62e74370894325464bbc3cf8bf90d26152c8f98b0c8d77198c326864b0c8a4a9c6038773031a2ec49748bdb0f3a2ffc35d867d0d7a19ec33c8bc3150230145f883c303aa147c2ca92df127a24d448b89451212250c32186930d1e2c345fc92db015210ac119854906061e7a3ced2a7180e06345d887730cc61e744a18945126a4bcc3ce8943128a24d43d08bf10b2a252c48b8909254e301c34592e917b606345d887730cc60f0c32181d515011e869748bdb031a2ec4340867f1786301428f92de8f3b4a9c60387a10a924ba45ed854b179e2f9c97a868b0ee6192c322879d25461cc45fc8b9d07220374212858509894bd60c68bb106060c1c1848b9d161a0374478c0a902751e869538c070d16) (q (ReplayFast.packedGroup 6 0x52c60328094a95b024ca568804a95f033c07a80d710222072a56d2fb01094bb68ef922725d952ae38186f7055152a636e86e5294f1f74a52d1fd05ad528e1e685670a3552869cd921d0985527e0e18172a93b07140b8549b8e7e0a92a4cc0e1290e033c403881101ad525e1d280bd26655256036808ea92723943a954078a96501aa48c54b1a65523e31687dca3d31cdc13191e8a91b4cc42d5548b8dc20b5aa44c0cf01a9521e0348092a90b204406a5483874a3ea296fc1a725bd52067cb8eff0b863ec2a3fc7ef11be1802a3ec72d25464a04490547b8df651e638284c6a4670eac919547791ca2522a3ac14d02cd51ce38892a4a8e31a7c0cb85dca8df1a4c3d1546d90c609d2a35c25f284d51a60d992bea8cf2f946ac816515b95196392879ea8c703b4174539da73a0b8aa30c6730f11517e12f8286a8bb1c94a1e545b8d3e1d1c1c885d4a8b30ef4315545782ca1c542d6545584be4c22320c64105bd514e18982c705f60d2aa28c2f11245513e3499208a88b1cfca22488b858e0d2a17cc2f911161f6aa26c7272611512e133819ca89302d4044544782ca09ca55ac6731569511638d82c70ed1510e2768764a88310c4214543f8d461ec2a1ec78304521e7a9ffc69f27fd4a6e38c929aa8531c4c33a9428a87719cc67054398e721ebaa1bc06d004950d633a8782a8671cec2ee54318d262deaa17c7310e563642a16c25f0e26509a9e1c673278547be8f787e2956b19d455a542ba502497aa14c2f50f15509e2cb8735261150960f282e6a847177c2eb54218fee24d2a0fc0bd25834b0409f541d82fe4462a0dc6370f3550662369410a82f1a8c3d95415871a0092a09c345045d50461e68512a81f0cfc3d9540d86461ecaa05c1d504c20b7296fd2df087150263f3894d0f3d501e392870b0c6550164a387e10f05500e33687110f05151e2a38794a8031d1c1c8846b09c2130a94dc73b25354ffe1c88424a627181498947ab8e821a743d553f5862a4f22319d1ef0a1218cc31c878304521e6a050d3b1014208ca94dc6050baa176c32286a125364fd40cd53fd899e1d429fdc2290f094fe60aa816ea3b3040c17d91d8a7ef031411953f582a216e29f9c1c10c554fc6235848e8137078404d823286c3229444c8360a7df07040cd53eda52614229f5c37908494fa61af889300a54f9e33f871d0f194f963a893e391da249a9f0c54308010dc634083710b6d4f7e48e8946a7bb077c11b53db8e3613bc3b453d98fc224a29ebd3d10ec94f561788c16a7a711342c753d1839a18929e7c70d0bc61d4a9e6c233046a07740cf53cb835a1fc29e4c1df05c54f1e9e1850ca6271a0498953c58fde217412451cda39a47429e1d2610f154f061e6846d0a5e144a9dfc30111994ef63ea8804a777203c3ef53b98a6a0dd423584e10e42123a93bc441078a1a0429a9276a76f1a0493b53b586021e42211c30108454ece276876ca76309441268060a75f19fc45d452b8a5611b428953ad86461a943d853ab84c20b7a9d4c6730f054cbe340932ea6e31a0c38f9370a74f1c2c9cac6730a3e4dbc9308782a6f7098498453718a8e1e329b7c4630a3e4dae1e18508a6a314a428952258e8615ac912534f838605da99bc1cb0c494cbe390931386ea16da125c7ef10ba092a971c3010f1d4ab60eb82dea4df070c0b75265839618a291ac739244912963cc84a4884f194c21351cda2ea1d3c8e6523386ae0e4a912c6a30f55485638a936ea3f3009c9a849438ee6250a8f4c77124691e962cb87a4a3c7116c98951d7847647a24a2c77d23ad18c63189232927302f49714933860e4892498c597272924b63a5921492571be49b849258efa4dea491c77723f124862cb9336923700ec997491784ca4d3a285c7730a1524563469264921b0c1493747e58ee61f922e4c5970b910b6e3bb82da8b5716542d545c58b2e17120b4c02902d105ae014816a82cf00a40b3436580560d921b0c02b06c10d7e015835e86c700ac1b14087804e021a041c0270105021601380848113009c04440d98062036206bc03101ad036e01880da81ab00c406a4095805e0252049c02f012502660178098812f00bc04b41838066060a0c2c033030906060198180830f00cc0c3436780560d9a47ec77723c50df601a837c86ff00d41bf437b806a0dea1c0c03507011e7e3b9879e8b8f165c2e348e39272238a3fbc9450fed23b64a288ec8fb324343ec489d921a227241ec90d107923ee48688fc90b7243442d4809921a202245bc90d116d22a648688a88faf24943eb48a7924a23ea44dc925113520ee492883a902324944084895924a229a437c89510dd219e44a886690932254424490b922e4ab2480c91712292396496892a90c724b443148a1925a2392449c893114123fe44989009193224c46448b9912622e2456c8931159237e46f88fe9123237c448488b91be222a42ec8df10b920fe46f883e9067237c41947d592661f5246bc93311ad22664998898903724cc40d47d392621f4a46dc93111b52236498888c906f24c441b46e992461ba2483c9210dd11fde48d86e88c87242c32147f5920e190a029c7f700a51fbe3fa80528fdb1fbc02947df8fda014a00bc7df002d1f663ec80168fb71f6c00b47d78fae005a3eac7d5002d0b5e3bb82d685bf1ddc16f42d98eee0b6216ec77705b9) (ReplayFast.packedGroup 6 0x352ad1c1a7029a05aaad0c1cd038a16e2002c8a9257e00141bd559f81764b0291bc0cb246d567601583a1257d566e0348094ab33126472748e38b5a238c477407580ea49f2a4cc0af2931565e01c803b2955565601c959381f649f2707c0af1c1d56463558e9e99e7178467955858b3a167c5f68bf10bce2fbaac0d5811f1e0e7c7d45353ab0a4d4c76e558f8d861882ac6c293033d562e95f874f10ee0b0aac4c0b52b0f019c04154cb8b3a168ca4f4d278b3a167c69394cb1a3155ceab98bf8ab0b06cc0d68eb8ab0700ac0148eccab030e9c1d18f7eaaff02d405e8dd8aafb193c32b8424aaf755ec79381a91e0955ee0db81ad1dc9286e0198a1b1e094bc61d792f0aaf31b149e855779216220c16e55759f4e1aac7914d1f8b3a167c68b8d210be2347aa74c66529d14cae06b932b09ad55ce2f08bfeaae302b495f556fa6060252ab6c0b500ce1fec041556b8b3a168ca4e5569aace355c2f88d60aacf178c2f38d58aacb489c42f55638b4e3a62ab0c0e101ad557e01a80311c813ed637b87010992104c2634f479f763ed43a78f46aabb027c21555598b3a168caaac1c702e5554646f87eea5e3167c2d084b107253eb697d80829f370fd4725c3b306ed224e1408e2486cf014c44983669c3b0ecc06483f908bd221e18488871245287e2ce859f143a28642f08a20943716742cf8a171436178450f43fb81920fea519c6f70dde0eec97849a19f363eb424c8e4a92d306f40ce487b80de49f238ec71d0f291fce351857123a51d6634587250fb9174e2a58c82808700c402190148ba31fcc26b44db8c8a1934119447791522312021c035006640e481195510b9e17442e9955500861d943b384b70eb1010e70e8e1f0066408c01a90392aa2174caaa85cf12d2010c81f95570536064423b954d0b79010e4b485a50066408ca6c9029006a40e4aa885cf208e1704020804500861d3c2ff88ff11f621ec46284db01be09ec16049698066408ca6c9029006a40e4aa885cf208e432c8109559207e1d3c4d08a3302ca25a2aadc15904d5556601990231c3a387c01a90392aa2174caaa9557053611e43835555806a40e401990232aa2173c823871b0e42536486590292aba4082aa8c033204600d481c80391c3e3874aa882a105360a4c8149555096e12ec9c2903f0e42432caad90212ab2411aaaad0290066408c01a90392aaa1c6c39090cb2042556c823955daab2121c81f555b8382556aaaac035207248cc81480332046387c9cf805f075e0ec49ed903f2a9a411c81b90210b7a5552aadc3b10c4d5566390871b2aaa123481b5557896e037aaa8d551203d136e01a90390082011424884b709b640faaaac74f0b4e28ca44ec89d118912ee25d84c10e0d554e0df819eaaa300d481c803f0082011406f8491096e04fc81f88272a9f4c1c26b554d82a205baaa5c1bd0396176aaa4c2650e920a9aaa3c26903c60b8a9f7c5dd27de1752aa2c5bf038e16daa7cc70d29f1550e1a586c7069154fe35f86b70cc10f4e08483d32a85149e3dd953e878f0f1c2938516aa870424aa182ea87a71c141e955438cbe078c0f28944aa83118c288553f86322142a9ed23900c2187c3b6481f8e621f72404c809103d54ee39f82a6a7874dbc28f93c2aa734fec3cd46d3a4d61b4636986450da154de33e84550d914986930850eaa6b1ee43d6484d8d4615c442655338f064f643a855318b8a1d441bc84cf098554bea8986acaa5b0de42188424aa5723b449a4937927a240435643d38a360f4c49b552986ea1a04a7e552787221d1c26153658e5e4d92a92c4310bbe1ab2a91c5f10ea1548613785ac8a8315048ee551f929223943a8551d9206253c3ee551b8f9e0d3a901c7212405215e05b824501064bec42b55198ea24f8c2e2486190c224a2a8bc7dd0c760b5aa8ac7532a27239448955118e8e1752a87c6030d2a1b22a86c6972515241e485890682ef071c0bb550b84be1fdaa84c3b706ed541e302876aaa0b075416b55038bbe540611c86ae92870f0c4a154ff82a2066aa74c68b0e4a17c4a7487dca9fb110496354f3a9e6252a488c8e31221524ea498948a9f717c42d694f70ea553e62f885aaa9ef238c49454f5a3be1f7248cc849123153ce48086aea9e3123ca77c6f90ed553b638982f10f0953ae933879aa9d3499c356486fa4be05fc47a886f0511539e30f8060a9cb117c062842ea9c7083c0c054e1815e04fa927d24f07251d663b187590bae537e14980de901b22b440654dd83ba0654205c6a1045d100e205864b080520ae05e882b086d536e13481e305d153660df82930599535e01380b90fbd16c62d883f706ed1ae635c86b30cc1230e46184d6a9931d8c1de86270b7e1d8ca6486790c4d53564568816885b0d541af4427884e10b242ec69d0f65091e3f7885d048d534e1af889310015346065845e87f70fec22f54cf81aa00440c0452b878e14aaa66c6450ca6101aa65c5e11a4153263b18628a98f01a440154c5873a1fc2429c74b01ba214c92d42ab8e921a840cc85d685470aac37d82a2890705340238049107e21e44198185057e178c0b5447788ee120c38354c3878a101aa4ac0c1292953062d98172a97f09ec0c254bd852a0a3438354bb82d21ffe41987fea97320c43fe8082a96f13eca5754b580160212a59c281029a0612a56c0652959)))) (q (q (ReplayFast.packedGroup 6 0x497448082130d5e05e4a1156e590661f6a8b3c1dd032a05721ecc3d90d613fd68b383e31fe951563959454adc7031c04756e182fe5b1ab6fc5e70d5d36262f88d88adbb240435854fb8cca53eab6dc3c524fd5b66322865308015b5e34686aeac6f1cec2eb4327864e58dab0bd61700a55b562ef815f0b710e3e01e838f00495b4e2f08d8c8817066420556d18bce35e2b67c039006e04eab66c5bf00be0edc0b785b8ad9703f417356c981fa0b92b63c7270d12179c2e393e30ea55b1633581fead87157490545bf8b7e55140b7432984ca0ca4175527f8d4e49fab60c1df06560baa9f6d36508c6152c9f68946ad7f075c131817f050a084c92e886cad7b4cf448085ad03de1abab5dc1990e920aac15285df055e1d4aa81c6a1045e540c2eb56b9813e109ab5bc1dd03260572b5ac63b0fb94c4e33687110b59115e1c893ff26264a3a228c45708a15ace33285f1267a2404a5883e10d595ac62f896a1a9261d62944c17f25125a82abbc7772aed53ce34586650eb217c4a7952e58d420aac0cc85df25c95a2e49a863b2d155abe38a85f12d394f1e1e1851f278d5456a8a86aea9ef19c438a85f12d3a53dca2b56ad8be25aaa471c6650bc2238cb5056ab86165a74a3b8758ad530bd40e9823b24024e3cb53c84912815a969fd87dcad4753b49739450ad43178492f569f86420d32a82c26105de5412b4ec2b30e561d4aa9ec7cb2a79539e30e94e6a94315b4a50539d8efe4e72969c70525a547ae3b991eaa80b199ca02568d8cce5a32b4dc0e91185572e1cb95ca8407069c10155ab835a56aa002c0350009525e0749496a73f00f49cf551d8e625472b34c0eb2cd157ee06795faac631c94b1855d9816a5762b4cc0e102815a5e2e98c90ad2b039ca7054c9839a5322437c73510dd52a631b94a888471f1c21151d78d1a475ab47c2632d1d207e345881eacd70e6cb35565587525952b49c0b3290d5966059809286fb0e8c1be55b181ca56c2b05c0e12ad9581e2ae93d2a79f1c9c9e755c3838e59622d8c3bb0b6153060e394c0aadf0734b05550f876e570aa7cc1c12c0d51d60d39474a9631994a7c54718cf2543a989c74928e144d605694b0956b199c55a49318e324c4a490c72d1261246e3968920922f06f448d490d8e7e245a42ac7771219092605882492ade21523e1c7c3226953fe0dd94fe808700bc02147f386621fca42ec74110b915063418540ad231a9c0548236aa3b0c1ca8e879cad1f075418382d6a3d7165c8f592a2a80b501440f568da7f6207a3c3c90312821e1ab45d22705ad0dc630a8370ad1348843d1568786024b3ab42c8f30b8d5a0e3168635294d5a0638c9340acff1d242ee567d83920182b3dc3770042023ab3cc1cb0c5559de25c80de89b30a4c25780de89ab135402784d8aceb0e9405f87deace71c842de567191f62312b37c295059a1cf406f566d88fa1234383447788ee135ab35c49506f559a63a782c0accf00c407287f0accb06b42d3814d02d1598e38c85b8acc315b4262422b83c208ac03c565f8c9610aab2ec4e90989596e3538428acb316d40b9565781d61fc2b2ac0eb0e9e137ab29c6550cbe10ba42dc85b105148de0e5923680fb01f403d8660aca31c84b14564f8196072c362825aac9b082cacd564b804605c2401c8030281592634c83c50cfa198244ec39f07c222741af534d8e864d32b23c10124f9591693986b09257131439e892b098544d633d9134ac874c0c4078093046b002c06a422d846a195411656418d1a085ab1fc5970d124a52b1ec60505551c7633f871cac77253c904563984d20092b1bc265279158d633e81cb0d8a4b1420056338cce53b2b18c70b2a7158be0eb8932abc70e7caf1562d8f764d3226ec8c509b958ae97d9600ac5319e42dc562787ca58960329624a4071a049015625815a0212b11c14d03015886015839f257d587e0a0961da98e208ab0dc7fb010958661d78060ab9f0384ae75617917210dab0ac8ad00a5584e0339602a9a70f8ca699602ac2311641bb560f8b4a0d8a06cc0d929aa0dfab06c81311520dea44ec89d09ad44ae19e912aac171d8c166560986fe56deadb8362ac0f173c0cf560586aa0deab01c0b907c60212b00c067010957fe3a1856b282d57f61cc837aabf7038499380d6abf3073403055f78a5e57d62368518a95b02b4a5655f38c9610baaf8c0652bdf02b404955ed8c2657ae33c86caabd30e7caec95e68f6f04fc95e82c085330a6414f87068ef71edc3bd55e7904a0522af2c3e106bd578e1aa849f06f557860e392489007200c411482b873e0f8441555d9a5f62264aec55df8e8a1ebaaeec46d0a29576ea5e80deabb30fa41af800f0109531601a94c4abaf055413555d580320182ae9c399086d004e009800b07d2534c04255d187d20212ae7c0312581573639e873b0725572e01a835527d157260e68626ab8f3374699851f1ab9571691980738d3e175a038c07100e61982ae1c5b506ed5706107809486fb0d542e1837cab7f14dcadec71f0f2156ee23584ccab730e5c1aa837b06be56de44c88a4ab6b1c2c3c255b38cf24d1aad8c49901ad0fce06483f32b5f01cc0474203810e1ffca3a41f983f218d410145b38b66432aad6c7ef10f321e415e55ab80660e742e187ef2b5320fc0c255a78052039401883a928d1569607080cf264e) (q (ReplayFast.packedGroup 6 0x606c56c491f91ca247ac0dd7330a8a1c74adf83072fde5da45f098098e1a0c1c3ac894723f6252c345866b30115fbeb9985450e3a23343e295bf060e356456e98152fdd60663298408b02f1ddc34981d712156056386826305660594a8282ef2f66220248fc5950e1a247cc0358138cfe47dac08c56d2a4d603e387969cb01b1b8c283980b8eee0754335890ab0135af4b475807a962548c1ae84cf091d548e3869522b00b1c34b5e55bf8f8e56fac01c44b0aba1632c00cae12fff54145f457fdaa0a3002bfdc03923c55fe612b82592dc60064aea91e309d61642bfbcad52a0a2f72bfac26305be21540ea8a6aa56b14e495a57f38a921e8abf7cbe50e3e4b3ab99c2ed2fde0c04bf5973317d15fc61d487f0af330c84bcc8d12afdf0bb4bf597330e56098ca5383012fde03b4be08b0eafdf0c04b9982ed2fd648b45ee872b04c6529c18382d9120618e44a787590fba479495186870a925fbc23584e12a4e2feabf7cb531a5202a419087cf04a6112c26d86ceafdb094c190951aab67180cad946399206253c44287e708c6152c3d186390a215f5e22a97d6afd71cac38597baae671c3cb9957bf88d61384bdf57e988d6549abc9c46d079a5e4abf3c4e12a4d5f961909798ae670bb4395830704c65ccc43182b304e95f8e1c884ccafc319ec3e29342afbb0754bee57df97ba2b54bb48d4caf77098c18396830f0a5eecbde57dd8d165472bedc7470d42175abecc05b05995f5e33e92aeafab1d1c1c484c28fd71fac0ff56b5ad6a0b7abe9c6af0d5a59d43a857d186a211c41a544e78ab2163c273926aaf9f0abc1a857cd8a7a11542c6569f84a65a7ab17c6932c5d5f2e07696c2af9303ec0518138af8f022c07d811cae271d4435684cf2e255f1604583c9080d5f0e32e8232af830c84b6157bf8e8e131a294c5290ac1517e159945ea9af1f4ca6b57bdad065a92bddc9350c76489c3ce41fd83a608ec0fe55118d425442bdcc26305bd5ede4118142af6b0b5c973878aaecf1a54bb354f5828a3ac2a47d48f0c5e18dca7a8782ad1b1a2cb4656bd8be25af2bd9c86304e55ec6551920117515ebe1c785dcaf5b199c3c157ab82ca238a2a3c6830a8d5ea61c5835aaf4f00e401b8132a8db51b449d57a586165cda303c6090c0e0182bd1c59b1d26051607780f102895da6bb48758af270c1c13185130a32152407697930f3d43be0b290eeaf430754a8e579f86021e4abcec5e70e564a1c47296fb04fa1d4abccc56d01525e620a2c7d91052050e0a1804702895e6e07f94a2af331a9ca2d83912452594c21383c504660eec12994d0aa070774a8152ff8bce215497f925eaf2f1a6c9a1822d03824f32bcac2f52d495d9e33c9766a80b1a2ca02520581fe4812b65d6b712750bfe17f96caaf2747f416f579182fe5beaa47c771123a4c244a3893b291d5e3e2f385c4af1b1c949585221a4424d92bc5c68b26c95e268fe8758af0f167c3108fbaaf0b199411d945726b74d6c9c7578384763c9ab8bc7492e2d5e061308278aeff08e4157834eaefb0c243ac48e782ca515c4738278aef709840ea816505ba5596ab28278a55f094c957577984c21c94a53c3090d26075ca53426d8b5a09b43a9577781da0472bbac31d03d15dce335866915615dc605486a724fe197c119576f8ee6165c3478906aedb15b409b47938cf61f143c9576ba44e2382bb4c94723f65412bb3c6030d955d9657182f517d55d8e07f97618ace482abafc25304594c0698080da894b12944a4575d8d2658c22dbc6790b6d5d6e0c982a4a91f523c3c1456381fe158abacc5e312415d5e2f19456ad930becb6445cb8d1e172a911d22300c15d561849736aea70bec88757518be2355a3c3c2f10f0d5d3e130942129d95d36332890aac5b5b3403047458e8a0c7cb16574b84ce0092ba4d19b23461d3c8ac4563879a57d207bc56301ed040e0819204ae8f1a3c8f557458d265a92ba1c93f27515d06301945aae7f02a4116573d8a92482ab9dc17f0b955ce634c84430d991ba63b986e8ae571ddc8fd972aae6f1a4c3ee57358d16199cb5254f5a9ea24d2b99c8812e651ba6a5486e92612240cb99c9492a2d52a631f94a8ae63024410d572f88b248fa3c3c78712451ebe2b787aeae5b0cc43a287acae575c5448e54c38cfa110ca6154178ae2505aa85c38f27dd5036395950a8d4b1d0c352940c86670cccb94c57110b950362b7940cae4f152428457258bbe516ab91c74f216d5c863a482a4ae3f180c155544d8b2e5132b8ec0810239219e4338940ae3706dc96057198a52145ab6dc55d2db55c5e34f85d4ae2b18fc37282d6ae2710c42c45503832a540ab88c3a725815c3e38c85bea9df1bc4a77570d8de21462b85c6a708555b6e22096daae132bb42f08af2ae0f1cec2ea57058de61bec3b556638d02598a41ec83d10515c0e01d803d0bb95c060c0883d10255b7e34496deadff03b490643ef8ce60f0c1f756fd82fe2452b7dc6890bce1c9c2e356f9a60a0502b7bc0672deb02d4b0d56f38bce1c9c3a956e7953e516c55356b78b2e5b9a2a9c2672d6d145e1e685530a2d5bc60f081dd00495bbe1e6927eaddb04e404e8060a41b156490656eb84ce496a907c6a7241d5ba635384249fe702f4ad24ff19fe60f847f8491192221ab22aac32f2d850f1e2aa80ff078d5b9e3999308a847) (ReplayFast.packedGroup 6 0x5f7c59897e9245a325428f96db18ed5fa6bf48bad8e262eb2bf4d20f197615643b9868713a61e0c49a88cb245a325405486a72db65f0463b80ed0786143c371929503a208cc9d884472fc70e1421357df996a483c65d8cb90ab21a1cbef8cb70f9a13a42c58bad0b1e147438984310f0624f449a890123be1ac4931823926923052befccb5241e32ec39297d724c63054496c4e108d624b2bebc70b0ab21a1c4a58949128e240447287e10f061474b8985df0be232ac235932f18ee147c9158c94afa711ac27284c68d0f1a1c65a868b0d1a32ec3528b308d0f1a1cbe98b310d2632ec2b787bb25155f4e34389d3243b15b40548253064208cc116815703c24874b29421d837a055c10e819aa99f516c6064811902220eca6747178e2e1e32be7c3c52f67110c20057a5a8520bd40b297b312754ace221869925655d0e3f39742af330f0c48557578ce25d5abc3c59d2f0d59a60dc9668ac9b02c4b2645cb8e5a172a3d7c7430f5d5b2618b96c8addf159cb7754578ce2515abc9c15529395cce2ac92b48c57016c315535f8ce2515c0b2935eadcb19f436556b18bc635f2b57d4270fe95a7646788d52612240c31f82dcab6719f436496350d9d568635187a0aa1b0bbc57f54118aca5042a79c38d27dd50f63dd885097df179c2f18bee895300d401884a8a7fb03b4be053638f765432995c0a92451487e1828b10a41f0c94aff520b89ce1b428f5c26326c5476e2ab921e9d2703fc09a496d83ae0b5a4abc7472fc5188e311864b23b9254e9988782923f0d5c1bb4641a3f64a4c32040cd813e03323ecc699085118be1908607815204ca283c0ed06e30c842b6920a85f31a2c35642d9816a4b0216ac66915710ad61e2840884ef1c8499783750bbe4ff424742438efa483a0ecc91f060e0dc43ac89470fc2076412197692c662b82121c91f03b2090c18383710eb2251c8fd9800848756840ecc2630e560c1c1b88759129221ac4b688e510c6247c3bb850703b203c4077824305661c3cb5797692d3a0a1c3aa85fb0bf2076c23186e928aa0bc42cc859b12d61f6c419816904ed090e2838371123e0ad412186d7060e1d644a5868b0a72476c541980b078654a45e24243856a141c0ec80ef01e2098c395830706e21d644a4886b12da23944a589010d16247c3bb8a83134a60341219308856b07640768507060e0dc43ac894b0d165ccc39582630eee1c2cb4697ef0cce5014a1e82d50a3a140448591eb023a16549948a7b14fa29cc997808d0c0d076e072932a83b3098c18383710eb2251c8fd82df03aa18d428387e10e560ad438594ed287a29cc4a9877704c60c1c3ac89490c7e1cac984846308ce11a40ea81d903b618d4435896d12ae1f5446082d90bbe4cbc53d42d98eb22524472894b12021a2c39586ad0ea25a841d282b709ad0ad613183070eb2251c8fd82df03aa247c15a870f15050ad613183070eb2251c8fd82df03aa247c4b581d903b618fc16c962f0e562524435896d11ca1ddc984846908ce0be43ed82b32d3a20fcb7982850bf6060a121c59b0b3218bc39587d90fa620a40a18e931d620cf419f8e8b1d0e0adc15a82432fa617e43ef42f992d60be2903c0292dca568a4b6c03300620a2217cc96d05f1141e1b88507240d0e0e1c1835a8a0f199c1838759128e1f84a768506a40f0dc429c86a9123e0c1cbef846d240d476e18387591292476cbb4980917e5476e4728aeb2d5e2a0a4abc3070eb22524472894b267a1cac13187770b2a1c34a7996b129d252c4a919309017e0adc15a83a108c617421b8c37112ae5fac17897ef14fd255e1b891db2b66098c39583070e1650f4bf582f12fde1f3cb99969f12ad5ad63e797d692af14e4b9989568c83190428849578f9e1cac52b895714e65e9422a89490b22239426784eb0eaa49acbe751db86e2476c1b895b3afd60bc4ad0d7ef14f1476ebf582f10a0f5fbc283476f82a2570a283d22d14ed0dc648f830706e235ac9168d4d0a0e0c1c8f292a30a96361427f8d288a0f251c8fd97fd15ed13fe27085592fd10dc648f837123b60c1c3958ae10ede2db428384fe935305e4116476f860e5e94283c94723f65ffa27fc30723ca4a8c2a597991ac90dc68ed827b04c61d341839733123e141c395876f128e47ec1b889490cf214e43e784ff2d3e5fd227fc7210e561d34131877704f62a0cad082b30e1e3d148b984ff26110dc639086790a721f3c0ea950505be03b408e89a92b420d44bfc837124d55686ad082cc8a0f1f3cb99969f0a0e14e43e7891f2d6a25244a391fb060e1cac131877715d65fd42ca870d2612118c27f8503158e15648e745078f9e247cb99969f0a720c1c39582630eee5ad44a58949128e47eca8297f517e62c3c2ca870d0ce24c242839816a3b7247c8ed8ae1123e48b456a51db923e5ccc39581d52b66476c69d852f2f25476e33c81d5060e098c3e7876f128e47ec16f80ed0a720474bfb846d23b61464bfc865307e61b3a3b7c7cf0cf21f743b7825325dd56ce48f83072b663574c0a8be8ab67247c183981d128e47eca8295b2b03b14e43e796b5a3ca1524225858cab6748b45ee543d8ce650f23b7d5b30edd50f628f943d2752523c281893523be489cb5a581b8896163abf7c2f32fd5247e3bb82630e565fbc18387591292252c99e871f0a8a247cb99871d2b7e))) (q (ReplayFast.packedGroup 6 0x5a2c6718adf27f635bc179866ea7f75f842ef93fa8cdf19bc38897598a3e1e2ab45d11904a643649b9424383be329456f911904a6436449f937319c619dc12186790cf6356c6b7871105e61e2ca51c51d0ac5090e86c911915be22144749343048607740f08be7079a077c65281d51446098417782dd01da25162b389448487177c56f82430b3a356c9fdd45717cd446688c8b6aa6b311b4a51511983be32949ac8c4d060a221488c5359910a077c65287451ae20c2488cd1d715bd43e60ef8ca504c22f9a86ccadf0f8a21766b7893f24022f9a3d8d8451a71146e18186a30ae21ec442e87bb1ad20c0c6b18be70ae2146a482c30523d605fc9ac82128a371a8c3d887b51ade199c0ef8ca523a63134aff8d1105e21c4c28d831983aa2b7a0efca2315be077c07e82fb253e536c8878b6b189a43646b88319120a35bc87c8be727de0bd49fd50d981fa0bec86c86f3062e0b9286cc0fd05f6443c6268be704be4a7c5b5968b1ac605fc39881df2eb221ac1428317055e2f9c07e82fb253e2dac8878c4d1ac605fca6d81a303be446413790d92f7b49bc1a4575981fa0bec94f8b6b221e3134b458d6302fe536c0d181df15be213c48a83171ad2446496782f51add5c960e682ccad170c5c07e82fb221e536c94f8a2305ca0b9c37d865503ca5d629f7d4db05ca0b9c37986fb0c9a19540f285bf27de0d5c012541d84d2078c17553fb9ac6068ca0e42ffa7f60bfa87ccd5b2a8e077c56f8be702ea0bd40b290f887a7059476442ffa4121e7c96b87e50d261cbc6b18c4d16d6415c68841df97ce5b2437d81df109a35c20efd6c904ca313417f8d6f0e262b7c17a86750606288c398830b16d6077cb488475037a094c8f08d692fca1a2ca9c8d110a92152c1e98d388c67118c2a5872f0c650bfe4828d7105fe2dac18592bb18990bfe18181df05fd50261b685be8a1b502428654738cda51ca36cc731189a1cb46b191d505560ec4350819914461b6418d93b1045d1b663968d630e6231343978d110e46195436c8b6b033207740f097ae8db3197c3968d630e5e344418486930db235a48eb8903129e48242a497eea3af54145f346d9861219543988c4d0e5a358c3978d110db21b9e1c8967e8db305e4b9291d68c5b1b9c36c863b0c5a4aa416b5683ad065ef4b458784b0830bc45f357f3a3aa0664210822c8a371ccc2cb8263309211842318d39079a146c6b883070f3a1a3cbda89030a3a253cbf985128a370f342b294110a36147407698410f15612613187710fee24d43c258478ae24eb2c22c7490d3e5c0c0cc832f01525bbc91b822cb0871114aae5841a5ce0b72c1fd2e712d960f6973936cb077034c25355318e4e54c2c1cc65f080160de8a085a721d5482e3e7920aafd715c4bf54c5f98be062a936d26d24fd5d66a798024a79f24f449d88f311ca5d6413e93ceb06b326c0ec8c42aa33178ca8c5833a3be498ac18c1b1262560be05f80b903fd21e643c881498bf076462f582d98ca076465f582bad664fb299ac0e9017a4cd2c14c38b0849609e26784310b216096073814930474af415e58218aae130aa3bc7252f1a51dca91581fa8b6062ac0ecb53055630e2114c229241123f60ea88fcaf770bccbdd551b863a546ac0bcb21060e2cd2c04c1d310fd522e904879f0c76522abffc23904655ff62ae8426a4631dcc13192310f3908fe11f84350d615fe62ca82f3301624f49b657f78d164822b20c1d304765902a0ac69f032e10ac21280a528295fd639897baafdf516c36093feafd70c9442e568987161332a99c8f30b8954ae39386670bce54caa94c6672df654ac3c1549386f205e42e5450b8a965a2428553638e4a524cbc653518bce17846bf521d89da32ee38d876899730ebc1c94cb78e7a1daa65ad3c5036a06dc3a94cab8f824efa228c72106ea100caa2845099430eecafc418b8316328464ac7c7277d321e34593ec98ef1cbc958418b9972062c6504c1583722cc607392c08ef70c943bd4aa788da4d420c5c18b2b4232ea198c3312bbd214e163873f0ed1062e4298c7703160f1c64a49d389da16420c5c85318ee30542ae8441031616242768cb68317062c643872f13a632ac388854b10a631dc60a866d0aba5b6c2208b310b1a2a9c34993652a72252cb5e87cf1969214e42989d319561c440c58bad190d30564e98cab0e22062c64385250a6a325463b8bad8a964e524e9c5390316321c397855d245a32542a5952918ee231c28f92b1239e32d43e493a7196d214e9168c948d0f0c042a0418b8d0e062c4298ca0831715b40c593631975062e0c58c150d32274c5d6894724c648745984bad8d0e32e45d6851d19425fa63e79802975b1f84a018cab27c231dc5d693a8a7c319e41e2837508864f82343d5bb0d0d5f5e33d88baab7719ec3e288ba8d0f328465a8aa70cd614dc343418b863a062a429ccb52fae32e20c5c0dd0ada274c0c5885324b60e2c13397e8831703743a5856d13a656ec0df818b03d21c14266838b2fd3009405280fb027956ee06e874b0ada56ec06e89d30ada0e1409d809f00c15f7e06e856d01520cbc09d57d78cce5f5a343d7d70ab2483c65d8cb50d0e1f1c9f3858b0b1a32ac26784e9086232dc39295230be254babebc559241e32ec65a8cb92fbe2cc44968c1524c61cc495a97d70f9a32dabefc3211972) (q (ReplayFast.packedGroup 6 0x4b5c94085ca9ae3452488281f1200d35be322965e93af51b43c549d589ca1d923c6c30123ed1d1623194068d3b19cc38585e7126e4ea229bc69d13a235bc01e80370a6e1c7c21385850f1a1914af9469d93a235bc01e80370d3a1104213469d93ba27446b7803d006e270c34e89e3084e16142bf8745239e147c90989cc8e8b274491689cd0a9613844e3469d93ba1a740c58d7113aa270c4e88d6f007a00dc26784270e8a16144e692350a3e275c6c7c70b2a5535c601b803d1ade4d9c4e84745879a1d126b7c55d13a135a634c803d006e0f1496447418bc2062a34ec69d0e825c0a6b1c6990c96103c3644d5b875e0ee42124d4ba4fe15a49954d398c165c1a433c86704f1344633a980899f31f2c9a04ce39a1e152c69b4cbd82125c62652c039007a1332631d3bd01250fae1f583df1215249639f8924989b01944014bff896a11e424395da97cf0a040c24b83807a58625b5d7d906912bd61e2836b2f512b7e4a4886304c20bbc38a8a2382ca09e2341c25f08c65ada10cc55b0d05084610c863b04211c260ef87092b4236424d4c69112091c260ef89a917061c24b6d8cf88e13077c4d48b83192a363c3848cbd15ea0bcc0ea922d1a96147c5ff8261285224d491393fd05b926a664a8d8f15ea19d43848cbd129b0bcc0ea83090feb1a4c3ee46398e5e18e2384d2bb25721fd43848d8f0f8e0bf418b834b12431eb41a648858392096a3facd91065b157c19686828e132e0c63187310d260c2c3848af517fe1ec633a97948f5b0724bec825a8f23147c9d4477985ea54e23a2c6a3085d1c263898bfe8c83152c23186390c820b7c36dc9470c761e8a341c7bd287d19ee1e2970a8b5f4a8c94089208ad30eb41c9453384c21c4cbda43338db61e120efc5331ade0bfc0ef8d39066614bca08453383be484469c452d8e5a1e8a199c1df08da34e2121c1df1a7203fc1218d6f0a5e57742b482fe848714cc29683010c965c343c841df8e8a35bc18083331a2211ac3a28d6f0e3e090c6b8877903be32943bb8541259e338c6b483c30d1619a42a291f715be1c7432381d51ab6165418f86430fea252c42488a10db231343a5870717ce099c177871502ca05d487f820107d216ba28dc59f0e8e0e4434f89570e0e177406e955a86672b7c3a28d6f066656ec6b4433383be32940ea82431ae21a2c9b289490e5e118c3a28d6f03be32943bb8301066618f41e18ce30a8e2f9c384937a8667090c6b8868b26ca252c3a28d6f03be32943bb93ed063e147438e8d5a84871d146b781df194a090c33f867b0d062b7c6ad8d6919c616541e1851b0666602c44191d6863f1654ba6424395be1ec43a28d6f03be32940ea87b517ce0984177888504860c7c440851b05ad0c7e3a28d6f0f6a077c65287770d464894688846326121c8c39b87ad063e3132442c7451ade1ed41e1937119c5090e3a28d6f04861f9c2ca85970dc6356c6b193e70f561474b9347b18e8a35bc38487b086671a343448b6b0666358a3d8c7b525c51e7604584088e8b22140ef8ca50f6231341318adf05fe1e7467182f303aa150c3a282dd12062504a148be68e8b22140ef8ca515be1d146b482ff0cea0bcc0ea83252fd6358c4a685050ae2146c8d9494d83be32943bb963f126a1e22442cadf0e8a35a417f867503be32940ea894d0a020c9444297291ac522160ef8ca50eee58fc49a8884929b077c65287b1189a098c56f867505e6075416e89031282221243ed2a905b91ec63f982fe8e8b0bfc0ef8ca50e8a313413187b103be32940ea82f305ae240c4a0867510f91ec617f8745189a1eec0ef8ca5060a611c5b5479d83be3294c20851f0f621e749078d108f3b118c3ce47b18e262f9a3cec1df194a146c3f991e918991ba62d788a112764db2316c59f0b3a189a17fc2ff0cea2b7a17fc1df194a610417f4609b06624d217fc6091ad235c40ef8ca505fe0c241838b6b189a18b46b1887d0e5a1a3c0ef8ca506122dac34d8253060624f449a91df0f36152437481d124351ba6347859703be32941848b6b0d360c1c62687771446242c1e0927f0152112422792228c5b5c7c1558adf1ab6177c9b68be7127a0c6699e945685ff18246b48d7103be329418c863b0d1e18b46b182ff189a098c398879d0dd2240c3888941129e356c3c491ff2e821474688854b0ac634e217fcd7106321a3c6b1869316d618246b4971f0556415c6ad8d110e220bfc2a587b0863335c40ef8ca506321f72442c1df194a21f6a768be68c1335c43048ade8fbb21f43ee86db294918260ef8ca5110a077c65282f303aa1a2c33387dd061218245b547dd8fba1b5443e4609a1f2313418d868b0cce288c4a6893d267a24044d48d63055647540cc85df07621abc5f3823928ae08b46ad809d0c1201824d4c8f303be3294626831b0d16288c2cb92d70a92602c1e0927f2656105c1bc83ad0b964ec44d45119a656524cb4850f98d16077c65283070e621f74442c9470fc2221286cc2f32d1d1b66183881e84871b646b782431ad224fc4a6c1df194a2216b198be68db32f9c86c824311d24efc6b48d710d1643e44a6888503be329456f950505de0c0c18482dd16d603b436c973d0f3543660ef8319194923a63da93be90bb199c3c2466f8e62545a121cadf21b2090c6ad93af10b9090e1218d39223224fc47481df194a) (ReplayFast.packedGroup 6 0x28437785df19f205c28ebcee90b863ce28e7c3f906ed0c4e2cf85a1096e0e4a17fd299054905c617f81710b3a02842ef86470c9e1b2c3e78d5e85ff16740b88d81239e177c18980a082e3473c2ef80a10b3e0bfc0b88d8b06271bdc381825704a6558c94c94a51e8d05c68e782ff23ae178c05086f70e0616742cf85a304ae094c0b892992bb60a941898337198a0bcc9aa90f8aac7565c37b864f0e06191c12b825324d64a641dc82a5067e1b2217fd1d70142177c323864f0d961f3c17f85e30b3e359aa55c59d0b4605d28e7d1d7239e558ca5585df0c8e028432786cb0b3a167c2d182c5068605cc87c95db2c230bd49aa55db95fa178c57955638bbe02843778cf92ac556462ce85a1076658449bc5563a39e475c2cf859d1b021c2c2ef86470142193c36582af0cb20d0c87c84cb19662bb4178826128da48028e7c2af23ae02842ce859f047252ac1a3834121f2473cab18aed05ea3da2ab1d5910bc6062cab18af2ab232bf4662956385ea488aa55c5df01421bbc67c53bdac8e0ba28ebc0a10dde177c2ce8d830b3e36342f18cf91b29432e37b87030b3e168c15389172955029eab18e80814316742cf86ef01424ef405385df27ce4d043e0890dada6360a053d5910b3a168caed80a71e8624340ba8edd04de0c047b2490dab22029caed93bd0dee1c0c2ce890d054a432ca088edc921b4ef40538313198e243419c8fba921b4ef405395db2a1a3d92053d5db2b224ef405086f70e061674323859f0c42556405382a5121a0c6c8eb91f72cbf331ca088aff25530bbc76251d78b3a0bb41808aff1b06475c5c640a7ab22167c2ce86212b2e4aa43ae80a6abb7576c18093bd181157ce76e81f11bc9576e9de8c090c8e47daac8d3bd01421674323859f0dde0b1cab5862127ce3b74ac88c09150a576c7b2878f03de0d1c793559181420b1c9f3859f0b3a1884ac895db86863eeaac8c59f0b3a0b1c31080a127ce55ac76e93bd0cb2191c37784cb1eca50443c78795067a0d1c0878f771e4e39ec0f782d1155d50466c1816515fd4ef605086590b3a167c9de82c70c424f9cac8941109963d9417882f5155d50469de82c70b3e16743108343282156469f3859f0b3a1884157866717ea2ff460387110d125e1cb798343125e3d94b5e8a84aaeb16742cf95daa94b0cfc152541181421bbca0853bd81421bbcac893bd28234d04a0853bdab22565c93e94a50b3a2fd43c080a1277a4f9caba8d811e8614e415d8eaf2da2597a9dec59d277a357aac8d4a50b3a2fd4acb80a10cce1bdc381859f0c425bd43ae80a7054a2434181831b2b215296acb859d0b3e57cc31094a52dea1d74b8440a7a94a49f438086ef03824a64962848f021e04640539398ae1349f432b87010cb21c0c377934b01f6070494c92c50146123c08c807eadeb167c2ce86210e064aa49a556198f9a4872af9d59724fa1e04af98f432c3255d429c8eaf01ce5b44b2f9786ada3018c1ea808b2dea3792b2fc0e70b3a168c2d0965f06ee017c1ca83ab076605cc7cf8fa91dba00d405e968b805206c4960565f8c9e195c380859f0b421bbc24784e109d616142bd839308495866acb927d0dde495c9de8481090a501c7db879d264b4c9469e479d8cae191c3ce55f38142167c9f385e1277a359aa03c5a30b42501aaedcbf50bc22ff24a9c9530b5556465bc96a3196555d63e8978692d30d744b4552b9dbe3ca40f88de8aa2f070494c54a58b3a167ca49c05d00b61892a08d78727cf167c9f35407820e4b529fec59d0b3e5c229fdc10d022e4e629f3d3e70be217846c553e78b3a167cb688d80a7cb1aac79453bd8dee1bbc276876aa6f755d47db52c99d5e5644744525582ca3b7a911c2610e2a07540b2938f10ca09ca524ced90b4e3e1a4b4c11b091d02862ce8d7d0b3e361c13d86590142132c6608a4912d249549118af8a4ab16746be8a45148e167c6c391e91e5e3a447878f650372039c05d85e30bca49524b4ca490b3a35f42cf8d870dee1bbc964896906760cfc9bd53af8bc65e1a964c6590142132c660859d1afa168c126817115f2300c177935492d3196405084cb198216746be859f1b0e1bdc38185a315f2488c4b482a4a4470abc163870918061c342f182ef04c24d7a524c6590142132c9118cc0861b1da41de933681430c742cf859d0142188416386f70e060a9418692a8814316746be859f1b0e028416387092ad6300c2f18edd09a3059457c40a189a2028402f83af0772292437b864f0cae1c0c18e82a5253249f4051842889a316746be8a45148e167c6c386f70e061bbc3b587090bc63d1c7a18eaf1f620d140738f27036a5dd469584d12b3d0286524864f0cb24b249d792990636028403053af8b3a35f42cf8d870dee1c0c37782a506724dee3b387090bc63eea964c31d099e16746be859f1b0e1bdc38182a502f2063c0de8b87069e1a449648709061b1f346b6421181ce495416080af017621c41088215111a075c18652c98e4e1c342f193e50b8d4aa637b859d0b3e1bbc31081c10ed24a061de8624a447177c2ce8d7d15f219c4601871504c20bbc47351e995f20bbc60146e78d3e1b9a8ebc1d32f09473e16282c70c8e196432784cb06821b2c36791b3877618b287ccc0717ea178c5fe432983ca041419445cb898e13242a483790b9536461dc92848b97))))) (q (q (q (ReplayFast.packedGroup 6 0x167c62d8c610bc6178463587cb18cd4b361828740a44705c432784d1068e19640509553067a08bc2ce859f30822e045bc87cb0bc661223a0c18b02fe2ce20b8c70309a20d0c32c833d05c6193c1a380a12aa608bc0b88f051eca3c9c7bb820916722c9416882831cf6565472744d182e23eec050955302e2193c2ce86470b3e1d0491192cd0d96361c633817f2ad6134475c52cda4461d04c2382af01421964381859f04720cec17192cd1b0e319c66087350d220c14b5f52cd839260cc38198470cb20cec17182390dde191c3c78171055e193c2ce86c904b20ee493592cd14aa25ccb86974ca4471d049fe8703308e196419d82e3039208e437786470f1e0abc050859d299655e416698451afa330460182f124462be2c22c647306605c432786c9268609641dc899124714ff63a086ef0c8e611c3c780a12aa605c4327859d0b461b2cb58984d170e0b2cc2281731806330417884d11d891d06c2380a12aa61aa43a09841308a1bbc323878f309624323a0d5750b3a1bbc32398470f1e243432c87030b3e4ff419d82e3309e0bc43a08cb2b09f611c7b4584ba6423da29fed3fd30960bd4787584782e23eec0509553308e0cd41a08171263e6104bcacf072f2a3de2c26c90d1b25612e11d93fcb08316742cf8b81170e17845bc583382e21bdc3778765308260cac24cd8b18d605fc5c558478c9e19641a08335045d611632786590e064fd418a8341045d61060b886470c9e1b2c12b86ef0dee1d9405082ccb0675ac47dd58098a6a476abf5d7eb1d395ac69f3859d0b3e1c24b588d86a907520c1d483a71f49520ea418fb0afdf0e741cd8fb09f3716742d08f9aafd73a142e18eae9f473e8c7dd55538b3e168caa94fa39e0e170c7d157e5ac8e5b02bd9c9c1148605fc4c8490d8b3a167c48652f39f763e4c2d38edea4ab029c757417182e21d7c3b1859d0b3e4bcc9e883bb26764952268cd7d09a2300a9dec6590e064ef290fd21f1769597e6368ba105e23072abcc59d2cbe3022979c1712f6655e497997e184b2539a979c64f0cae4bcabd9c17124aa1d7c32392eea4ab5ecc181859d1abe49542ef831517d632a4bb58ae2af67193c92a86590b3e02842d181cd033e08bc628859d1abe05c43af85df055e1c0c32386ef06822fac3c782e315c6097c38a8d7326424d7aabcc59d0b3e0eecabc579584123ca292ac1710ebe556492a81712ab21d7c2cf80a10b4607340cf859d2f2a3c1c76f817f2f0b5e145bc57958142167462d81710ebe55645d08edf02ca2a6a92ac59d0b3e35e45fe925515e55e16588968782ca29b20b8d725014302840b886ef2d0d5dd64248200aed7515cbb59504ae9b26bc91189e2ae4f0ef4a4b55db839a46caa4bc1cb0c593d5e2ce859f2bb62bb27a9cdd307ca3dfa123ce8903de3a420b8c24702e2073405086a90cb21674323859f058e189c8d997092ad60ec41de95832e9a132cb9393211d8a3d5c7ad8f53006a5dd495795171dda3a440d39496aeeb55acba68ec50b3a1f3c6af8beb02ca2b8aba6c64f0c8e0d041a186ceae4f091c604956b0cb21674265965eae331f849b64171848e02840b8931f8c9e191c1a083430d9505c612381710cb21c0c2ce8f652ad63b7498f810b05d25046990941118114c86990970d85ea0bcc5da531f82e2091cab58edd1eca19646f281f515fe2a14265931eae1316742cf81cd2e115c2e6e58f4f07c63d5ab84c3b70c4d5bd69928d72ada72644b2356d19bca393cb058e7aaac736dc74481f11d0152964b99646a8a324ec90052a9877a18b2789d4a51e4d164e02e805b0c59091ea5581712552091c2c9945101423c4c2ce82fb2ac60c0c19c96d124aa32cab68c59d0c8e5414441933d28ae4bbc6af5563814216741a787cf240224f499e94571abd51462c980a125523c4c12394ab02e21bdc381859d0b3e360c5288a532822515c76e8ec11d7a3a044708e9501ce02ec91382fb198e541418182a5069e4b040e087cb072a189a789c6f70e060cdc4b482a48b27164c9544ddf9e463b640f88dde9b8f3c2c76081f11b8d3a560d881b51d7925a62cf85a312d1164e05086f70e06167c2d18593054a2fac3e78e948b2702843278647066e0ce43678beb08960282123ca8525520bec57f8713255205c405086f70e06167c2d1824706060a942c98e95869e25a612b82530339164e2ce8aed0cda167c57982ed0e021bbc3e5936d15fa24f449d8727267a23943a885ab099e25a2299c64f0c8e1b2c19c8f76848f1c4c3b892a905da05c405086570b261674323859f15da2bcc557866d048e3a54536869128a2075c4418533267a242c28e85ab06ba0f6cbd98aba9d2b1bdc381859d0b3e0c6c12982a51eee0d3c0e087cb0c4d091e4b8896f2956028435483952ac6081418d82531d2a3b247988f13017606c40738246aac71674ab152a9ab2e05c405086f70e021964381859d0dde132cb5e825704a6096494c82a506064aa45768aff150a29b4557866d03ae0bc42998f6524d6147496283bd091d4aa638186f701425af4129825725320a9419f83030cb2132ca5592a918122ed41798f68ad7b0c741a452a98b3a5af4663941125515af62ce920105ea24d4762922702ca5414659556395da2bfc5428a6d155e19b4b5154a59e863b747b2826f03de2a1267cc6f70dde1dac360876882e3) (ReplayFast.packedGroup 6 0x1bbc3c782ed05fa4af45d08c1d28ae07549ae49bd81422e8405089bd164a084463689bf1536074c91182ed0472167c630859d18b605c437b86ef02ca4e3c42288a126265d5c2ef876718d526fe0508c6d04220d142fb8c1d1536532c17985c8937b028410882531536532c4de83450bee597c2e449bd842205c41868a348b9302842ce8f7718b514ce050859f18c2167462d81710dee1bbc2ef85e10bc6319c63587bf0ecd084610885330142167c63089bd137e167462d81710b464b6c63687111876319c3e58c6b0bc61c9c7a18f2726aa05e40d19241040a3de4176936d1d5e24f449d80e7017623cc4728cb50b920e6c3a84c3b81424b6c63682110b3e31842ce8c5b02e21bdc37785e126aa4c84393873318d630ec272876aa6ab0844793821b060602843278659045e3c141048b24a64302842cf8c610d12167462d85e102f249042e38f7911de0bb4b8c52db842214cc10d83030142193c32c859f0f8a1f0454d8c672d623c9c11d8b25045e490495e8edc842314cc050859d0b3e084463687c50f821882108c211264117b62ce859f0f9a1f3c31042118142167462d87110cda193c10d83030cb229041178b250bbe14cc176936d127a4cf492e8901262616ac96d80a10b3e31843488a410bbe26f44df821b02e2167463386210d5e1ab43a681af04120e7c77482111d0914ce050821b0606167c2d1853303465e54592453382e2086c18180a10dee193c32c86470dde08bc52087670d9628d210dc0a1043614cc2f687cd18a14c86aac8f788bdb02842ce821b0a66167c63585ed0c424b6e3e78c509ef302842ce92db18b53dde9aa8ba08bdb02842cf821b18c2167462d85e30bda31b429989c102e23ddc7a18339067e3d947938eaf036a02ec9de8c1d05e260922f6c5330b3a167c3e287c12d6218847bb83390bd914ce050821b0a661bdc0b8961918a114ce7bc80a10b3a086c62d864f0c8e1bbc299878f18da28d436586cf2366071c96dca9b2c222e82299c0a10b3e086c630859d18b631ac2f197870142167410d8c5b18d6167c63085e31ef2193c32385330d9e46cc0e38edf257b02842ce8c5b153605945d04f798436488c19b8f78a4bf1d9cbf0830ca447028437786470f1e31b47b48a9b05ea2e8251ac0a10b3e31842ce8c5b275e31aa10dca3504360cdc1a28f78861b1bdc2ce859f0dde0c343b350f98b3e168c0de819e9eaf3d5c01d90f889a3134474650f98c9e196419592db1ead361e6c38ee49eaf1c0cbf2421b8436193c32c832124353d2e190834e9de305c437b86470dde177c9a187672d613b261318e3983aa5ed210dd4ab043629b42ce8b79146a193c32382fb16722c445fe976b1d92177cc2083390d95361e1408e3097fb5a1c5bc4a418b3e168c0e0819e946b086c51a8a411e9529360578a4badf20252520ca4106422c42520c0a10b3e168c5208eed0642068a520c1711e5e0ac41408e39024204ac7338e911c0e28fe05796f92b3528de411813e946b086c2f6890d8cb21c0c44993f52da60ba2449d321198e543460445ed82e21674323859f0b461bbc3c787c502ea1f0431096b11eee0cfc78945e59c5a393c2e18e4089a3224c74243d382ca3b0210dc59f0b46028410281a307a63c1c10d82fb0b3e028410297b32779086e1e9821b0b3e168c050820503461d0478343d38436167c2d180a1040a068c2ce84d107a605fc778833f067217b46598cc70bca1c440af88e319821f3c65445ed9dda3b9432c870305d2042c6df81f329490f4e10d859f1486062c2f6859f0b3a35e42d18bfd15e605d41e945f78cb21c0c19f834505c517b619c93bc89a3167c2d180a1040a068c2ce87c50f825ac43108f051eee05fc19f8af32f06361a10dc4d10bda17dc26881d704c6167c2d180a1040a068c0b8869102fe497c7748ef111de23d419f91fb0fd23b9474282df043602ec482d61d2d2917de26882630bee0bb44b6888311e6497c2f645f782e20d4437786470f1e13440eb82cf0b3e168c05082050346167411c94cb0bda1a440bf890528223ae22f6c59d0b3e35e4579976b17f9179675c859d28223bb2268c59f0b46028410281a309a23c1c37b86ef02e2177c26887671eae0814050859d0b3e05fcc248d79302a43e2268c2050b3a167c2f2874d0f821f2cc2685ed02fe13446bc45ed8b3e168c05081a302e23ba477881b9067e0ce47728e851dda02ec07382f105864af409f45e58b3e168c0508205034605c42ce96b127ce1f144868ee91de206e419f83391dca3a1477680bb01ce17dc2f68a4b1b0229346ca85e5244517b62f185ed146a28dc9118d828bef4f9c2ce859f147e29046bc8d8b1b1a17dc911c2f3049524362ce859f02fe35e46c684d18cda5a8c5fe41718142554c268833d27fa488c0b88305121a3bc20b8c1710c9e13441a386590142554c19e822f0b3a167cc208b8116f21f2c2f18b8aa44705c438184d10686196419e82e30b3a167c659818b0bc6178466287cb198124369fe870309a20d0c32c833d05c6193c1a380a12aa608bc2cf9223259a3d2c91193fd02fe167c32784d1068e19640509553067a08bc381834305c61d040b895792d62361c3e0890d05e255d2abcc4d1067a167c32783470cb20284aa9822f0e060d0c171922327fa05fc3a086ef259e36341788bfca7fb05c426880a10b3a)) (q (ReplayFast.packedGroup 6 0x168c74f83a7090a3a8c7a98e8925921b347a780bf1ede599c712927d00da558c5778f79037e56327bcc59d0c8e1684bf583ab09125f141bb4f6f817e00dc45a84891d4e10f493e83e500da36da7a9ce9f006e168c2d08f53017250dc6db4f53a9562ff47428033090a3a8c7578e9f074e3a040d980291ea64afc46283472caa3a327a9c4851d4603ac1a38e8c9e9f3a3475786f70dde133c3a7876b0c9e191c96486cd0e113cd605b91f8810f16742d083b306ee0f544a98db71d4637fc72a8067010e1ff498396549cdb10647554e0b8b3a168caaa95629877167cab9958484930194124442b834616742d08e0b1d3a0eac1bb83d50856254ca568db6885716742d083ab06ee0f5401e80910c9e195c74f842b25e23a8c1d28e6d10f630ec72a4e6d8cae191c24484069c17068c7058e6c901720fc4054ef589f6127ca574ef1840a082ca8b8dbe9d9b193c32b84289c8316742cf8e409d330e6cb2b4e6d8b3a168474f83b312a60ddc6db83d52959390636293369c7b0a4caa94e0b86f2024432786572881374e179878a996b1aa43124c3b816610dca6388b093433eec9f28faa92a716742d083b3239d254618480a0921b1c4433689528b9326842e48495092e39022e4cf97093e391a1e9c03910f5068e1e981a312a20f4c0d1890d0b9226fe32b864f085517260d183d30b923e2c4a8c57b1f2517264a88f7f187626fc71e85c9006e01d473695fb1d3126fe4a88f7f006e0f4c7788f8724fa018c0368dd31ea602e404288011172574c7be89bd875e0c4a4a8c3d3034624362c28f928a27203cbdb43d39de21f12194c4992bf5068e28983290346189c1e9890d021e04640969398921b068c3e243d383460f4a313c6f70e0200e401e84c883470ca424885130b3e4bc425a8f7d2abe38f448680370076382c77a8e9901c202bc3138f8f073a170c0d689510fbe068c4078e6d019e035a313c90d00ae01642ce859f0c4e1d747c9490d9d3249f41948513096a38f424880fb1cda24346e98977816a57ea486c3290a2612d471e849124fa03ec736806d2932382a446cf2f03bd0f4e71e83d30f8b1c04377848e87a7043c7368cb51d310ca628986570e0219642ce859f0b461bbc1e980390246037c097812d24fa3a64736827b06523dbc705807f0232045c7a782d10316123c0ba92f11d9a3df43e282931e6a039cb4a81b104de608a3e2c6f70e06167c3778ef5054a170ca648f8e87a738f40d183d31cd9068e28986f70e0637fc07d812924fa382c7b7803b26ea1f1477a81a3050625da1e9c5130b46168474c80e107a6045c7a7888d121a3dfc0a0882326065a4c7058037286d2436ad2827b01c2144c2098f7d028257ec413849910ea3e0c7ab874d121a3cd4ab595530ec6560c9a994c51f1d243613d80e10b3e0a044df8ef5058649041378ecc911b02f405789bd1efd0f4e74c8cb501da144c6e9811d016a3de4ad2888d07a63cd2446c88d12190f4e13f83d302623dba7bcd60b1ba532d6070811b02323d3c65a8dd29eef1b1ca684f57877213ca797c59d0b3e55a278bc12d09913c4e36086208a27195c7788f8b1f0e3c4c73684fb0e02144c2ce85a302ea3b346998bd502ca2b2a789cf130216374a789cdff1c163a64af893032f6d3bc62408f83021e046c08c8e6d1e9e3a646e980e9196937fe01b80748ad3167c2d08568996b55b40fa81f31d9a532c78b4c3b817a3a625fec1bd04424a6251ac067016e020a4dfc59d0b3e06940dc81b51f1e3c5c36283bb0c4926f620c8e0a92d30194041490d86823c5a446c59d0b4607c4a4e8ecc8e8302f40a045c98922167c2d08497093e3e0c65c8f7c87a7382c032830f10464c0caf7430f81ce0022186c1ab050206020d1c59f0b46081410781a31de90ac605780bb1bfd08be327864712d208bca8b86ca845f08bc3239343255e07048d9422f84a61bdc37787cb04361d9c520831b069d086e16395528423178c2f0870882e30acc55540a18b3a168c050821b042205d43a08205045e0c3c446882302e20c344de90f91eae2ed46598aaf07a60ac40b28ebd1d0214ce05d813e861b1d04102853305da24320b8c22f0e82084410d830302e2193c32c870302f20a0c13e823707a638d408f82ea845f1d04299821104360c0c0b880a10c9e19641678893137e05e413e822f1e5e0d141868ef10b9126fe29982cf1126086c18187410142193c32c89bd21f2486a4dec74104360c0c0b880a10c9e19641178eed068a0c347788f048e83168c2ce81750422086c050859f034626f475c8741059e0c145fe921e937b168c2ce81750422086c0b8827d1d825e142cf80a12f66084410d83030cb21c0c966964705d51d063a0859f0b4602840d1859d02ea084410d8eb905f6487c4de8165155d1d062cf85a30142068c299821104360c0c32c870305c6224c3a08eec937b32cc1828b78861b193c32c8a4128260c323e2c64f0cb200dc01d82368f831abc939885c8a671bbc323853325c50c3632786590b3a167c520822f04a60c3431045f7850638d21e9caaf0b3a32cc0b885a302ea0f4c5da45c99e8609f478245338b4616740ba8211043605c4050859f0f8a1f0431096b11e8609f478290f906023c4a108c0a104222a6ca658533068a17dc2e48c1d05de2e82299c0a10b3a316c4de8a9b0ce214cc10882390c8e) (q (ReplayFast.packedGroup 6 0x132424c8d170b8637ec48b959302652bbe05782b1148238640578ded010e169c1588049015616742cf8aef1bf60df42e188ab146220fcb3e94b31c052bbe01d90f92cfa432a51dc047009628ea189c939075a104c08c803d010e0d7438086ef15de0c4c2474aef90f604d2520c3bb1c8128eeb0680d692a75c0406a42b1856230ec49cc03700da49f20d1c59d0b3e3c4a043c1a3090a021a473c399257d216e41281428ff758ac3f645f79c1e38f4aaf4087834612240434519836e06bc0da8edd2ad63d0a215c1cd25890a3e32786590b3e168c0df819d033e48fc14780cb27ed0dde24c84d6865300e493e42278e2a239a044c3a5086e4b8426b4087810e068c2ce859f0b42089c1db837707aa55640448953021602346c38aef0c5a18949248039006e00b401d874d0d52179417f83291f4a3b5c7cb8eff073200a496f4329927239bc7ca83291c85022611385a103461674aac83b706ee021c32b8647080e17dc7208c3b0856022478f8ebd01d21fec5208519034e3b923fdd55903460edc323859d0b420ddc32b84071c823af42cf8a3b27a21fec22a8a19133605944b14519876e390478f859f148214647728fb51c6200cc919885b1e3128ee0d183b70c8e16742d083770cae101c720808718760f542d19597004a018cb0d40898a3202223fdc3b70b3a167c9e895912e1102260d18227076e16742d083772ab2191c32b8407147610ac0438e41187617dc1ea859f1f6a179491987fb1dae07c40444a3b9c8216742cf81a51d2a06bc0d486251d825cbc75c47fbaabe02240f88e2910b63b42044c7fb011110ae043822703460edc323859d0b420ddc32b84071c8230ecaac85f70b3e37746e18dbb01d206bc2158fb51b5e48cc0188dd710b70e6c121442b83460edc7208dc32ab236ec0d7808701d230ec2fb8039085636ac9fd8ef11b9607bc0a4885b048910ae04380e903460edc7208c3b082e375c01a92c2844f068c1138953085614662d085a300720094aca80a5273110ae113859d0b4610ac0ba8087015e167c0d18fb5246628ec2f2955f12a617dc28c8de51bba36bc6eb8dbb093206cc2e845198346254c2fb8087015e16742d083b306ee0f5403296250ffa1fe43f893030a32081404a442b8b3e068c1138fb52466254c043859d0b462fdc6ff817508552fde04381a312a6167c7da92331476349c2ce8bf708564ddc9cc4bf7810e02d4013859f03460ecc7da92332abe00dc0628061034a2fda693cdab1bba36bc6eb8dff0932076c6d94c3b817602d46e14bf78bca4b0251dd7ef1f2e0ea47cf45e581d20384723442b8bee557c70c8e131bee36ac6f68e0d075203a40d980b5048712642e84227810e068ca418d871a4e10ac17f8e63044e384c6fb8bf71475089e04381a30856193c32b822701d2038472380391875089e7318087048616440d18d871a4e10ac17f82272906179472c81b3036e0d1c75e4e598346361c6938e59005e4b040434e59805217dc0858e589cc7021c21582ff0346361c69394831c323ec476e802f01d200a40a08823104e4c0c3f88519040a025a121c08708560bfc0d18d871a4e520c1218e631c323ec476e8f27005e03a401481af2581398e327864704861b340d1842b0cae287c61dcc3b15dd28ee07480291475090e113864f0c8e0d1c1214e0f806a00cc77c442b844e10ac01b8dff24fa0d0c036811c8857193c323859104874e4c12186c91e5e3eea113c1a31b0e349c37b86ef0ed610ac11385911c173d1c1214d8780be015c5774d278b3a168c0b9442b810e0bfc6939483034610ac70c8e031bee06e401492c117ef00d40168bf71c1910ae043842b1a4f03a468fc0e71e7910ae04382ff2906068c32786570b3a191c2d085e50856042c203837718770eac2144a3b83664b022fbc029004e36ea2f2d61f010d14660d2929926a510ae0178e7b1cc639640dc802925810bfe05e8e0e844f37fc0d1803715de017c61d80870dee1c0c2cf85a30b42009417f842b033a067c11382a6885701b408e85a300be16740b993531ce610acb6895f31e4d10ae32786470d9a1bdc38182a90e021324377876b2906167421585191a4e347c2f18c328a331bdc38182a90dde1dac2ce859f0a321c2462e85e118ad10ae37b86ef0ed610acaaf87010992167c70583390bee039c6c385e5056602ec51d92c09ce701b41a2811c9cdb3ec4acc8f9e8bef3ba42fb8f308bcb52042f2849904fe3dc228cc5191cda1d3c79c84991c6939b67d28ff31c8d382e2158d271a3e0acc8eb42ff806e16842d181a3004a2bbc02f8c3b025a1bdc38087030986037c09597c905fd2bbe2ce86470b422bba61dc03717ef167432385a107562bbe1bb97c524f914667398e7b0e9e398a215c59f2b0a30ec10885f117ed076e06781da810f3acc21581a31be616742d08087076e0ddc01b86570c8e168c2448519286e101a28cc5a10b3a021c2428ea3076e0ddc1ea859f12a61b0420b92451c8236dc3128e9d1d1a3a2470581a5006a0e6c0758f34810f00dc57783b3018a1464b3e84851d46167c20b851917fa5faca558e811d5e1bdc2ce86ef1d1a1dac3a780871aea05945fc451992a652acab18eaf0b3e105c1d98f9b1d4e031432b8701090a37fc0438e550a323a3491f97eb159e13ec7364aef9d5e52ac74081b3005200dc32786470b3e) (ReplayFast.packedGroup 6 0x38c7c15215a00207c48805207b02e0c2c1848c18924f603c7ca892684ab19b43869403279e4a92127c6990896156493f80a90cbe08cc11b9367049e09541c29242845308a442e4909877224228fac3a52669475e338980491cf00d44734f3985063ce2122c0b10489375e33a8dd687b71dc41ed51cf816a5a6274cc0351d3134463b88d108c831cbc320450b8e5e142a8ddc7132f49089e33882269cb300d472c4ec98ada3b22452c1d51149374e33a8dd2a3670f14c2151378e1654a27cdc2ef1f3543e61cb9604a197069cb1150c9815e566a85fc4732f512bd62398af4a04b0c6c126818f04594026396976e9fe71c3cb554fdb8d124a227d8c71526bd3e6e38a977a8f0f1c4c3c34f958e1e50327c9c70f28a93e3e38694fa9f171c94b504f878e1e5ab27c1c02b2b953dfeb7c96589efb06d4acf4f798b66173c9cf48e7817a239a7bbc3e31d3918d63f091fb04c253b431a82d68c1318249d443198632252a7b8c037007a3d4c3c64f6f807a00e439e84e508d613227a9c6450c9610a27a7cfdb21920f8c85f4f3d81d2039c3aa4f39841206a44084f3581d20522798d74b24b53cbe24f95fa9cb30e7472c47fb804e1fea78fcff7201e1d3c8044f198cca199c62c4f13837e056413592d903353bfe1cf802b017a039c3f64ef986aa5792164c2c929353bc639f876a9dcb11ac39e933e9dbb017402d86289daf0a8ca2582a6865702a4353832b27b93b263538747072217749958195251d3aae1dc8f769d3b02d4b004e7b873e0e9c8dd49d58e7a1c6c4ea4e738cd6074c11d81fa90cf0bbc13081650e2a219a737c25f05661fd2731c6fb0e0a3294bd480249cb300a4a344e4781ca035a721c0612cfa072c3b34e41819648dcb3e87668133083ca71800d013138f601c80609c7302cc04b47eb83aa1fac8f54e31b07a0b5a714d025226e083c8884e198e265eb2709c6fb2d91381e18296a28e731ce4a9a4e0388c6143a6fdd3d9301d26a6a828165244e4852475d1331fde07d4875484983ae26a23fac715288d190e13094a687bf0bc41eec3090fe90f6e17a86730b2a05941ef91f507b650a449e884707ba242a1edc3db07d25dd432143df85ea19cc47088eb11424a54424893b04020f7ca1443dd87ba080269cc7250ea91a5634a8d388feb075c3fa47dd85e61f726fbc25f1a2d37ce06e82a29bdb1cc4bdd4de188620be26eec68b0d5d375e18382f31d91373e17d834c9b7f1a2c33395389b671cc49184daf8a964f0a6d5c3c30a3e4fb2139c2b304be09ca6c3c0a92ebd349e2b681389a2f16549854c5d8cce1e221f7c673278d07ae33a877107860fbc0f5963e987702a4b29969095df19d471c49518f9a162a48fc70d2a31245e29f87c727692296a2b82ef26b51f162a493c08c4b00ec01b865f0ca608da268c0c304b513360e083b10b9e1892189c3ab123d0bfe02f83870339088606181bd0442096a158c027005e55c2122c20b0489029e23c84870e0d011e2f8868b0cda1c94958894b2c624d8c99e9520802301d4712801100ea011c74f80b3014d011e03a80110b461674158949f1d02042c72a80cf0e06196408b82e91d22191c37781190f2a3a9c01f808706ba167c5209255127237cc03480471d3a0d541898eb305fe3a14bf5814d03160bc490343138b3a167c2d18d770266245cbf5404780ea011c2b48413092252dc75542ffa1f20d1c86542b1802201d474480b1014f24e46f9401180ea0ac405b8e8906260bfc7da856900ea021c1ae859d0b3e2904266801104f643e47128ea31d5e5fac74e84991a2e55ac0534011856202b403a801117fa37ca008c31314820bfc7da856900ea011c0258049010e13447518e852fd63a741aa849906fe036445580112b51134603a8e24899b0c4c52082ff1f6a15a403a90cb21f2133437b86ef0ed63a342cf8ea31d5e5fac3a78c5c899b432c87c84d086270c4c15842ff85620bfc189c0b900ea3a7a17fc2b1016e02b403a8df31d12106420b807514822ff4bf58eaf1d3a00dc712808706ba1bdc380859d0b3e3aac266849f1a2e029c0e18d9085d7021c1ae87c4856336dc03ac04b010e02d405782b105fe55fc6d58a4117fa37946df84171bae0d542e180751b5e37fc6d980cf05d60dfca6a956085d7105c6eb849f0832378203ac0b505fe02bc6d5803700ea0bfc05a82b1015e36ac5fe8dbf2afe29046f284171bae170c32c87030b3e36cc1758dcb05d2062c168812b1b9d0bae19482ff016a0ac40578dab17fa36fcabf8a411bca105c6eb85c3010e532c6dd85a7066e1bdc32786590e0616742cf8dcf05d6062c09680a30f6625445b842ff862624e417f43d3829a012c024883f1066237c0c295a3056617fa189c087015e24e41898e0d06aa0ac45208e190b461674a4f8df70b4e012c0558aef00720f4c1dc806106c606f444b8dfb11460df21e9c9390b460ac42ce949f015e37dc1898aef007238345208e19009602ac1e988a51bf62fde0de8060914b021c1aa85a72b6e0df21e9c9390b460ac42ce949f015e37dc1898aef07a638340438a411c32169c32c87030b3e111c2248bf71c7a0d046fd8e0705d20df42e188a5031620bcad182ef2cc92fde05789390562290470c86f70dde1dac4464aef815e383404382b1148238642d386f70e0216742cf85a31bda2bbc02c83b91c26)))) (q (q (ReplayFast.packedGroup 6 0x92142c2b302fe0a1215bc2e505ce4ebc37d86552e050a1e15b828701ca1d528e0c5970bce249a8dfc26105de2294bbf8fb0801b082c006506fa0de07d47e55005a37e470480683e1200947061f183e5238146fe8df900707d24722475c8eb274648529abc3b308bd3d2e057902c89e313c47a5523b818e2212199c2f303aa19d419982d6a3d713a49ab47dd83aa1f72337d22723be098c183866e8d4b24d491386a51abe43640ec8d5d1956077a352c1d50d4a0bcc4748d5c8d4b24d4913893b0eee0b5c8f5830316ca1a9491d8d0b03be118c4748d5d0e165adcb948d56929b19d44a6543983aa0bcca8e542ba856498a6c8c0371b2150de23594a102b61c1aa18c3b329a1054e0a9816ea8270e940ed54118ca2196c214540d8b6a592ca8753ff8062590c04980010fbd4ff601e83b12bf14fde2da979308d61c1a456c0c5006e3282400c8ad10014a963b8974e9e974ec47a545278d4e4a92292c5250a4d067e0ac819ea17b42f41f48fd8a7eb09841318ba095db2bb456553ef9692152c5ab4c358e621cb43978c34a7db2e441318ba2a75b09849d653dd860a0c2461745278a4e2aba424c23b10914f661d284de82ef16d40bb53d7878a1a7c21453cd807200ec151461b8aae186a9d6c25f18214d6601d81c100c14a9605493cc9efb039c7be523582aa05d24d4c26105de26a27fec1d52f710b7e0ea82de9fbf1cf41c8838527ad2bb62a58abc95d704941a64ae9889a111c0304ae797aa152c5e44ae583ea2b662d3824e959b017402f825a957f1cf4be94ab3a0ee420c3559086954b07c47fe4a918152136a53dcc49060e359a293ca5b06162a1a292c5250a4d29960158029004e3f7a4b2c965195231441828b6e92cb2594596830b18212596184830716310a163988284919b169c1d1947e9117302c12f8ba28f572e9c12f8c0e8f0f307412f8bb48a4f2a6c1828a6c8a4b0c241838a5885fb0204bbb424f85fa2a9418b824e85fb093c2938aed0a4a0c7417e452595d6093c2938aed063a1494548458f8e260bc4bfa42fd952207646558ae8849f093c17e858e8c131f3444542fd849e0bf45758ad90c121e1c4968abe8f0f1e1c90e8ae88f0f149c5768745245a2b32304cad905fa2bac1278609159a147c5598aeb0a4e2bb453d82f1125a2afc39786432db62992304d22d15b1163e95d8aa48a7f0c243c342fd860214fc466424f85fa093c575853f8f8e2b62127c2fd0a4e2bb454887310ee6259456c87cd0a721f3c5748ae703b21c2c55282fb23b22b341278ab30b1e2afc2a5846318ee25244a38a7b11ca3e4c94982b30eaa18f428884cf0a7d163e17e8ad90f9a2ba44b285391522149c57681d9154a4764566824f27a62aca29fc0ed05ca0b9c0f292d285fb0bf49df8aea85fb2a442938aed05fa2a94292d2350f565fd217ec53f0a4e2bb44b28ad905fa13b49d6852515d62b9c566868b0c122acc6d58abf0b1e4e12304cad90a7e161e2768535088215742c3410982124d62292c9650a4a476229fcae91522149c57681d9154a0bec1a6834b03920b32127c70b1522149c57686730a3e1e443a2860912762afc53284ff15ca4a94bce824f15cd0bf617e853ea75b2594276933b08ba116c91c876d0d8a0d3a91ac2f114f5149e9ee85268f571c4c53d45278ae2149c1988a908a4f149c91a8ae88a4f1eac57293ad0a4e4f6455253ada75a29943d58ae515ce179cbc888f3125e603c53d53e7836a4b0216dc1d706120b6a9f2c3c30a214f669ec93dd8f7a2b629ecd3ad14ca0c942e095df10a250e45488ae70c422ba418285e7236d4f4e27091daa79f1c1c247835d010d485e2f0945689271ca494388e5289a171424987508a7f14fc90b53c78d225cea9dac2b30e561d529d7d29f27dd2dae5b5808ea73f151407e82fd115f0c5c4575393adba252a9bac3a106c54d9e6a5832f0cbe4a3c0c9969094ef29dc1798ba6947b5c0c51e535f84c2345a9aec54b1a7508de0cc8236a6b7139427081dea6ab1a3c3459430a6a71d2c3a4923290af082442b533f83e2562290fd21f060e0c2c5814f399e724c621bbc0e507360dda1ecc66912020f64485463585e218d299bc3c30d164d94c15894a92a7033c07a4811837260c2006c1a91022201c04a800b001a254a99ac27f01b54c86067849701ad4c6e05696f9226908de34f967f071a02a419796f1046d4c4e184946ea6171cec30287190ecd4b8e5d78aa928ae32b296fc73b0c1e4d8296dc31d069514b6347852ca50b03acad6526187861e4428f9260a483113caae407180e2023a373c3bb08bd115e3a4869f2e061b9c1c8945b032e070422b939b079e4ffc21783bb2509115ea2d86e70382065c1c887490d3e5c0c22b84c3251e364421751d38d46474a2e6c5cd24814b36864880b03014b269198428a57b08ecb6b47758eea5e62921c71324854a6630986c883fb19ac0fe52958a3e51821f8c67307e14a263479364a4e711742c8525b818e096a2c7c7cd0aba581c2c784472471186e38c87cd09d21cf43b286190c36496c9e99248a4b713a4b2e96071c7914f629e858ca4ab1f34163876d269248dc2c743f1804e00ac1e1851f07e148763e682c70e7e4872922c76306a1490e01482f12f01219613c8865040107f6013802903f948c610690c8a44702dc0d4931b1469142e349850aa437) (q (ReplayFast.packedGroup 6 0x413486390c3036a486a8a6c3c52db210927e6c96522723f348db50f595c608ec5b74d8b8d4e46e2488c3a70bfd16b648885ac95db2bb45714225844a494a635d2071b1633141828c6a9b17481c5c54d79a1ea4fe25f6cd7717da17c42f086bb1b162df41ef818a97db45342f38bed16e2062c1ef8d78a29b1aec6c08caf07be2dd2676cd0b2922357a674cce919d9434645e90bda4ce37727ebcce719aa152c6644f4f9fae3d3a7f8cff107ca0fa48ae4fd79fae42f282dd74b2e41410635396531f860564118500b81ce038482d4fad9f7e41048a6900b22de43440738facab171504a4a4fc1815e02d47e0557583de07cc7e854eb878a55d2a66c2f505de31f2843d3d7210d4b260e1929127f24d2a946d28d2be9493e648851f194d474601e8073071a493a850d4eb0d61426e332866b049d3f367e6823b2b15421e1e294cd2592100a835c1c5059933ce86b915323a241ac84391c701763cba676ccf319d90cc619880dea11303847d64fd39fa6422484d909715ca4282932c3bd24c9565605a8084ab2314e42c65499852e15c4192943e9f7f52647df484985da2124558558d8772100aac5c24f0bc22b6a7ebc3e507c23f5aac2c111069940ee7ee90d307ca433273dce7b017a02bc81d4e7b8f7239eaac1c0af016a3f12424cb3f18e6337c4248c22a12b2db45ab851f167d40768a0901d229e0fa47f74fcd96ce17845b24105820a58e273dce7b258242547e6557fa15641341409092aaf3045c1a6419b82ae066aabad6d9085155ce1e2965a8b87170c8a95571890a100aa4cc0bb293155a607080e720b9170e88985c322895576046811caab31914c0c555385060a048ad554da0ca414c13e905caa6b27ac513851f1411390e0638e428d571aac8028e9ca00f4014b7b46ab9fde403c355900691b301642794523817a58841f088d90a45415607080e720a95486c1b9152a9a70ee422f53b7838e4fe29a8c23b167d4c060618e428c2318440305247a48e428a8e4c3c5276d0036071800c80df01bc047512788020464a2543c9879201fa200c6470cae100286ec6470cae102284fd54723910036140800c8f7300c43dc50959cf642549604fe99fd2427c86e81b3224d4bc602f84f2a3a7072c97c4ecda5e23b320cfc1bd033d33a62f885e719d147161f08f82a37b0754abb4befa51e10a25f6c6a917de17c45f651b98466197c214510995f60bc455550e9804a11bc1ad509587460e748dc4297864a57fc14b87f301bd0b56333866b05a936263338937202535de9a88d891aed404e389885c8f6f039c3db4fd98f52505a793cfd91e4d3f368e2839723790a5e2b882969f8f208c412880f25f63f1cab0800b019e02147e647b9806a404a14bc7b9052e42543de91d2a12b0cf414bc7bd052d40463548621213e17d48938fe9a13e43a27ecc0bb1fd13c9e7f480bf016e3f622f4c5f50bd21fc214bc325026e0a5c0868348852f1aa43dc83250276483c054930084d7056414b826a9d7b0ee406582b49aeb021c6e18f0f1e4e2b9475e45f3a02242522f4c5f30bf217a46ba50f3a1e606c40dc91088d4b2f849d686a4a7d3118c8e046a5849e35745f08d33188e327c3529200a3a7474c166805f29a54c163269838a6032b34279524f82b200928a1c0bd2e2139ee05e8141104e20a43f888e71cf544fe01580bd249d3d2e05e8f4aa1eb015cba550a981c24c0409f509f836e06bc0da952921e9412e00493052be13eb603280091496209411d8faca03300ac3f887fd07d2574400793e8a0233f4c84d904b2142427c8089019004e038c1d190a8a27b548489e513ba27644fc1cb9142a2770e8c1ce913aa1d354a487450c587324312a94c1a52a9a4432a90c39f074e44fa874c1b1037243a2927c39f258145c60f7824e86cf00a42d383a306cd42a63f880650ffa5742847c31306ae493a845d08f215206cc84550f3a1e606cc8b8551987c23372847c1b10372423a808c03120212fde01d8bf6aa2f125ca86c49922a250962109144a0df41bc83a4fcbabe2521c7e544c9a84a1322a7dc1dd02dd40460179010a90306e4a4054d3abfe13ca05cc0b9017a3f72a4fd49f03bd5326312965aa98f0194b2c54a5817a5292a5bc39f29a517d62fd85f50bd635d297cc03725f148a683b8fef1eee45028a3d5d5011d44f68a383a322790c360a6830ca13b454424b9058857f0a0415f501da04e52b47f74fe9a03a02d405e8fe8a03b3f4c05c909c9f874a3c9144fbf9f7e40640568fd29f7b3f0c80e80b901663ef280ecfd9015a40727e1c0b5017a02bc7e154af89f61482a55c03701820182a52c0af2079527e2f397509f7f02d40578fbe8f83199c38587c0856b0ad422f548da6da1c44a46504f8d425c0a03cc1e100f208c2824c3f92a1d1a1634280709f8f41247e381f1209d527601e83ab00c13ce60708f38a93716941895013805e404a56cc1f115b1526605880b71f79520e0629356a9030ea4ac5547f8192117a824cfc7146a4122a37c67d2f9d51a69a1825309b52b9e5738beaa8ab0ebc25b84f2962f0c1c1848b16a897191c32b8404a22b0a7cb3b5111ad26203487c510da22244340db81a922294436888910d035a449a888c1ab037206d4888447182a211c2a23c29101bd5106073968aa84b048c26153a3837a066a90acba517a60c2458351c9a84a) (ReplayFast.packedGroup 6 0x2a967f090fd154a44baa78c11d29e2037a996c2592b513bc606386b52b524cb2376c6ed1de1574e0e592492ae6096a482c0af120953c6aa194f125b5572e06484492a9553c670e87d10e3653c2adbd46f29df0dbc9354077814a030488782a3037a4c84b71825b00ee5922990c6f50dfe0a9a80dd46f08563e8a35fc6bf26413bc6a77871b1de13f567ea94ad203556b694881532d2156a61e2869928de095ca4e84289ffb110c1a4834d1ffa1f42ad1c1dd0d4e08ca376c6ed0dea1daa938c44924e1566618492aca8631c6ca1894f1a46e53c27fec445087e48e2315d1fb1ff90b26065964f04b65c140de82c880bb01743154c35986a1e6aac6d4950265439e55482f5175d3fae32685be9fc33f847f581f521cd3f860f981ef1fc1200e0578802a90303aca4044db86920b1c1a684db23ba1f42a68cacd29a155c61d983ad06b5556622784490f96556275ec6751d794cb612c932caab348e43b686c18d821b141a8419b837e066aaa5c2c500c1542e63e8cff03b230b2a2ec70b28b953a633086cd03ba4ff421590e8a96b524ca59cba305ea2a72a49c2f105e629ca862c1dd218952365bc8b1b165e07645ba54238e1a1d4aa06c72f0e6230c2910c68b244214429afc77726bd4f7e0ea8774a70f524c37353718e2608a28e5d1fb0fc20cca229c45908a60182466c1b311993bc606f94bd1de142168e5908520864d460749335815e587a996c6bd00e14c860648070a6031c44a9c52fdad2e32a282ad055194d3b46446978686cf021c1b38f831da14ba65c692fd198d4af66af8c9f03b2311a82ad0551ae54a2e6b68ca303b2312a933cbbb156254146395265862e04da6ecc08707d20f846ec524f9ad634dc28f8ce0a48f25244318a22a48354148fe9464a44b493c63951c3989e2e548e18a8ea43735cc5f591c315c545be33a916ea38f1e7c4a391fb0fc2471cc008635066629e28e3d7b1194d470e385867504c245be0ea887ca2bb40541059052a2773544c1a8d54a18b062411850c3876a563285fc08707460e5c7cf505583b2313a820c31d058a0d3a80ecd6b15ba328c4a68b68a02309ac6c886cea01b240cb1d5007806e00f42134fcd832e00927e3c7730e5a4f7c96b4fa38cfa5ce242dc85b0c964ba25c9c26304c22e4a124c20d04913cc68fe9312910f221c5b64ebd8cda093a4d4c67113512fb665f8309170921267d18a3084d700dc98040f797da09ac07b8345066e0bec354822109ca4a8493284e3006e4ec475e856d0236212408681369093525407b84e3006e4ec417d834501ba212424290049d7b13942a18af523924a8401b9225014a3cc44b2949f236d2fb607b833704d6499a25cc6672c8a3172135c10d04d603dc19b976c84d703dc25b83b90d520d14a6883d5092212e4242826a89730bec18080f7007224240e184b9096e552c0d2923707724ec47e386a9068a48941a094d107aa045c2728485265e3af4532909b17da403c8bb91c7238602d407395ca9f8f1aa407b83b90a8653427dfd387041208348114f7f83b22c62766c0c529a53aae94796e89c83228c1bf40f7890203da679d5f1204d035e4118825101e4beca5a80d69567033cab049d784762aba443cd73194e2fa44438d64937f02f47bf42298d1608a248fc727123d255e336948c915b03a49ec4787a7ea1e1a42dc69924811fee07493208f73038499a47b38cd64af23d7c3971df109160d48244844b069ca59407780ee08923a1cecd137d1aae0e3940c8d4b1614755469d879642fa32dc68d284507ae28f81ea8c930ee472045f389c2602228dc56d0a35139e3e784e68bd30cbcb76456f816a1fea023c70f008d12ce38989d689631a2434e44af8e8e542a256c7472f5d106e1d390c485c33f3c0f8907081ef03dc0868117066a0d0c17d95992f4e138c24282e10836027cafc441ba48e2acc3558411a5f6216a170c4e30f5e566435488ad0822106c6c8856d28b60dc420b94e5058a4cbc7e6426ba18e56e486141cfad9e009207bc117039e043499680f7069e04acad140f7821a03dc0e7826b090a4cb4802834f064215b41709005156212b4851823b22dd12b6802956926a2401a170d0d3201a421480596f684d755c40e7c10d01ee1aa421881cf29a60154062856d2b3204d418180dd097212bc25b939909ca121c242826b06721c1c90d82e12bae4104912851b203a3b74b3984b08673194432d842e84d7139490d93be839f0ee408686a926e21394242955906724a2c0e7809f082e0ad43408663015215b423586a9069e04ac18b89570c422fb467941cf890a1924aac86a9021a4dc4272833921ba121c23583b9069e0c7418b84ad007212e425b870704d6575c2ee92030c42073c222806089634d6c35294e921e912b67df8043090a192486e9559090e13941ea86a9092204d425984b1095a457413595d72ad217749018a65027e188480888270be617a47e343398fa21d0c2b783390f6517ce3dc8fbf227617cc82a92c08c93192432d8408a6e3139490d9370a51715bc94555a38ada109c25b8134ab3304cc25a8138ab2f1c2c42e552982420d3aa48d13920b209fc894532d89ca486e354829724353fa6a948fe8a4cf4cb4929c56d084d486e18087d0a40f000cab0495380d2254a8dcc1b50f6d45be86a906d09f62d5a803cfef200e41da8aed0ab2146))) (q (ReplayFast.packedGroup 6 0x22b426f918323220e541cd837506d60fdc8c48025211e57340ad966c87d71f448d0436f8d52110c8fa919086334c8c06680ed003e0c6497e8ae715da09840ea82dd120625041b79429262d0dbe0769323019a007c18c92fd15ce098457681d505ba220c4238fd70cee03ec9c696f506de1334927831d0d160e0c11c81ff07ca0fac52594d11ea90dbe1b793ef064202a44788253045a537c1a4436fa5fa25343204319a64603b48ce90b50286208c98192252dea4c8c90c9095015240c40578096819b506400fc01f019a03f445740cd803e152406685671956077c3c9871d0a82477438f8663023a020418c8ca91ada0da65718beb1abe089e17782610be2089a18cc7730e4a0c64345978d129625244a3933d120223949498369257a0dbc2ca870d0be252c4c0396b30d5a11841eb93090a1214865c987aa86d31c9418e82ad1a662f8464f824f1a16337423183c305de0984387864303aa40245b282371aad0c666518d0f1a6e2f9456e8d5928ce118c17781d526be211410040cd824e033217fcca317ca2b747cd8d58819b152400f80ff0252048c07680fb1956077c3c9871d0a82477433182a7019a4af494582ad8e1a17c4345978d26c6252c15789012a020d22153cd15195234f45f58ce71abe1ca423183c326be233c28840cd8a8232ac0ef87930e3a1c9417f87050df211bc15382ad06d20abc0bc819726aa1e6c4a58949128e23cc4729293019a527cb7d94231aad0bfe65581df0e4a4774331871f0a821e4c38e848f06260da47a9843126ae0174b8b93550f36252c4a3890125260334a4f86ac819b343c69b8ce100ef118c9f2406d8be20c6200fc0cd003e01dc08e80df0c5e0bfc03694951b0e259496996c885ff007c03b80df019a04cc18b9323232e42cc07490b3205e02bc4ab4077803e033407e8129024e01dc4b2820502164c8c8cb90b301d242cc7ff931b205d01de991917e803f033495d831d0a4204746c580c700ee04b400f86a7204a094c9d887eb25b653c43e886ed2492574c30c94110d09007e29080cd25760c746c58077025a047400f923b2b964c8c8cb90b31e9603a44ab401f8a42033495d831d1b1601dc096811d018e4b6ca78801f0fa2096c0e586ec803f4cb49358ef12dc61bd437f9411003e0bfc9cb4077823a0c743178133292a01dcadb923a8a43033418e92bb1b16181c35482570a41181e95d86069b170e0c1a486a9058a148693893230a41361e20c8131084246ac83f91af20c6469c24c941292af41ec817961f21651fae1a3908521a5181e99191970c0e1d343e8919e8c0f42cc074827b03be0b1c8ab810b1ffe02d40a4882710ea0b040d581b122364a4487f4521a32e42cc8fa918e89b7076461e441d863a552c1a440cd819a047420e910f01be0c5cb64909f026600849699494883b03342a484db0ace037c317811d01024c8c29089572aba361c20e8ca91ae635b45718c510cce1fac5b7441da646362c7ca860712ca10727cac303064210726c5cae1194e35acbee8c4e9b0f0f1434c87cb2ab256ca4abd3232dea4894aea949502660c0c19090951246240c4a7940d262514869c681df20aa1c2c49983d512ae1f44945907d23363d9c85c906110ba050c07480cf126a208c41291df101e235cbc680d51c8e14845f584631f29255e34c844328de19f49f0835d29de1b344ab92bc92674154b7a922506de076428f8c3c8fd743d43f544db819a15242b3831d023a136c1c180c71266022c525923b159a096c96d8bf703961f4437682a294970c7405483689267031c99196f5244a5254aea924f2dc60984bb9868b00c60f3c49982c70e7e1c6c3b594310396096c924965a9267077c3e887252c6240cc8cd90b9294e344c05784d31495136e18e811d1266077c26d955d28de53bc80d834889b74c8c18e96f5244a5254aea84db026524ce3e5944489b7098418e87250e1e136c157829304ea217c8ef93131b0e425226dc31d0692094ca539094883b4c8c80e91c70daa08a21b7cc7319ce076461142c986921af41a540cd81fe042c07e8127025203b42a493230592107426683d51faa3f040a1882310524c0c45b80cd06de259410293b1012e0e5421f843720590dbe81594ad1ff103361a48ffd069a033420187d106de48e2266d3232dea4894aea924f2ee6098449987132fea21f40ea8a8e883b4c8c35494c32dea489420e834d2d3e49ac4b28449215a45f48fa917a883b4c8c3e5921b03be0c1c8e142c981fa042c99180ff01f6049c091812901da152413d841d06d24dc41ea8fd51f82050c411838309b61c6c96482c724ae480c15182c9099a421a26dc7d120c240cc070964287070d241a682c70fa10da681295ad0aa64a3c012846f09b64ec41b48382883b4c8c2a494c30d325bd49128d8b212a094c119865d0839362e9919218883b1a642a48349058a49c490c80cd212a2a446c5841d29d124ce57081d5194e35cc6b58c4f0d1624ca90dd3230f96077ca42921a8c83329c5f48d7304c20c243205371adea4894aea9095249e0984184864105e24dc24abc5df12ad1ba633687110dd1486e90d8ca88c8334ec3208d12abab2fa4ad4cbd50a3e2eea991d5d52b520bd499155d597d22ea41798a78ab532b841778ca6a90b1c948e353ff8e26098443e50fdac864ffc3ef8807000652127f0c0012581) (q (ReplayFast.packedGroup 6 0x3a046db8e9107c607d4558478faad6046c32386ef0f1e196438182e91f4a1da4043802b00ea086c9918eed1d2a3b1401981a725814bf637e81190c312b66043859d1b963b1456c8f649d1301d474480b71b6d3b0603a8e9f017e3a223b4c6f70dde1da43e68ec10dee1674323859f0dde1d945198a4125de4f427cbcf97010d1da63e687689e171bf408786189d833c2c0878ec09e174c44785853902393dde043802b0fda4b0497d8e9f1caa584c6db4f1b810e0d74748970b1b965bdc7334f0b82323b063e685909d47156406f4e5f9d02069c7424dc3810e00ac0a492c1104a3ae497d8dc31e363ddc72f4e959d2203a47ad4e259e163a540d78ec08bcb17947124d1fa5fa347c75153118f9a4c42706c035005e38327d2c087073e0e847d253118236164297ace811d2236dc5728eaea03b4bd480e9310a5fb03ac0748e8c9e173a547854e259d4603947124e2d806600c47164efb9df6069c7694eb9835e06a475c526780b2015422f441f883e02949334fd1804e3f4297bc1df1432178c50e52e1a5e654ac12752998c9e191c94c86caa5a3016402b862ca54b3a147128011010e00acaaf87ef107e5fac1124e359c6a3a340718e249c6b03840738e34a533576c367445384ae114a888d54d04fe444293cc0e301ce413225fc4bf01bd499e21090e8833b0a8caa4819ca23f447caa99064a49f017c16647a98f520d227cbc39707423e5a923d50b1a0548ee93c909e968331e467e8309168148869458708a40f1cac90351118506445a317d5830c5e3f724ebd111229121664eb8b38848b06a41058245030620ec42c521f84ae487a10bc693042d487e01c97fb09cd44468a290272282444483b50ed837206cc8764249836a0922591cb8d16462cda90dc4d725c210ea903c72718c147d6159921e820b04149ce51e1804a4e6cb444f179e2e130a8e3c0311046209c40792070fe1470e06e831d027546fe0f881688c231d2c8df460f8c1e18428dfc0dd28f207a28d7c1df17d62e540ec8ba8a357179c2f88b70a34f0e942e8420182ca19c4100504f8e2a491a806d04f2ed525b6184900d12d9467638793b4a3331dcc34981d3252d19be3378b9ca32f4cbc1275191a65e54948e451898cf24a628c1c1791e6116b633285aca2fb118c910517b8476093a88dc5970d221dd27ebc72f1fad093618b847506560d1412691e1279143fe3858713179d3f363a4971700e60e347e650b58e36510a22ac70b2f59101e22a867d080d42b627685350b11423e35097069faf1cc47eb50858bbe1eca83fc70b20f7301c3898d94a0c708dc0c5504f860646fa818d32f190907fe335823b03a607fa816c5f119253f1e2cb8fc6a0574f8cb794d638e5e1daa36bc6d71ac5407697b92e89fff1a7c1c3860f2e0d3ff606f813a9ff3152ca3b4feb8e161d427ebc725186d08de3a482369fab1c9c2e2453d888214f22e2c6890bce5bec2e2817906f230ea11bd04f046d358e37186dd0dca358c2874fc1973e07646024b23964607645c44fad8e4a5cda136c8e50e1e19942f8826d1a2d3e6e18590d09f2b0c94a1e4f618e4216da2dfc6810b7d223e3ea888e88cb166423293089e631a7cb1b4ef18df61da2288cd630a210fbe38983ee8b7f0dd439085be9c9717c4a2b4d8ba336418424b91a097270c745c94d87846e4d9a6b1c7772d392e4e2b38932949702a44abca912f2d186637b861892a71f2caf6493384a602a4bb8902524e122be0bc973e915b179c3e048658cce1c2c345885d2a7224f449d88f311ca219216dc3092f120b6a432c5e7123612543a8436d86da3faa422c71325492026389871117c11fae39d87192a0d1eae0998419026d1e4e05996168ed70c2479889228eb71f9c49f8c5c8dff4c4c8fe95988deb0c2c62546f189de4ec2058d10f05990036058800c8ddb193c2b4842e8da71a6480386531ab61b4a329c64b0ca61b2235fc6fb0ecd06260c4822c8d6f1bc437c87668d0b358c3ec464192ca4602317d583015a407a311c08706ba512a30cc6ef0e061c049e74615838a05ba303c6ef0dee1daa26fc6170c2a01821e4c1e10791133622186992bd6392a237c3b726b10bfe333943a85fb032c36286e6855b1d6c3ab8706854f1adc35f415b92a62024a4340cd818e01c200fc2eb02b632ac0ef80cd003e188c8ee866315da1c74676870d07ee4bf457381d505de09840b28f9b05fa2192066c15b019a22bc07e80cd82b6007c066811d2b160faa066c0cd02b632ac0ef87930e3a007c076854123ba56f433182a702160bfcbc6868b1296251c94991fb099a0ab4092833d067e11bc7d644cd9a1634cc03b8cdc88df0c0c18e92672d664af21fbc0fd25760fda1b7c46f25a1056e0ad801f06de443c1fbc0df24c90dbe07e815a86330bd4571415b803e056c1b783eb26460474aee92fd01520c640eb931715ce1c4c130808115da525433a886502be05949018cec87d704e409a831d01bd0dbe00f9323216a4664074815b023a050c413930706de1d348cc93d909be4c748c8839523060324a9e8e1c86df047485a95dd233a077c1f5836f292a24cc18e813886334fbc5b7415b819a03b4991815b25fa2b9c576826103aa0b744818941063248046b94319a4024c520add323003e42d40a18827260e03ec8cc831906de007c85a919901d23d841f5874d263a) (ReplayFast.packedGroup 6 0xe42ce859f0c4e27fc97b8e6c80ff151403f86f7034614e4008864f06ce12041758a410022101470581c924e110160088ed086cf046420242eb8d8e0baa0d1c545023214e42ce85a302364ef40d181750b3a35d49918ad883470464202801103460d9a202c10f02364ef429c848126463a5478d436782361d0a175d40f0fa108be008859280ff10142a2807f2996021c1ae853900fe046c9de82eb224e043c08c822f09024c8c7b290ed0e2d0bae08d93bd00fe14e4117811906cd08be008859d0b3e5c9cac78621292e1aa41d882eb045e532c08c93231d2201d430341ef81960ee4b3e407f8a8a120429c811b02324ef403f81ef080b043c08c8419273107be008864f0c8e1b340f78769080907be323864f0d9a004437b859d2ad635d431181ef0a323f643e845198c8e193c36689a115b901fe008859d0b3e188403f8329abb61b0203fc6470232168c2ce95550022167c31085df021e147432786cf00fe347c712878f00660d243dd8303014216bc28c818b12ce5dac517407f8022167c2ce86590232043c32b95c9076217dc3ce878f0bca0ca4096807e8f3b168c2ce95550f3a06bc9918f0e8f3b4c8c762478f9f4a3a247bb47698f521f423b2c2f5049d1d0e008859f0b3a188494c864f0c8e1b043674367aad60d1c1b346079f4a021c1ae970b1d2a181a38bc78f010e0d742ce970b1d2a0ba44f687168bdb0044327859d0c8e167c31085ed0d9d188e3118011010e0d742ce859f2e160ba47b28ce919d5181e3038e5f029220a445b843d1df5181e043802b00a64b0445c843d1d3d1016008864f0b3a191c2cf86cf0c4226847a38708856b0bcc577428f87c23eaa10dc59d1bbe093a0f9cf231e02082c70a401183e60a3c10d84050eba0ad401d8743007a00e471a94cb002242fc3a18e351d1a4a947404011807a42fc043802b005a00e400892c085d3021c76285a71ec90ad6174821b080a07cc043835d056a1a942b4c79d24f90ad610d86070ad20ad4174811c8ad30ba4043835d080215a23a1c743037206b477447439e8606ac7824717810e3d946e58e67074615ba202c1f30dee1bbc14787671482101410d80370e8510160f986f70dde497c147c1f304361bdc37787610ec60724ab584050772032c14786491706021c1ae859d0b3e4bcc4244405880a086c3b187610e2e193c32386c9143e3eea38bc21b0dee1d8437781f30ec60ad4277956b1c860d9e043859d1ed23eec6f48ae51dbd07ce2ce85a302ea1d94043835d03e6086c38b87690eba3fa41ea879d065238d400880870b3e16842728f8319723e7caaf83668ed30ad41a8871784361d8c0f9808706ba1d9420083b9051e55ec3b0802b0b3e16843ce8329002238b42728cb9217e3acc38b92c08ecb150c0f945198b3a167c4d3899d28e6267a0f9c519043613bc17481f30f9a1d943e582b524ce564c08e47658f9651fa381c08706ba16747ae8f231f6e3b6452491708a3316742d18175043607cc3ae87610b3e16842728cb9056a0ba43e6874d0b3a14642b48d751bb22b640f78ab08c0f37fc3a145199d82021c0158ea71f6e3cfc9bd8f991db2039c01a88cc85d3120410d41f384361bdc32786470dde146436587672ad6101430383b928fe0ba20f7c1ef03e636ea303c5190dee1bbc3b385692ad60ba22b4c21b292a1d0a28cc2b5248a086a15ac08706ba046c3818519068a146408b821b0236021c1ae86f70c8e1bbc202860707722904065856905691c5e0708e508c0f146437b86ef2596086c202811b0a32045c1de91d31f7237644f593fa8ad34c7c3b345198236021c1ae8703023610142b486070a321efc08b810d25aa54d4086865926fe49f228cc11b010e0d74381821b080a1c5c28c460784361464202811b010e0d7432786470c0e1b2c38187179d9a499c9fd46078236021c1ae86070e07045c86e46078436046c32387170a320ee4202859f0dee193c2ce86ef270e187c80884050ad2181ca9a93fa8c0f046c38145698236167c2d0821b09ca32e4043802b1d4e3e6403a8035072e15a43b0875d1e7e30547db45199956146408d8405010e0d7420081171bb2181a381c10d25a9181e176859d19ca33744f5940705f64db45dd922510ce2ac228cc519010e3b0408d859f0b42086c2728cb90e9a00ac2ce85a31d4e3e649bd8fb7006a15a43b08f3f01ce23340ba8ed88ad3046c7dc45198236021c1ae8401080a167c10d864f0b3a191c3ae86cf2502071c7dc81171bb254ac558440589da086a174c08706ba1674970421b8dfa186408786fd0c32086c30387690b3a167c1748cf90a864e1a175ce0d17fa383a174c6590e06046c174821b1a3e1da408c8cab26463c6a10dcf0b05d6101408c956b02361d943af859d068e35d428c878f04360b1c50d85e51d1215a250dc6f70e0200e406f9399082e3c5a2b4c08700563ed471685691f2e4b023b2c405023255ac08d86f70b3a167c3778765146629040e693d1051e3a247948a1b1e0e3ae49388033010e00ac01c803d0bca3e5c9608e551b6e55d49114a1b810e00ac7ad8e671d2a372c7628f0f1dda0e840f880332445101678586fd0c3232acab592fd080a1d7c3b4811b0f1e01d432c870305d23e9410d87cb068e4c8c50d8e951b851e3e043859d25e91016043835d0cae191c97e84052ad61da408d878f1d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49dc12787112fea29b2201d22d14c1023693b922d040202345b08b5926da219c584420185e61162046d5a1080602040ea84410aba401c16792770a6a0f14381914d2db2022c04683790b1242b426784e11ab60184383838d01425234591936d127a211c1008b11161a076458047078e0e1c5c5bb8b7516f22dcc5b88b4b0e4e219238bc7170e86247c5c58b5108c6152c3d247438d1e1a245c347078e0e084438bcb8116f62df47fc8b4c8e0f2dd48d58b728e0711042ae85350e010286aa5831d03220282201c55d0a6a11042018701890a162233ed7292bfe0e4a22cc2ef161d101e29a83c5080e1f3c29a83c50cfa1a646b492ef2a6e031cb1a405d88b20172329c3bd0ca6356a152c6f305491bf6184945c8def4a3cc1480248ddf02d4b4d42bf832a0afa376c69300fd0f6e0e983da8dab1dd449e46d18b2e5aba367c72b28bd1b368f58557089a111c1c8923912551a16bf68685255d1b2e2ef85e7303d1b064bb8fee8d7315741e58d868d4b19a433b8af88d0b117422d954a8023004435c40cd80220332156c01105590a660088298854f00441534079802201e2330c01127ed1966008943680e300440384657802252f2053c011014d193e0088bfe8c8f0044492407d802201f2115c011045518b6008966c8c4f0044a9f44bb802212ea311c0110cc1188600887068c33603ca8982f88c0f19d43398aba8bef075c9d545f59e7a4b022f6c23921a116862d087088bcb193432a86c889bb23ec26e45c98d1e178ca9845afaa8e48ea2d4c7130e222ef22d1cc2903b231e22d0cd4f1882076464b459f98be36322cecd8f092a15a228cc4cd0eb110d638597ad1276239449e89010cce363c89b84b12dbe5bcc01981a9086a14622c9d02b0ad31c9c284451981d6469a284c6892f1d13c6155818a899b1b64bce818a88a31c943a9442d8de63bc2200c54b22f90d9e17893fe86531a4c4b642eb8d0a109a174c4cd0da10afe8038eaa8463097c11841a38a6a068a031c0e300c50a3e05d8f3885171c94903428785163c4a142c51f118e4ac436a83c30dbe5d0c284424b8e560a1a123c03b282908c61858284845f1f34278421b8352215a101c3b11ef107ce1ca835e83471a042284175817646e2050d3cd20b5021e37d91d080ff19d43ee406383560afa008c06300220a3c175807f0dfa18642b688d880eb39043ef406380fe021c1ae8569051e07cc031807f280e177c03a85a30b42080a03ad3bd0b4616740ba86ef00fe191c3ca932305d2571a031c1f306ce0a3c04385a30b4202847578075004a018c10d8de507d202143fe92fb113620940d180750291068e043804f01c20d7c7278355137a3e7a050c011014216742cf85a30b4218840d18203a7f6029401240a186ce07cc1478011010e16742cf85a30b4202847578e9f2e4e08bc1de832926b20e7c1f08ec12b9206940e38e851d1a3a04019802500c608c46db95632032080c15d8ab684630a3c08b824715610286043835d00ea0284ac08fa907c2086c6f295d9116610da10dc07f0c8e1bbc08b8795085a3d92050c0110b3a167cb938621045e0ef419493592b9206940e380a11bb20044043859d03be27a466e8ab11776371c15d8165227e3b4a050c07f280e193c32386cf0cb2045c49c93bd04621eec05086ef00fe191c3ca80870b3a167c99195c7244a42544438ec50b520f720f9c367051e01fc008808700560d74753807503e63edc1d1821b07aa100486e83b91eae032443d849100c239dc0d2824b1c9200c407093bb1565092e248807f010e26f4adc8f98843701fc1b381f30b3a168c12585190436045c0ba87028a3301fc3528fb8843701fc1b381f31f6e16742d1817500fe021c1ae8a49043510b69de9322849701fc1b381f31d4e0a3c043807f1f6e0e8c03a801106ba193c2ce8647111a1b3436494cb068e292476c8f3f142e51020f9c07f1d4e01d4008808706ba16742cf97270c4208bc1de83291e461aa4ae49359034a071c79f8f0101ce092ca3781f2849701fc0438397073e3e647d38417137a38540068e4883e701fc78080331e46021c015824b278a377ca4a81f286530044954428f851e0ca41b3864f007a195c01b8579085d0ca628c828f06ce0ca421685850c8e193c36583b924d510b603f808706ba191ca7e85850af2195c04384e1085a0fa46f489390dd910b6008842d2f0d146614780110b3e1674310864706ce1614b9392ee86530d9c147858506510a3e1b3859f0b420a3c2708cb8851f164c28c807f010e0d7420083670c9e195c323828f1d5e3a7c1f0842d0d9215ec212442d8022167c2ce8ce919d60844678428f851e55f2202c7cf0b190a3e03a85930a32021c1b3857b051e193c32386c9010e0d74ac0807f080200442ce859f1f763eac6748011010e16742cf83e1080a33ac67888b50422226c2168f9e8b270d9c00897270bd9146603f83670b3e16847538fa700ea14647db85932afa32e44de84911c9203840a080e1010e0e7c03a80110b3a167c41491c7116e17d421d459380fe15ec7dc4519810e01fc7d3839f00ea0044015859d0b3e18841de86a92b9218b479f81a50382039c7808033266510161f0843c86cf1bf403f8618865301fc7dc41a380220ca203fc48100fe14e40d142eb802200f401c86f70e02329446c85c913fd068e00892d1007a) (ReplayFast.packedGroup 6 0x13ec07a44bf93d245220adc4bf02b6452c07490a282b7138425f90a301ce44a40ad90591e56037c28bc28d052a029a25fc15b20b212fc83b81212146047c81394e110464c0caf895851fdd12fe29c90a302b6416425f914b229e03b4419857922a213ec99a90271b2204ac89c8517015228bc0a088231032236c079854f20822c5a517d0a3088220d2419c539214645243a08823260602f42c6815b20b2521c0969026897f428c29c815b20b2133c2c588330282209c43a8ea304f61644091812f025a41dc89c9027097e28fc7f7820f0192444c14991292cd2454c50dc3bb26b120d605a80af1fde1b06a4a90268aff046c1a645758bf60ae4a8a415b82b620d48a4857f229615d48a884972146043c08c86c120ed20d60ad81191fde428c05e80e102b6050441292fb106a580c4f2c489228120d60ad8067021e41da0add0a302b620d42bc89e5229520d641a859082b7428c0708031229e162c2c6815b1436409c0628485228200ac085810d1b223fbc0d280b5239e0fa4960882507460e5c97d9153228a5124af088ea943f53741c742e185c2454a50dc0e129c2208c981810b13db57c47f74835a14603848a791490b1a1d0441292fb13da41dc41a90272c4e213241ac83501c2453c3a08829116e02f421b83e5109927b685180e1229e45243a08829116e163405e89ed204e20d421b848507c245024f6c0bd01c258743a0415ba14641dc8a7857922a213ec4f68f2f02b6451420b902693db033c07080af204e105c8a2849f1dea003c51d49e593da3fbc0859077082645141cd86e78932076a25fd14f01d202d40a0882513ca4504411880f00ce12fc82c80cf2b621b9a25fc4bf1d45285e248969a897f03a40a0882326063cac0979139025a409cae09113097e0a6c31649e5874257621bbc10b229603a47f780b50282208c981837713c927b607480b50282208c981841919e50dde6798827260e047c82c837713d3105c8a249e5a29603a48a780b50282209497d9149074a589cb4d9027024e047c84e49bd817a02bc8a48d91204d268601195c2909b042c7f7483587325092419c0bd015e452420c90268dcf104c8a240719e5603241fc83b300e219e4b3d42e187aa072c170914107d252547f742e183960f5437384852296072c0e6912901ce071c87580290382444c01981a5292a3fbc05a92c305c2526c8a246e78382072c8898033039a44a40e390eb034a016c02b851d106620d426f84850396073489480e7038e43ac01481c1222600cc0d2805b229621343739149074a02f43f74835906a2324073802906264514242899f2296012c05e84d7229212544d042e18396071c87581c1222605340d2805b02d252541708fee934310648a8499f890a4b0c8a546ef81da072c05786ef1fde0fa48a084852296267679a882326063f2a377c1cb039a15be08b835085c30b840f8846f076e020401b91d300c210ac47590a3222644a4086811b0066039c83b914f016a06940408027090a452c9619145082e35c41d283e50add0b862378081004e424486d80b50dde00cc47590eb021a0b844ce9021006e10ac87b80e7090a441c9f383a50736441420b9102933b1bbc87580b508de436c10590c92606208c79a8485220d1bbe0e592c5293a00e48819051090a441c1cd84990ddd1ebe82190370f5e40f24bbc76d239a077a4b6c72523dd196e0e9823b0cb5259e4a589491202239435698270ea124e62ab84e90f92606a495c4e5196d24961f296f691bb237446d9307123f208c26b891b8096050247dc0cf05060352466c20d149922e68118281202922b6275926a911b0bc41798a568ab7156ca4c88878a72162a43dd3db24d5219639293470896177c2c884cf1fd5215e42b8a7705ea0bc4550485799362b541778bdc909b164420c858a90930bd43fa41fb8cea1164b5381fa8fbb00e49c5442fa5ae246c2a493ea884b10bca4184248f7f384c42647a9a6b61e961ba854327e1180e3019345252258a23cec71d049d1e5634488ac8f1f0c0438f95bf259e33823c6d717007a3f323b4d5ad2522070cb9f46099992182466887c70e0f18249df8cd08e071c2c39297348c1333242ae8cc90c121f3c29c98028c133324ad08cd313ca333433383f718de1c0c18e8707199e0b1c92a8609045e0bb41ee8b3a8e0f2edc6668cc92b420fdc63787030e0e334c33389e507be2cec35c927e8e8714e42c4470799925684669868b0cce10c45db82f107be36243838b3a8e073324ad08cd3183e0fdc3818c6e8cff19fc3c6471786161cc4ba247078bbe179c1558cca8e07163c5db47018e7a1c6c2358620897f0a8425f453d8e26480417a946c8a6b0bc4a369632894b202c89a44598cea1e12211c72f26ca152c23184a4880b1d24039429795a2526456b408d8aba1c02036c53527a60a5c3e387bd0f9a101c93b922d011a2ddc5b08b85171a29ac5a98b892f1601b4587408d852e1f342039277245a02345ac8a6116ba2d7c5848403a4024cc4725408d852e1ef43e68407011a49dc2ae83f716722ca42a58b2f16662ce459a804716050a5e2ae853c811b14d4220855d080a108c046829714d60bc452b4297811a157429a84410806299c2c682970b11100e046840308b224b4535855d24ee1104533824f14da297c8568a570a96011c5344459811a29640468a6b011a)) (q (ReplayFast.packedGroup 6 0x2d4009914b02b6416407080cf082e451499395b080bf004c8a5815b20b2005481381f320ee504c02f950c83e7004c8a583a5214601c47f780b502b6416400a9027024e4544060c4972d3501c60f990a302b641640708283101e208c0608015204e0a0c40988a900e2105c41991408507056c82c90a315660a0a0f9c15b20b2004c8a580152a2e409a060c7412291004e00a9027002603046c891488183428c05e815b20b2038400a9027018245440938131090a050441292fb2af248a2060c015204e030483b810d15d50306851815b20b203840608fef2dee0f8c51d40c182b6416400a90272146004c06094ab17060ed48a29141093e578ca6a8ab282b7005481390a3002604ac0ad89bd1b2245242bf914f06c20304a558b83072a0ed48a2914106aa0f8421b88b5113607ca1b0c015204e047c83b812b02b6428c0098d91229215fc8a78fef07ca104474e415b802a409c08f90772146452c07483a72292056c1b08fee82b7452c1d39149074a0df400a9027025a428c01b815b02325a6c2488331022e007a1d3c37d002a409c0969151214600dc00980c500c20e541d69145092a5a6a1bec015204e04b48a890a301d2047c83b8037002602ac05e80b500c245247f783ad023245148a7849509f623742a64015802a41dc08590a3002a41dc1be812120b20384a708823260627b21bec01520ee04341a642e19036579a00ad0a3002a41640a6c0e12669005600a80ed0122428c009803905c203a4073914b22520a44a238491029a018427297d8802b005407680911e5644e4099820f22260d3c14394df0e02536200ad0a32192005482c80e1260605ce41194e0802b005485190c92606208c0768f2b02e60df48948287074e452c1fdc0e929c10e9e24384d9222a18821bed30310465a548514173802a428c8649303104603b40578091027205cc85194df096a3cd48a5437787365a6a174c2810389005685190c92606208c17490a3015e432400a827b2606208c8518013059a04fc07080e920b2452c27280de85d35a548944173a252039c09f4015a226428c8649303104602bc09f90a32192201c41d90cb21d6226c009804d009e03a4966914b0296005424281732c1e45020e2c0e1291105361dc83b5075e275a02fc4972825004e00982af00be41dc086835080bf428c02f83d50026039c0a696f71fdd017e02f80132146039c0e28fef05d2105c8a48361adee24941f189e5229d0ba685180671006409a170d3352145071600990a301ce4cd4360405fa14606940099145029a3fbc02f8035038a02d40138b3080bf05347f780b5004e017c00980e720ee45140d2914f05c2409ca569487100e5314377915285c305347f780b5004e017c00980e720ee451401a81a525825bdc1ce82e0829b004c157856e80bf004c157805f1fde04441a8405f821e004c8a2814d20b2038c851805f229e00d40d28027016a0fa44cf9140838b0e6c1cb914b08fe45020a6c013055e54a206dc03500560e5c960405fa146416400982af034a017c0ad837701b645440938129204e524405787b721521d3424884f281b7428c00980e3093e036c81381252272144c3dc40db815e538406b884c8027069402d805f225248fc0e281cd2226454c851801301b60534174914506fa0f541d383ff228254841b043a78b86452405e90eb0052444c019815b258203a48a58485090e5484b6c85bd0bb2355a1bed149017a073406d81c521d600a402d805f247e444c01981a502b604648a792c101d2452c2428487228254842de951885d344a4851814d229202f40e6801301b60714875802900b6017c91f91130066069417492bf10521d02174c05b00ae017c0ad80e101d241648a5945526f2555a0a6d129038a073400980712a42450406d90a322a6016c02f923f2226056c0a6845f07aa0ba48a2836186aa0d841be42e9a25207340098071038a017c02d815b2146053422f83fd0b760fec8a79521082645442958d3309f60a0e0859076829b07140e695212282036c875802900b6017c91f91130066454c0d2815b0d524dcc0378835292a41dc8139487100e225445387f106fa180407080e9228a1d3482c9455229501c60ad8e1d0d3201c206dd15302b60e9c1d1839d229245048a28e1d06ae0ba2009d12921463fbc05a81c521d600a402d805f247e444c01981cd22a60694141914b00260e8c51d4013834a44a40e6805b00be48fc8898033038a43ac01490a31fde02d400992c12146013c07080e920b2452c0908291090a41dc06f9557228212448a285c3146620041c04013a1463fbc05a81c521d600a402d805f247e444c0a68033039a454c0d29139145e409c06d9059025a047c83b80670506452c25f8485228228cc3fe87f910622064b3288eb0236453c009854e897f0e9c1ce84be850703a41d492c081b7069402d805f247e07340e290eb2226053401490a31fde44e45179027016a454c07082831482452cad3881301b623ec24b9077024e4542520c0e122723fbc05a81cd22a6016c02f923f222607140d290eb005200cc242914107464afc3f68813105e23ecb329077021a23aa51dc485228128ce7f78067016a5624ae888eb0236453a517c0b5222600cc8a98065041e5704403883b29c6060c13d82830b864164aab914b13d303a4bf84833a1f245122a7d07722a2) (q (ReplayFast.packedGroup 6 0x12fc1998a210d160c0c90484370f021f44214803d006e53ac1ba89d11336258c56f8a188853159c2a48f6f0852251c63b89fe88531e04a9a87e11c32266a199c333088a1f2c0ef43c985e207ca199c4bf088a401c19987810e9a1f443d38549007a00dc2b2856b08520f144f58a09274e27fa199c4bf088a401c1998d690791144e4e689b52c5e26121e4c5130f7600dc01c813301fa0f22289c03b006e5d7a1e4c70b0f02152401b8039026603b407f95350a260f244f1896d1399144e38589fd12da279a1e4c781007200dc09980ff2a6a03b438585490ce64ea449a88cb0792075c37e8367135d0f264c887e313090cce3dd84bf088a401c2a48303062e0c74190870b07921c943cf894723f61f844e881d9066625721e4c9e3132227044b982630cea0f2221bc317086d136650a89cd0612261225fcf71088a289a256c03d0076290c34f943289471f1c52a44458aba401a21bc0fd2f4d109601b80391d2510463898778881f13843ee43cf8e6a4f1a1e5c7252a3e1d6219cc4ff28b60ef495081c10e8e1a7cb8180612d7211aca2d84e50e8e1a7cb8183bd25420704030844f088a3644a2c94e506721c841e583cf0c420094134851a880348cc21243ff91d204f21fec3a92e350f2617981a6874f2504b19430d8e1e1c345f9427787224a6a09ec7bf0ae21fcc3518f95064a1e849078739282e5ca437c872303be5e6c9c88277061a04f4641818b175230449f48c90861b344c6278d6517d24fa469d413d8cce04f46188c3d172a31242318597108904f6333813d1a6a2f8c68684631c0e21145b3863f01520d9c0768138827b199c0ef813d06c20c34585893b2c6509de9c88ca31ad634dc6b08d0f1896098c38584630b2e2474a13892912761e44670854304ee559c4938be486fb32fc60082ef15ed0dae0548ffc86c31714943891301520d84b6f81d12ffd0d862cb86890bce1714477928710fe244c1e0926c86bf08e4457413d84c60c140eb868d25fe179cbc8817f01da21bc47a80d30fd25cc409e430d8ee2077c5a48b0b16ce2d5c58c870b0d050b061e680ff12890aa653782f3173d07ce0c68c0503e61aec45d418d831a484c5ed427184c61cc437f418d831a301cad081de831b077c0c68bb103e614e41548b0d04e22e7418382c11786147c19091b4858306345d896b515021c24345807e84e30aa458681f30d76268c4968685179e1c242a5828504e10aa60c68bb1129a2a020f9ca8103e61c24121c7cf03bd07ce35481f3254e1f4416086bb23ed07ce16082a904862ec44d180fd24ea4adc5ce8b0d0f7a301c931830b1296251c92e87e12dfa2fe43e38317180a4ebc0f942c184864a0a154c51d04862ec49098bdb1346077c3e38c050a3e2f0c17d831701fa5b24be382e7213e4b4c147c36b0b0a4c12121c243180a0a0e3e381de84874b740ef87bd0f9e301c38486670d160f74586824304e35b6c5e14243a4262f6c28f8dab28c22f3c49a892d0cdd07cea018bf083cf06d40dc86ae834f60fc3c2419990ce53b2045c74b25ca0664350950303c212b2031c08b0791010e2a1836e803b0f0c2004019806202cc87e4011802200748194011a03e004403190208023004481b8043007a40e401c90150216006424290170dce40fa021c011206e00ec81181a7005200e480a80e1007a40e4021958300321214121903e802300ec81181a7005200e480a80e1007a40e4021839700223f14ac181f523f21fb41f492fb2086562408790168023042c01e9039072e00e401d9023034e00a40089029202a573c05d801306765e9a0b7c81d01e5007680f8011205200ec8118039202a0cd41a09035051e004a00cc3970736007481b4011807200ec15788b90022264c18e82a28023006c02b801102de4082008c011007240541379033022e043480f95832bf6405a008c03b007222e480a803d2072126424f903f208a004400c8579136d018e00d805702dd006681e8039202a00f481c8499207e00ec81181ab008612142408063206d004601c9015007a40e424f9045093240fc01d90230356038c008903d003215cc821901f294a12148e290368033004401c9015007a40e424c903f09220abc46c874d0e7e4e8400c8485206d004601c9015007a40e424f9045093240fc248801080c71ebc80f88991dfd00462bc8f570e9a004200ec485207d006681e80390076405401e9039204606ac071802b0032018c43b88e7203d006601e9039207a00e480a8499207e0abc01d82a904ca14dc1518303003200740f3826f1af240820f3c25d03ce4edc81041e78072405401e9039093240fc24e84a30076408c0d580e31c36010c1388631090221148218523203d004601c9015007a40e424c903f055e00ec39f82a904ca1bcc3b3849f208a22e481180550032006c70f857903e6103ca6982fd00221accaf6937720420a0c41b830d040a079a141c1ab01c621c416041f3807a40e401c9015093240fc248849f208a15e47ab874d0076408c1ea81f32052038c0d588b9090a40dc1cb835506be4e9444f41f38922126481f87631ead056e01993ca80e3083c526405f82420d32004c8230011005640b880f1192247a009c015204e017c8a484170026452c0ad9059002a409c0f99077024e454424b90a300e23fbc05a8377228907ce00a902700be452485180711fde) (ReplayFast.packedGroup 6 0x4408245478022478229bc0110de114b60088b928a47004449944df8022137a1b7c01106dd146e008901a803f004400f441d80221072289c0112519143e0088e428a17004484f4509802243a2273c0111f8508be008822e89b3004457444c580221962215c011085512fe0089254895b004448444a380223b2222fc0110c9111160088ca088730044afc44378022539a212c0112415068e00881a2881f004427343ef802258b21e6c0112e950e6600885e885c700448f142d3802259f2103c01123b1041e008810683cf004491b418180224b120bdc0112941053e008939a827b00449d8411180224e0203bc01126f90186008926a80b3004494740258022009202ac01100c100f600892388077034c36740398e16199c3c1893b11ca24f448088f30b2e1a242f391371b1e1c9cb6f96f30072079c35680eb078259d44858837040e053c0c040398d12179c284952d0d5900de335865a805b24dcada401b8d164282008c01100360c842ae96ce8023006c0168037007210dc2ae8425026a5b3c076831d0a26006c2ae96cf063a0c0c01b8039026a03b421b8011088200f40168639007625f44e18855136100ee00d855d2d9e0c0c01b8039026a03b402a8011089600f401d802d050a147c285898a80ab006c0088441005a00f43978055007600dc01c898d13ee1a4c22287a3128e4a4c2ae8425026a283c076807680ab325400d403d8036157401e8437138e00ec01681112d9e03b418e8321136609c44c1403b807a00b42a4803b0a96044407680fd2d9e271c18e8321136658bc4c1403b8a9200b401b803900aa10dc09a96cf01da0c7419085128037006c21b89d0803701644db803d13fe00b402a8a090a96006c01d8a1d1956289c183852d128e47ec86c896280b3006c163831d2799015601b803901fe159c09a401b807a27fc02a802d144e077c9098a090a961d14a9a899b00aa289c016801b1ad2288402385bf143100f62b6840f007a00e42b684c5005a00dc21b91c3026a5b3c29b89b701da0c84b17898880ab004402a80590e3e0c04967854708bd044601b80390269015e9c9875880771a7c01e803b286500b6008803d006e00e4088813d00ae15f42c284c5140e0b4c4fe817b084a5b3c09a8a1501da03f41e184630a1e278c46a8903005a0c7442a89c085a7015c220801082f704f4088805713fa05ec50a851f094505ee9168056827b04443da813c82230ffc088414da23a0a048ac411180ae157402b85390222004401b8039256a162c50384ed149e109409a870b142a03b42319261088227f2088d3bf14a9015e1ff8a2c8023015c0088037007a5ff41908988805b0c844c8401180ae04448038037002200ec169802d0252424c0a69072805b0b4c0888037002200f401d80390416004c19d802d218e4334abf90ab073206ac0718018805b044401b8011007a00b4a5280e1027e200c41180012c8605ec14092c122c60e648b542d3822200dc008803d007600b401c906920a6419c8ae80b30732004c19d904d20ba55a40d58fe11005015e169805705c60154088803700760f347df825b00250f361718037007a5ff44c442e3807a00dca6442d382220b4c28d8439097e12b421b8037007a1f6431283cd09b20b8c4f1897b0d26494c6d589c685c700dc01e87d90c4a401c2a483ef05c6293c92993a7140d0fbe18497a712ea4ca407683ee897f10e416984bf007a00dc6b487d913fa18944be8309086e270a25fc2d3022212b62b8885085c700dc01e87d90c4a26441e68a151ad227f4339865f0782401c2a486990ee21a548c484ad097e28e434887111ede281c39993c308c64dbc17688d1119e242c98481d704ba0b8c4f1443985a604448d6803d23520e6401b8011016600e483286a90872148c8d2848523621264072921a887302cc21c88b111664c0c97d94872c4a420408590028a470f841f191b50232400a28dc2d302225f5c01b803d200e1f64312898d0a3611142b88a548a3735a44fb805500ae01648d6914720060f941f191b509124692222c309088912fe2ca85971461111621b89dc8667074c88d42d3807a00dc1698549084d0b4e1698111007a00dc80387d9079a0ccc22283251ad2293c4fe8a15274e15b4503444582220b4c1998037007a1f641e682eb1ad2184c19289fd142a28e47b78711272a281a199d7d7064a2952169c11105a6401cbeb83330aba289a199c3031ad200dc01e87d9079a5f5c34c8f530666519438589470fc2111425f9535286a257a25fc037007a3d4c18194651292239429c8864888b251c3f0894911ca1c2c46393a9141214744324333941a27cc46392d70f3e1c8c51e42d39ad200f434a83030222015401b805700b20bac3ec86130782197c1e68cab1ede0b4c19989470fc210a45139535118e500c50544298a72274a199d2d70f3e1cbc50042d393ee27c44f389ef0e0e1cb434792d70e2219b423189472d4a3f1cba3929305da0974169954128c6270a088d0070ae2401c2b38111088a12fc1998a21086e278c3c087d10ee228547b78a07135e118c389963304c25b2c2564111888a12fc3c083330fa2401c51084290d16152401e803700ae10dc28d97a701da150c7b790872ae64f5c92d8111070630d44a3896513a226dc31589628a37401c22284bf066628843c087d10852150c8038549088a)))) (q (q (ReplayFast.packedGroup 6 0x3d547a885b303ce3c341de80011c6e0a4421c93591e5a003477542918b36165c0648dc905223bac10584a503050a462e7844f1dba1d747b341879d1e225c40780011c6e061c7ac83ab017602f437882911e1a3d547758e6503de0ba479643ab9d1e226441280012d3238da148c0b5037f042c6e441878056225c74781871cca3a3c44c8825000238dc08591cf1b91061e40780011c6e00c42cd85991566033c3fd84990fa63d7c7a8806908423812049c067019e1f4a000c0011e9a024c7ac83a1030e16642cb859501be12440df96091ea106fe0c380df1d1e06fc05d80bd1e1a3d541d68290837f061c06f849100023d340498f5907420fea049c18701be00047a685990b2e165424884b71ea20e5cb04400187623c340008f55017e1b34049811f02423a3c7028f49041a5be471c409387623c340008f55017e1b3473280931ebe04b40978e8f1c0a3d24b7c9230812739940df8f5100023d542428f590a920e941d88f0d017e061c3668743075604ac70280690126037c40384912a9d0eae1ab83ab1e92142cbb8867d12c906fe0008f55090a3d641d286cd0b3259ac24a8476800300040a8c4851eb100061d981bf02a2000203ac5990b2e0e6c03a4151804e37240648054800300047b183a907623c340db8e8f01761c1c7a886cd082e381401792c080033a3c1d88f0d030e367c37b80011dd61bf47a886ff0e0e06d40d78f2d1d860544a6085cd0cc2037a37fc0290dfe26847614707806a02ec0c386cd0b32165c3ef88a306fe124406f46ff8052009c76190491b911bf61ab84150b621bf2000c1a900011bde1d88f0d1d1e02ec0c386cd1b3e01441cd8f5106ae10542d886fd1dd6025437b46fda9f2055c20686228def166c2cb86f6837f0ec47868e8f01761b342cd859700b606940df8f6314363bac0a38823106e1bde0c1820904163d240958e04837f069405d86cd0752000477581bf1e5a1bbe37c86e7914e4c62000c0bb0d9a166c2cb80011c0a04ac7a482090d83060c04ac83d028d0006019859b0b2e082c0c1883710761f7c403800101290ec60c383b101bd16ce20b8e0489bb072410143b187620ecc148c49101961b3416981e700aa2fdc7968f63034a070c7758ec305223d643a783a909ba1be21e9c6f92ce259521d8c3b107a612447478f551eb20e9405e8f5907f73a3c36688c287a7061c06f43b19d1e1bbc7968f55030e0ed41d88f630396474c0c08e05018e372406f8599092212dc7a894c7101a57f21d8c0bd030e06e41e98ec3038601540638dc9004e0ec21e9c1b9030e00a41d8c6f701bd0a4601485970b2a1b9c37b83d31155080e1d980cb1c79061e0c38f4d0b660a541468d9f0c59061e2d982911e92080c77586c11eb209ec2cd85990b2e16541d083fb035a06a47b18f0d06c6227c44b883f1146061c1078e0523a60ec47a8837f092a04b47af45b38d823d64796827b0b36165c1018eeb0356061442088ff0df23d8c41b882307f63d3474786cd0a66052478680ab039606021fdc27b0b36165c1018eeb030a20e444c86c105373d642cc859526e9080e3608f591b3e16642cb859505260a6c1508f2d0c5a3d341d08363113e225c44c88df1146209437c8f630dfa16cc310846b04063d441bf84951ebe04b474783fb1c091bf63608f5905263cb42ca859905360a846cf862d1e9a0e841b1889f11be1be47b18899104a1b3476181b11d1e1bf4055813e8dfb07049248a1b1ea23d5401a8efe8df3165c2ca874f03720ea42ff46f7896e3d4401a86cd0dce0e74b0a46f1817a02ec7aa8f0d037a12b2377c3471ecd1b9e2cc8597092212dc7a8839d06fd1b0636086ef1d1d1b063738f2d1b3e06ac3608eea8ddf09ec3668d9f0b3616642cb8595090a3d343608eeb030a20e441b88991046246c1b146e79b3e145a366cd9f1d1e03a407380e11eb23cb471b85171d1e038471b80e91eb2013c2cc85970b2a037caab8491090a3d44b048f4c8d830a6c15080a68abf39cc48c87b2897f52642af422f858e08bc25f4057861208ec02b46bba58203a407084a68d7302f400241118a7204421e6c40b03c20f32359c5f102ca16b22afc7bd0abe221a356c93b10c6098451146a38aae5f9a34ac23b1f3504060f2810105cd0636389870b031919be5968659960619bc59486950f7a1f3c3e38b39166e48b4595854b0cb11a563378b290d2a48b4595854b07fe2ce234ad3bf0d2a2cda32ccb330cce1964345963105ea296a34ad22d16561a540368b268d2b19bc59493a70cb119be596866f192a2cda337cb2d0cde14a4595466f8cb219bc599849112f201b4593851f0d0b10d427f818a8d0714e494e466f965a155c596865b8f9e4ad232ccb2d0aba2cd43e68539245d192627487428c73118c2a58fc68c631a7ca79462b839a38f2312c0dd063a5db2309c51d040d183e076976c8c030bcc0ea81fa8bd3112c2ae856fafbe15bc93f45d9889201522e2c5570671160e38787250f610ce61c883388b030bbc3b543cda3aa5aec1c683cc8aef15dc2c185810e85170e90e929a8b7b567c8a186b08b5f098c16b42c183ae0d9a008c011058115fe008887a8afb004445640438022010a2b9c0110d99028600880a08adf004435c456b80221bda2b2c0110b5d07be00881ee883f004420f44538022114a2a7c01117dd1536008860e820b) (q (ReplayFast.packedGroup 6 0x48c419a8f6c80b7368c41187f91e6a4cfc7c08ecb27f2029a029c0e10013024c004400d80020e7c029805b1ba23c5405b800d1f023a5c056810d023639ac07281491c7503967c28e6b1b46165c32784871f12577423c84fb0cae59dcaab80df0c42138414385db1a6902b67c68f151d2e3ccc0568e3b01ca05460868e6a81cb039c0db80b7004e166c2cb830f10462094413883725f6531499f8f7b1d96555c9488396815b3c5474b8f3301ce02dc08680ad1cd5003674b8f8d001a3ccc1a18f90801b03a41d484cf1ba202dc01382af089e0fec017800d1ef5016e000839f00a6016c6f18dc101ca05446e28db5017608920a8c3431bcd03961cf8095890a376a02dc001073e014c04a80e500b605442428f3a82a312141a18fb281d74bec47c405b80b60434246847d01d636947928ead1cf2195c074853301be2094413849125f64c1c99f84d51db61d3483540eb88fa12341d480eb1b3a3a1c32b80b5142e037a075c10d01d603a41a18eb081d706dc05b83a908fa123401380eb1b32195c06f84910ba200d40198e9b1d060a1c25d40eb836e02dc1d4802701d61d34a6c8533104e20a4a62815b05623bdc20b8df880b7133c1d98f091e823a2c1d481b708ee016c02a80c51c020ac441481ba80b73a2c05b81b7099e11dc01383b300b606ec41389e9298a05420ddce8b099e11dc299415186c6105c79b40eb8752165c2ca86e70bfd03960758027021a06ec05b80e51c9a388c71083a9036e03a4ab692c103e200cc71392911c55039605b8027006203940a88e5307fa39e20a8c0e5006202dc013859b0b32019c04980cf10461f5479a81511d5906ee7438e5d1c5e02d479a8093104505461d481b70fd903ae2428f1d1c8a3a8405b80e1021a39c4056c093146d0256000839f00a602540758151099e009c74380b71c4600c405640eb800202d40a880eb07a60a4472641518376043424280b51c8a39c40a4c09302a102560a48095037712147504095812a009c1d980eb021a394c7568e870df202dc47c837f25f600bcac38df103e2031473f81bb00a90eae01a839b1ef9052604a810d090a0eac07380b50292209441392fb114e125437c8e79267e4a4476d44959ce24cfc9488ed487570abc78e8f250e9e06e42e64095812a3b8c78180b71d060894122c4851df9089607386ee812b0abc88680270066043424280951d0e02dc05640958066009c2cd8597016a039c122837f044a04ac7b9827d01290916073859b0b2e3c940a48823106e06140c1827d04163dd40958e16844b039c01982af004e12941bf80671e3a38441058a4c815b3ab475080eb06fd01d62cd85971e3a3b5470881f10489014e03a8053090a3e32029c07500a60eac0568075095a070c0d283b901962fdc1a08597016a12147998f7b1d963bcc24a8e3b044a20dc41191ce892b039c2cd85972aae09ec04ac0950309014e0568075095a0d0402984851e65014e02983ab890a3a5a029c39d006a009c0d280b501ce014c47f83ab0b0a12147c840ad80ea12146e84075868201d4056849502360d142d945cd8752165c2ca85ff114e209c1e985cc8bfb4d4cae245cd9d1602d479a45b38b9a162a24ac495068a16ca2e6c4131f4116ce3b68f450e9e077a2b8c4171bd512967308e7106ff0ea422740ad80ea0d046f18f8d1e823e741bf80ac852305044118093021a39e2049c031004e166c2cc8092815b3ebc756829101d60ecc065859b0b2e2fdc02a8f030386043473c81412dee208c1ea880f106e0c4c17481850306393413d820501be104c390962929a20d1495a40758682032c0568de31f1a3ebc7a08027076603ac148807506ff02d47564291836206ac76d92911e0501d61cd80350b36165c3f78075076220fc2488e4d01be2fdc13d81851e0502b61a080cb0b3616642cb839d07f60ecc05684a51b8a376c0dc86f911ee228c41b837f052212446d680df17ee09ec0c28dbc894b11dc1ce80350196009c05a8495089e12940d681b31dce4a4475f44a5806a0e74227859b00ea0ec42488e3301be2fdc13d95ab1dcd12561a28fb288ef039c0748f3a815b02b46da802708ee3a840758e8a88ef3a841ce80351d16113e0dc95510df102b66da80ad1d420e742cc85971d1637c437c88f711460dfc14884951c4604b475443fb873a00d46e88f331f02009c0dc80eb0df223fc02980b51d2d0ec6018849900e90eb610581828757165c2ca85fd0bfe03dc3a68f56873f045c0004397a97e3bca1b1c033005e380491f8df8853706bc0b4400d882e3822000c00d1e9a1214000415190465a62000c0011eb1030606582d280030544060800d1e9a000471b86cd1b3e165c1b18dc91d1e02d414d969b215205047a883a904f6208c41380d706ae3d8c37e8837260e0f54a878eeb09aa3b0c112874d2e4a3cb21b1c151000238dc0858e651d1e57ec02581da85370e6c23b829082a303040008e37092e12647af84131ea103060068f4d02a2030474741bf8b36166463140c19eaa133c0608743017a0e940008e372d3612647a884211c0a06fc98188231e6906fea4395f1037e3992148c5990b2e12641bf40c1817a0e9406084cf001a3d34244969b0922061e2b8801e818302f41d280011c6e03047af400d830e0a6c0c385990b2a00347b183a306c500360c385990b2a0d8c028839f072e) (ReplayFast.packedGroup 6 0x41f41028797024204143204005a17203048cd80e900ba02b424883790736135c45f88c111464bec87c837b230a003c0629195019e001477281de819f42e41ea83f92b2a4002002c0c5232a1244060919b073642e407484d7117e228c1bd835321f246141c088c5019e001405a80af2002525481940cf834a17bc10191a30026543c0d79100818b1244060919b073642e4074805d09ae22fc45183810b8243e48c288c5116e0de49288f6b017a1ae421d81a50bd61aa48d1870123e1030625b918b092242e4242918521f2228cbdb40b7890a4612056c05d2569024e05a80af200240cc220949480f7195c14c834a80eb02f41d2969a80e3105c8194069882e462a02ec05d024641f47b5812d2066193c85c890522b1017602e90b9009a466c074812f01be048c096918104f641f40a090331046209c51f930310ea08341079693226644748ca829303ce4564b3491a280bb42e40268491096a466c25e83772315016e81990b922b20194040801301ce02ec09f8a4d104a082c97d911d01064a4447540538226467a026c0bd015e465420c9032801b0e6c1d0918b06ae4612004c6810e420dd4aa2932f078a150c20492c701920eec02a4003873e000400683bb00a6000c02d81e7001201ec0348f091b3a043421c81cd2cde397406283350c5a019c2428dfd1e220a1c78e8ee301d201c2004c05b009a3714745805d1c0203140c081c71d7e0024056405d80ba02dc2cd859700ca020c3fe88311076024c75f876f00ea3b9a049c59b0b2a0a6a02ec1f102ee3afa026c3bb021a10e405580c5090a017419a804d1cd236c46f78e7100ca03a4466404d890a11f4246811b012601340d781a9018204fc4119303246237d43b78df881830cd40608eee81270734242847d091a59bc086811b01260a1ca6c93cf0ebe369a049c177019e024c6de80091d6d033e6d480091be903060e6966f021a0a1c9e783351b41024e2cd85970416060c405959a80bb11f42468d990cae5c943af8eb080b70eec2cd85990b2a016c018805d00d23a2c08684391ca603146da80670126033c6f880270fae20b4403964d1d061dbc73f81af237d01a60f38e8680bb016c1dd805d00d201ee6e080c11b8901a605a810d03ce052472e405d8b36165405d805d005206bc03481f1001205a441887fd00f602b60868e6080f70eec0868439018a02b2034c0310776166c2cc8dc5021a10e46d880c5019e36a403487d5100a48c419a8dcc80bb0eec03d8d971b8a36e421c85b52b860554011862d2a121d5c02e407b817604340a481771cad01d60d483ac80b736b40868e2103ce388c717800902ee389a004c59b0b2a06bc0f894bb267d000e02980030012079c743859b0b2a06d46da81b702ee39fc0f881690ffe28d2004c0e7001236b40f38dc100ea016c6de846f018a36a408693351b6101d641b88230a65016e0da859b0b2e06140c1827d041637340958da88013039c2cd85970b2a02d4004805b00ea079c03d8ee30356043472e81412dee208c412882707aa20dc41793070d56061475d827b02d6037c159849109a901ee07385331046209441b92fb105e01ec0868e5b267e3a7475b80d987aa1aaa03dc1b50b36165c2ca8185030609f410580d9289205a41ea86ab00f503660f8817700f73b1c0958df480eb00240738e2b035601d471781ab004e039c2cd85970a660eac4118e3f106e060c105857080eb02d42cd85972c9e0814360405b80121dbc02d807500f6079c717407b8ede389c02d859b0b2a07c40b488310ffa56240868e2080eb02d42cd859503ce11bc0628075021a01ec0f8816910621ff4ac480ad92d237ba03dc99d1bf901d623780c503ce1dbc75d8df500ca366c05a802701ce0c3c46688271d8e3a6414e86fd1d9d016e0f380e4801300240d281b1035603643b780e5095a3b52004c009048a1dbc24280b50b36165476a81e708de3c7406281f11c2205a403294b88013121472281e7021a39c403381771e3a01d476a812b03e2086c7b9400380a6016c001807b015a002206cc1b102ee3ada004c0e30012043472d40ad80a6000c03d80ad01c61dbc19b80e5001202d40a08825105e04342cd859503763972056c76f000601ec05a81e708de039406280ad01b23b1c6fa90890491036605a859b0b2a07c40b4882f104a0362056cf1104fe02b2072c1b1036a3aea06cc0e3028d01ee02d80031d061dbc73f81b100f6025674383451d6101ee3b78e7f0b3616540f88169105a024c0db40039b6a025402d8dbd0ede36e40d8802901c601ec6e086c5066e373413f8003015e08846d4407b9b2e038c05d83b10006375413d86fc8007133c2cc859700f637541cd83b10932000c06c407b9b2e034c1ab85cf082a1bf42d89233081a104c9a995a50c46131c6d8807b02ae053a02dc0e300b620dc41180e502a214cc6da415180b620fc0a8815b036d06ee8df8e56836f0434729415b804e00c42cd859900ce033c3ed415180b620dc41180e30a6503960f382811b823a1c056c0b52b4a043472e40539ba2014c78a83451f21016e0d5805a80a7014c74b405b8b36165c5f3405382a2014c799830f1046209441b92fb00a63ccc0da83bb0b36165c99f8ecb038e4a4402a8ef3018a060c1058e0880a70eec0868439039a39ac0f380ab018a3a5c78a8e0900a638ecb37805b2606))) (q (ReplayFast.packedGroup 6 0x134037927500be09641298257170612b40308395076a0ef4bcf8141068a0d1c19f87cf0d6a1eec35e812d009a01bc00c807b084e048c08e95af0fb100669a7827b077a0ed41ca84ad02764c84099854900fa03b408580ff0f1a430c53287d91dae0f04391814711265bd48798018828f052484a90f3028d006682f918f205e42cc0708018828f4c8c0a390b282934c8c000921915461a4c3cd89472332344433b8c7c80df037c7fe813301fe03b42a480df258e1f642a7806f0782551c9a78149212a05340a7805b243248920a7c271244905369928893018a45e46814149a1e605240a6889322fe455c8fa8c6a829b3f5c0a6830b060e19ba0a6d17f0a1a215a0a4c05b22ae463c82f902f2166039c00c4147a01639ea0a0c257095a01841de825917060baa096c4e300c1049e1ee8afc8227017c3e5834e807b1f2401e933a82230444276851d0f92164401ec45d08b600f2088c7c92766187c17187c9085104163e8800481e719d41b340e58bc24342071c6712601036e0ea836681af0e4419c966081ab1f2c02f9348819f12741e7405f8ef6017a064c6f30d7d031680e92e88183156432440bb8e421ea2026c721009902de3878272815b008c31840998c7a1b5a04bc3392a4d024e450826c81131974262407b88a64cb203ac0591cc501c6190852280d322e4814405f84b2095c02f84ef00a9017e3e5825900be10dc3b6405f84ae09643e5807102221f2c12c803d0c3a01c42f2833b068201a402f82530e3613bc9b092df009a007c37d923d269e057406f8489021e04cc20f813680e30964224803c80d31f2c12c8069007a18744ea40698f964e1202fc2c70f961cfc2bf405b80b6014e3c0805305ea0bc4543405d951e0bd45ca405b9532306c1778b9e80a70aa45c74051aa8e0c9c0ce404d86e6137c2db402ba222447a007d15b23621d3c8db400d8dd60a92005c73d27050016002856d00150016007919b0902467c24291852172002c026800d000a4184070814102162094414907d113222dc01581a500a2014c8c58ef9232a03241dc805480a701440d2800520c203841d78b832956031c06490330026465451f83e1047a10f2015d0b9000a4184070800b009a0504411880f001a042c83e81c5001e466c2429185005600c406d92c100ba462a007c00b001e133c02991850912061a029d0b900160134006800520c203841d0805f2266031c034807122b2016c9fe84452316465424c835503b62274029907c80b7468c0d981ad00b501c60d881ab00b5017e85c80bb00be01a6002906121720384018959d2671017e0d781a900b74404948911c801b016c087805b09124614800805f07c64654240919b0742002c002906120fa00340ed405f80b6400400290612172038408796f720f9016e85c9001016a002c08e812700bd003e005800520c242e4070800f0a72467c02d900100d212142bc91852bd24652034d0b9001e164420c805f800a418485c80e1189a40ca02dd0b9000a4184070919f00b646542c884851056461202dd0b9001e0014830805b2bf601c202dc00b0af2466c0029061001b1264209918a801700342429185090256f423c800b234242e4002906100b6124424f84a10936462c03480bd015e017a034d19f000a418407081411046209440792fb00d2042c80095d92ba2017411a4069904a235c4118819233e4684000907d0a2a13eca578bd51a7603cc1f3884480b742e4002906100d257ec02d8071821641f2034c0bd016a02bc8ca9001206652541ea84172b72462a02fc0712329016e8cf800520c242e40709001239e0fa406b400ba172003c006800520c203840a08823104a203c97d805b2b4a002c06a405b801a016c24891a1000a418424f918b00be42e4070800f02822094018805d258206945c18485090246148cf858d2bb20324800405f805602da02ec27b000a418424291850746468c925956f0299016e0029061217203840078141104a4bec411880f001a57ecab0800ba0fa002c087810b233e4004ae880b6801b221c0028d8b233642e4002906101c201d400a91951c8e2acc005907d021e042c8cf9001239e02d441280d72d364bec1ea83e90752003404191852346543c17e88ea800b3dac02e800500b60cc406f805f003e122c23d807a80bf016c02e888680b7001406f80052172017413d805f00b613cc0078089053e0a8414a9181223a45640d580e70286208c9818837013212142409033230a163406d806881134b6c7b5808880b742e47b58395076a0ebc1dc83bd230a462c8ca91a3005600d405e805b2582039c28b915880bf13bc39f8f6b00be022614680a680bf1cfc3a6827b21724564073817522661c6c85c845f04d6143c8ca9033200201944df405b837206b48ac82932239003e05e8093232900160079185000a465485c80c1233602f424883a12d350016060919b217203a4248800f230a0e8426b9307104e00148c5841729c240ca007c0052316130485c80c1233602b4248800f07aa02248ca83f907ea400408e805b09ba017a02dccbb03be5d240f3841700b5022607480bd0111003e85c80c1233603a4248800f232a0e9426b9307104e42e40748740801f00148c5835706261c8485c80c1233603a420b903302e6017405691a12172037481980af000a462c26084912606236ca4380970aa2) (q (ReplayFast.packedGroup 6 0xc5605f8d4c861f02fc6c24301817e2e7a17ec0bf18110be605f8bd085d702fc5ee42dd817e2a0a15fc0bf17f50ac605f8cfa855302fc5a242a5817e3362150c0bf18590a7e05f8bc4853b02fc63e429b817e33d214cc0bf13e90a5605f8ab8852702fc5354291817e2b52146c0bf158d0a1e05f8ae0850702fc556427f817e2bc213ec0bf15ed09c605f8d40835b02fc68d416f817e32c2060cfe5035a3fb2029c0bf198e2abc29e8bb4808f1fc40b74039817e2a6454780530f9e2a5433387bd153609f43e68a970d1658c41768047049e00e428e805b040e2a3428f827115120c54aa385be80a72a3c06080bf00a62a5401c8a8f1532147c2038a8880a702fc01c8a8f1532014c13f8283151a147c2c38a88850702fc1398a8b15362a6413e8c77128e1f843338283150e53b453742838c2600e2029c053153609fe2ad8a8e80a702fc1398a8b152e1ca454c870b0cce00e428e8a8f0d1609f463b9539008e093c0298207151a259c28f85df265e2a22023c0bf15322a5c13e804714dd09f61398a8b151e152c0604273817e2a6401c8a8f0a522a3428f8a8909c214748ed4039807209cc1ff8a9b04fa2a545478a8b2f1603069168a8c807302fc547803908822a24218827d152a2a642ab816b152e12c454984a30b8a09c44434039817e2a6413e8a95050e0ffc54d80c115161cbc13e8a9500722964547978b2e6e2a3465e852481830304139c9470fc209ca060c3ff153600e4547827d152a055c549872d04e22964b9b8525018202c201cc0bf153209f454a8a8f0ee225644ad828315161a9c13f8557152600e43248a9684e702fc54c827d04e62a52141c0bf153209f454a8283050f251c3f0827285070ffc54d827d152a5e2cb778a8c84ff4a841c88557057d09f69098a8d017e2a3c22587cf07fe2a6c54c85390b1a155c545874508522a5a139ce1914dd09c605f8a99151e1f3454b870b0aee09cc4a387e110ba09c402d427387fe2a6c54787cd152e2964bbe8a87151e15dc138c3170aba03f417d92650272047406f85f3292909b606f8132848b177c30282450d5d099e33b8332806b00d401884aa849315b42b542458d12359a120c52f0c8e099c28940e58e5a039211fc1d3108e0f640ff423d81fe57da0a7c7770b2e1cb48048fc72612053a11ac0dd157d08ae0b2933d108e515c73985df055619ba112c1650e2a0bbc130956484370c1cb4791fd0fc9083ebef9696841b177c2f184f084171dcc8ef941b0fed02fe64a80be840745d483c84fb22e506160c28aa083e33fc47fa915e80f701ec85241958bbe179c0f140a3afb654440ca838e80c703ec051806283c713c432c41db83aa0984a8282dd06065bfa0e6d6db00d907264728863301e5b5405b403d89da00f49398436810f021c2ea41c785ea07ca0ddc85523e65502058c31705f603f46e7834b039202c20dbd82d1b2506d6130870f261106be346823e81e70754079402d8cce00b203bc07712a102fe9cf80bf035e56ec65141af817e06d438f81af038e1c94180868723ee604c3c792cf0cc635645f28add04c20bbca538b69242234dc1e181b70d1e08dc6b040bf8a8a0c040da91dd0c9a192c32285412ee61c74345871f038e09ec0d787250ee6073405f8cdd0f3a2f840ea82ef0e1e098400092111a660f0c3ba89072aee252c281978c817f5dcc392870d0be206ec4cc8a791776265c0ea81db03c6228499e8913125e377417c95230ea602fc12084332509078e2f8868b0e4a1dccc0394b1125e240418f83d705f1076e236846b17aa4cdc5e441bbaee61c943b9822703b6228447281bb0125076e2f889131292377417c87592f1a5df411c843106061524bb88a62839b5dcc3458ba9193e2a8c3878e4b0be2059447088a10b5a477c476891308621d646ee87b3085e0c0c11c866f0816062a0e3c1b50f2e32ac0d7939f060246bc38f818330264b3c95e928b044e53dc60841bb88c2601a0dbc1d504c2165438787250ee646f4483890b0a0614ea0dac1b511d24e7c0d783010cfe56fc1b48ca8836b56ec38f88e9122e35b20d7ccab05064efa0d4c2ef0002602a0cec18315c5061e0528546830b0764546418383be2a3c0ec8aa2830343dc883874f221505de32897c282eb0b9c32a81e5095e037a0b9c6a709ce08cc25b84c103c205ea0b4c66f1efe2dba0aec15d1866056c62a8c470ab2196a0aecc470aba311c0ae922d187d0576623815b18aa1f3c443815d09da315a0aecc4702b631547ca8c5b0a961f3c0ae8c59274e5f34612415d82b61f0c62a415b82b60ffc62d415b82b605746098b97049e0bbc18080050f8e311a0adc15d18262e5c62c9633126a477c623815b187e5e2c619855902d2315c0b5c4e9028105a662c815d18263c646238b972c6624d48ef815b187e5e2c619855907be2c6c190893d11e6128c7ea8c5282bb311c5cb939f18b203f412782f5240224f442382fb2572001458d85772e3a07fa0add22d188d055e2ab85c50e85055632f81e503c614220a8c56d1dc9053e440850505b900f63e4803d0ed901e60f08079045608ca0a6c2672eb50526b968739249d051e07e811c82831f34443407d97be31141598d5280f75c8c858406fa31a1d3c8c94019890201841de83b5072a095c25682591706094c02f979f02820d141a3833f0f9e1ad43dd86bd025a) (ReplayFast.packedGroup 6 0x35e9168c7280ef31cc1ff8c7f053a035c345841318ea19b438885950e6209ec3b880770316178408884910a5231c40ab888b038216ac47091df0fee13dc95841c1853a0ffc63f8731082631d406b868b00ee062c2f0942b0cde044424881570a3a1384336835d2b724fc4a3e871b0a2e31ea0abd403121a24f4adc953280ef035c35484130222155ca2d92a102ae0eec0e093f30a72113403b41118c12149c1ff8c7f053a035c2098c750e621dc4231978b129237dc5d140d781ae484c63840d781ae18241ff8c7f053a31e42098c750e2218cc639851d2fd1035e63c8c7308961f3c21285df022231ec63c841318ea0ffc63f829d01ae516c0c582550a3a600c63940d787fe31fc14e8c79082631d4336871101ae1b142078c7281af15b4398827b10b612fc3378693061650acb52818b05da183406b862b06a112fe19080a90946255a088cc7904f60ffc63f811124c619bc02f87cb064202a4525860b28d104462098c75053a251c3f09403022231ca209c4bf18f6104c63c86990a57017c4a94413897e31ec639829d0c36104c30484630a4f48b463845178d4e0ffc63f829d0e621dc4181855d06c113361908526897f2a746398ba3053a4804262893b126a218c47291df016e603c0af85df097e594463c44bf8bbe0ffc63f829d0e161cc4b4692b1099a1b2c2a484fd0c122a9cbc58c70886b1564bdf4413882612fc63f441389da1c6c35487cd0826182423593850e7a186c7ef982088271cbc9168c712f16252490e8c0b09da1f343b885391746164444387131bee51ac2098c750b86062a1b9c37300a90fb63e787bd19820c9c0c4922d192d06262bb87cd0f9e19cc28f83c303121c2438587450f22322449e84e109fe155c425818b125a162460b843104aa0fb4656835d0e424fc20c4c3c30a3e15dc3e686730d160a146438549031214ac392870b0f2224f449d89351096240447291df07e21d6421a830303165c4c2ef84052e2e065c1c6851701f6073a0c4c2850a920f0c28f8c870d1615dc3e686730f7a0624392870b0f2224f449d890111ca5c4c365853a83130a142a483c30a3e321c6458c1909c216242238541060631ac0b9c0a911e2136409e818902e5150628f818d2809145e5d685170a5724b46454517850a15243458791127a212c1f8893523be24ec472890124ba147c5d686730e4a10d43ac971303160c0c2ef81952dce101411d81d302f204e40488214878f078c3e687cf0f7a33141bd8cc100a6143c63f922d0a2e327449e89350a3e0f0c479890111960f1c9d38e030a921674076818b063a04e42aa80a5155e19bc842878c878f1ef41bd922d193a147c4ef8685191d078e3e687cf0f7a078c6628aaf06f633045da840324ee32ca0f1c5770f9a1f3c1e38aa90e120c9c5d7920105ea24f449d8935267a218c8ef922d192e49dc9e992e3195a32242ef82111cde4d9460b869303c50f1e3e6852b0a820f1c64c45418f9a14ac0f9840d0aee2aac900893523be5e2c9e98c8a8a5715dc295922d07ce15042a593d307f9150614183fb2f1a252c99e8e4b24ee05ba295c5410aee14ac1e385148a571c2c33387250d161e14b18893d1276152448088e50a565c4c93b902c8a8315042bb927727a62e9454f840319091506333868b0aee5e2c231854b1296252448091910d16199cb1887250ee6150404987648a831a2c33396311756475c538453b8a76147c60686092db62e9432c8ff31f0e177c818453b8e161d14606855d280a0c0c185836b0cdd028ebe480a280a733140298c1c8a670bec18b92b72c9e0d32132c26505c914960aa82e680f31a6c33c80788a471f3c99d405380a62ed228bc51706f5014e159825f00a5145e3c88ca9245a3272156c02f0f2508b61de805482ef4b6409e8177045a556c15641b78ee250b205fc0bf036d041605f810480b702fc02d430d817e0c321bec0bf06f9145605f88568a2702fcc164201817e0802287c0bf20fd143605f859e8a1302fc9234505817e44ea278c0bf164513be05f907a89cf02fc7e040c5817e031226fc0bf20a90e0e05f838289bb02fc99144d5817e4892263c0bf17d9131605f94cc898302fcb7a44bb817e35da16ac0bf05a912d605f9108896302fc9ae44af817e224a255c0bf2cbd129605f981c894302fcae3449d817e4e2224dc0bf2721126605f938c892b02fc987448d817e2692245c0bf134d121e05f87d088fb02fc6ae447b817e294a23cc0bf1b0511de05f8a5088df02fc4dd446d817e26e222fc0bf1835117605f8c4288b702fc61c4453817e2d82227c0bf16fd111605f8b0e887b02fc5a94437817e2812219c0bf140510be05f8d7e883f02fc57d4419817e33fa20ac0bf1a59103605f8cc2881702fc6b54409817e34ea203c0bf14490ff605f8c8c87f702fc5d943f9817e276a1fac0bf13b10fa605f8d5087cf02fc64d43e3817e341a1ebc0bf1a8d0f4e05f8c00878b02fc62743b9817e2fa21d9c0bf1ac90ec605f8d72875b02fc63643ab817e329a1d2c0bf1a250e8e05f8c68874302fc5c4439f817e36521cbc0bf19c90e4605f8b6c871f02fc5c64381817e348a1bfc0bf1a610dee05f8cc686ef02fc6c64369817e34a21b1c0bf18c90d5605f8d7a868702fc5c24339817e340a19ac0bf1b250cce05f8afe866302fc4b54327817e32fa18fc0bf1aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x4b1c0eb8d6f01220b2418482170fd2253c7d642c9959234ac5e982271a390ae625781d900b5058e2ae959080f7095c1d0842500f5045e38782b902c64da203dc06f06820ffc02f825700f6177c129843f2426126c1a2833705da0e8411c82d30172045c16442d383be09ec159896522b50b2602f81df04a619bc5518c9119520eac33a86932c6215242e980dd025a51ec0f4411783be1c3c1ff8261022e298c5ab839116de22948b7920116ca03b449a94710c4a477c5b392891691045e13081df0e1e0ffcbbc83b115c64804452916f1276357c07694710c4a359c68a8691092502e60ef816909be0674608894d18a101ee1ff825300be077c164825904ae01bc21f834506820bb41d086990d521b249598679269e02e40a18829116e045c08d8055072a0b4c09684850da61524802807a85a73c7c01380b508760b4c96080e701d24592169c2b921e206cc8b440b980de045c12b8253074201bc1a292b30d321b2433c8341219a0b4c9a7908b07fe0b24354831301720dcc99942c9880e28ac4b08987139e0b24376437380523f42189c06f068a094c1ff805f03be10fc1a082bb21550b4e20d831321810b2651589870612273a03dcb3f0c12339c5dd8d6300ed01be12b83a104b2017c35483c9085e0b4c1a582c903be1b0c90984dd06e64d3c02a806f211a01ec85b83b5090251bc85790b30b4e1282037c14310520ebc05e80b51e9645547fd806f023252541da92c6875f22dc1ca843b2326455487d80e700de39641d79186887f0ee45858ba917d6253453c437386e63d82217c25707420f24169834707810b4e12c86990aba1f3c3a1865305a60d2a1e4c3a1079210962be852287930cfc1e0c4dd00090e8612c85d8801f25940074359887e19ea0fdc635128e0bc4a4592e723fd071e37186df252d023e1ff8afc811b0f040fd823b074202340e38004811b0ffc0fd823b17161a2c1d0808d164250e4337823907821aa42438187062e023c1a441fb878202341ff86a906b20f240fd8425090e061c047c5650042551c07e96c9028e0b9c37997d9011e0a3c1b74425811a0f041ac86a90f5a004a1e4c33d0676004a0fdc1f307fe023463583c106b21aa40fd97d9000a221489543c1811a0ffc17682fb18d6105434581f3078201fc075866e87830e8cbd0840c86b31aa41ff83c1030e0f241ac831706920e6618b85650042551c07e96c9028e0b9c37996e3260a12141b74359811a0ffc63584150d160d641d1807f18310d6620a868b07fe02346358399074210340e983592a390e6640f89470fc20e6220ac3ff011a31ac335839f17163314b5181f287930ffc35483c1090e061c22083c9062e15941a480212dc6051a1e4c431011a0ffc63581f303f60f2490083a307420e7c206868d2f410f26335893d126a240491386b12a0a1a2c66243c18696001418b8242842342ac8148ff72ad2412a0c3c577090d023604683c103a608ec95d81f303f60f249c78e7302be08442068caf030e1c4c90180e300ee36bc0ef922d193108463b9868d047619ac1ee8309085e5414a549203110608fc20c418784761a3495d840d240224f449a91df24ba07ec1e481ff0ee60c740e9821101ba1d2c0c5859725ae08fc2a494ad238608540c381792dd50f260fd8843108e109449e9201081907ee17a82ef081902360ef83c107fe0e7c95d8cc505e607cc809893d12021ecc11d868d0cd61ac421885df09de18040af96a91b0214e4046967281d71dcc0e9868d047619ac90087132d5224f4b5281fb108e497448086dd0e5a058c0ff82170f661ac411f80ea87830f0495d866e87830ffc5c583a10d1601fc18181d5078224d48ef866b03e60d9c07681df241a038cbc5922d16bd0f061cc83a081d758940758910873348040f9424384860d6617781f28487071c2064211926a477c480856d08ae516c04b83ff0946177c23987b316422e2c40f830318d60bec2b240e3882a112c64583ff1a5e2b144a68b5104861c243459439186e084449e823701c5084612187090792113420a40e3958a112c64583ff1a5e090c384868b1a42165cc0583c111e6038c68c841500fe0c0ca1c8c37129a2d440549025042215740ef42119a9649fc88c932b06b255c432692330c5253ec2dd40e387fe34bc396844b19162b1420a82430e121a2c4a68b510cea0f249b697f90422038c49e83c10a9224046f0927e8487090c20a8ac507fe34bc2258c8b129a2d440ea8675079212fc33c8253255e4d0cbb381f321fe0eec30b8d210b1e0d9c347872d186e03b4a9c8549073112fe20a8ac507fe34bc2258c8b129a2d4412983c9082a34649b6893b10c62b141ff8d2f0896322c25f807f06060d3c0f982af04c2212225fc3c9082a34642258c8b07fe34bc38897f5186e2b144a68b510d1e08dc69043c98896322c1e48414889b063442e444b88960ffc697444b85f649d461b8ac5082a43fc0f9867505ea1c5c95c8b50884b075c184869325d9104e3908602881f04f41a7429d992e09845ec425588c621120abc25f0a79035e1e1851f0eb6380a03bc0d718e20ffc63f829d02ae31ec392870b04aa103c03b95390cea2a7203bc07718160ffc63f86930d1e418c337440f80ee302c1ff8c7f0a9618244968c7284ab52cc14e4235822218220e0c0ff0481055e03b8c0b243a31ca088c56d0469) (q (ReplayFast.packedGroup 6 0x1bec13482fb0a160b9c0f280df02f611fc34e40f79d7a1e0a079c699014a0922064c4790666059417e40b987fe0dfa006d7f728ca1c22005c2fb00f60ffc05c83b101720ffc571800b03be02e41ff800d05f632a2006c2ed07fe02e4064870b10ba00342b3856d0a9208e4300815f1a2a34f45f58867274e357c9018ce681930ffc6b640b9801a002c05c856d0e12003411c80c90e16159c17d8ca315ba343c69b8601175a519c0048ce0819300342a4813b06d209f417d832707a60984920870f098e159c11b83150c720c3a05cc00d00160ffc17682fb017215b434585490192199cb1881de81931a2c2a482270f36252c48082390192077c14383b90756137c2f3858107660aac1c840c99bba19ac14340b98a9208e417685df0172077c14382c92f1902e634587c103bd002e0068549068a0d0419b823901e603dc34582fb030202e4272800b0eda10b438c85df03d2426c6ee890f23be1e6c398815b04e6117c806830081730d041a2800d01e603dc0c08549047202e42ef81f92136002416a40b9801a0bb419b8341068a0ffc07980f705f606042b3868b0a921db40648227099e1e6c4a489470f3247ec0d68245094e034c14383b9075654ec05c9504835b0be41fe828d04362b7c22d9681035909161a2834105da0f9c148821b08ba1cfc9d042278dc21cc4397849d07fa0ca425241f98d163774489890f1142477c3cd872f093a0be4146930b28ae06b20c0c2ed0302404c62e885d0ace56a400488088303199c2a48239127a24d448091df1bba4ac42ef8723274103de079800d0a9206040fc834528a60c9c176827d07a60984194834304a203dc18792d715be0d5438c853710a507e61a280f3030200342a4834105da4b245f2945304f61d3411c82271552480449e8935267a211c8ef92d71ac24c2c656816521ee42440fc8811016a1eda113c713044e094407b8d610e5a1a3ca9c8ebd24062ad2113c1fb06122da20c0c2fb001a152409d8345068208e41768c4b0e6206045548baf0cea4804389893d2a72211c31d868f271e35849858cac8303086c2c78a7e82770d8c17682fb04fa086c19340f78a9a0aaa079c3ff068a0d041768d6d05f62b8c5f58ca90762199c11c80f32026357c49e89350e32240491382452a0a1db49a0853712c903ce38881650c0100ae55183ab17520f6c64f400d868a0cdca1f800c801f42ac867948121ad003600682fb00f50036007834506820cdc17d802b075e037c9e0800d01522b32006c221001a03cc0ef840f25f2474c279843f038625dc0c08aed02ca02943c68ced001216e4b3986450c961002079d34b0e7e089c135402b85f60d141a08337027604dc11080ed054600ac60883c5172a03cc54740b987560ec418383c4801f0bec07b833706821844086813901860d1411c82ed270a11ac0ef84df001e5f548d793ad009a4a2c3ca83bc809b46bc0ce81df04a601344b280b9269e4af415990ee801f103c8e9800e877b137c385818b0516359c53d968281ef0cdc086813901860d141a082ed09ca03dc0ef812d09c6102c6b6840f17ee1c2c3928b6915ba1a4c33a8df30dea5a921d7c337021a04e21d0c3b915ce2f945f58bd5050a2eea177c28d153e0bc453a427f87fa0a3417782f883e3062c15f82ef04fd017602e83c4835306a414340b183be07c40584373873e07cc17882610a1e0c8457e97cb22dd07c63e7870906e607c457e8373198a0e7c3e7870903e658cc49a922705e209840c6950522de0c0cbe543738f9e1c2407e82fb253e023457e436f85c61642189c2f322dd0b2633590bc852f118c1e186d084ab156409b4227885a0ef406441e38d3e0afa0d4cab10a3e2b2a0c4c4492fc5049ebe3836e8123058c1a2833f0aee01ec2ae8743159a0ffc11c856309c20b24093927700da078cb3c8091095e00040c4818d1d7a1e1449d88e503521ca438481f1882a2bf20d4c1891d7a133c0d4884508c60a5c6a78d53044e350a0d4c1f317ea548c601418986660bf419a839f044e11e2048c1d70aba1cbc18486932e6e252c92e8217042602440bc8d6f2ffa3ff42fe94fc824f0d1c1a28239031207cc38482d5011a12d45348aab024e107a0c4c74309c2121424d85770e5206240d484af000207c4352825506660bf418f8335071e074c38782610786118c346890684ab000439484cf031a479c49e893b10961e644728feb0eaa06e412a83f10a3e118c859918f09520b4e79e914284ab0a5c5b18d4f047f1a3411f41f199fa2f1c19c8cdb05aa09520d4c729035207c414f82950552131432141f1956a524c00083dd167a095458241a9893607c40d4818d111a36bc00091e716ba298449e868b03aa211c1ec96c48353114c149844506860f0cbc5868b0352252a0c4c66f078e01dc1f682d503120a0c1f381d30786152c4a18c8700360f847c4418987da1a4c24d8189154214545d39201000208fc49e42c982c615dc1a3834500f615743a184e107fe158c11c80e3090a0b2430482d319020f1c0c483fc85a7182424d82d3160e2d5452f8b4f168e10f433a820103aa58cc34583c30002234a169c60903ae07c4564837f1a562f4c25786071a12480434680010da907c60eb83090e4a076434997371296251c92e91fb042e49ec04883eb01da042c9d58fbd1e9e07c40d59824859315dc93b806d03c6) (ReplayFast.packedGroup 6 0xefa013c05f000a0d2c927801f021e443c037401f84ae00140308027003e1f3c1b740278f761a5c0a4834a802b017c12b8259068e0b3411681ef0bca132a007c24302cd001618e800501be001400781c3002a12b409584b724a50056002812f067e221c18b83370781001600a833f000a00c482981ab006641340258fc9004e49e400781c305b20e5497c904b202900c6948800e800b003c9488015000a06ac0dc8049008a0c84025800f067e44947f3964f224600c4811969900ca209497d9603010a036489040318642003c0e180c3008e096a002c0450642012c19f8015001e070c19b800500622b3497c804f24f209ec14094ff1fce412c8114031808a00c4190804b067e005493c800f0386096402d827b050253fc7f3802705b20e5402a405b866e0cfc0278004808b0cfc0078337000a0cec022804f862e0c7402d404b8642003c0d68047862e01ea022c27b08e255fa007c31d00d20cfc19d8337064a0054023804b009e020c7ee80c7072a003c053833f066e001418b805a801f01a419f833b066e0c9400a80470096013c0418fdd018e01141ca8005212209bc01480df00aa072c86b800f073a12dc8634083a12206c4002826f03ea020c43982bd058609ec09880af859e0ae2023c31d002a0cdc19f800500d24244137832506760c0c11c804705ba2a1453781310e620b3c15c816700be29fc34586670db243444a585df24ba0c8452b927b02f205fc7988a7c808f011c00a8337067e0014034909104de0c9417e83010e6207d47ee80c706060c5c19083fb088a5d54273894b00be49741be8acd24b65bf45fb81cb03e2078cb1b404780d20cfc8488337000a07d47ee81ed03ee00541378eb5064a0c0c11c82f3008e0c5c19084af00b619bc349926312964974480821701664334358964f175e4acc1534047866e0cfc00282f300d242440fa8fdd002a09bc0d88029062e265408c90d3015e145407f856101be41b493c8046815f0cdc19f8005064a12bc02d873105e601a484881f71d620c0c190866f23da140427c906d02524352053cbf72afd01a60348015014e06c419b833f000a09bc01480e7015e4b04245895505e60c5c4ca40af872a005419b833f000a029c1378069063a06c4073813f104e21d415e82c300c21cac00a8337067e00141378325060608e418b84af057229c45d781f702c501a60348317015e01ec11040af80d204ac1118125016a02f400a80a703620cdc19f800504de0384b2780af201e3f247f38fcf0502032a070c0e720d2420c0709122815f01a4a4a8317066e0cfc002844109b901a6057831d002a0cdc19f8005014e09bc19d862f294a387c190964f208e048481180f9202a01a424188150216071480b412187e606f410e862724b503e619f812f208a048480b831707e60cdc00281192bea410c27d851481970ba42418814810720bc97d826f03ea493404140a7863a0cfc05390db002a0cdc002831701964144140805a81970054073833f0269029e18b8337043e05e4053801501ce0cfc0028325060608e4257805b0e62032c02f8243057219bc349973703a64962065c1bd0442496c12d90211fc6032c03289bf2209029e19f8ee1066e001419280f9059e052c0de821f063a4e8c0d082b902b2029c0b3c4b503e5052e18e833f21b600540738039050204d482840f9802a0cdc19f833b01f2436c18e8039050241440738121025641c499a814a81f30c7419d81bd066e087c19f8ee1002a039c01c93a303420564053816729b6049407c814a82cf05c453840a7867e0cec39d80a71975058e2fc90d082970014810826f05ee2224418816328ea052cbe8902282630014848826f05ee2224418816328ea052cbe8909281f302bc085813f01f204c20b1c26f0362059a09ac121025641c499a9020826340844b48fe281c30a0443c82e8802b0cec19f81f91fee042c18e833f067642ac83c801520ba04ac81480af01c2521c40380df112a555c248916321f212148b040e186760cfc83c801520ba04ac81490ab26a245b200ac33b067e41e485580e1002a04c499a9028802b0cfc19d90ab01a641e40d28321062e07e47fb9175026a00541018823101e2acc248849f22c6105c03d925b02c64bc2101c33b067e050c8554015a2ea42ac070916d0ff6125c00a41f9867e0cec85580b501020cdc0028325062e0c8418e81a50406050c8b58823104a4c0c97d81f903ea43dc0e1821b0422058c03d922084230cfc19d86a909a2084210dc12b298e40a2101c33b067e0c8419b8005215602d40a1882525f607e40fa90f703860c5c065806f04b5069619d833f21560c8419b800500be06940a190ab1fee02d4411882526064bec0fc81f5159a43dc0e192f92be240a20fcd587010641e403281252051069602f833f067642ac18e8321062e0cdc00281ad21ee00a40fc81a5039606f43b686b722ee445c01984dd09d248ac28a810b0232037c10195690af2450c8b541f98642017c92d41418aba05020d6c1c324b5065e1d28bc905ea2af20c3c34b00160d3a0c0c5e108f90286354848680b31aa40c34041880a0e341c380a1249100fe0c881970f1a015402c83bb048d001e01f804105c2001a0adc3170f96017c1a640cd819a2daa09dc0fd062e5b2417d850b05ce197c382813b24ca04cc210848906b504ee07e83172d92))) (q (ReplayFast.packedGroup 6 0x193432a80cd2e4a3e8a036d2bb2d920bec37d8109017a01b405f40c385f64aec29c811d01be563205fc55d07ed01b695d82fb2d921bec18b8109017a156403680be817b0ffc00680c3062e03f4a0e8101017a13940bd40c396de0e4458c8b0b14c61a2c9f786670e62104205fc0fd0a7204e4a4a82fb028d02f61ff8487016b03f417d834b2ea62482053c39116ae2d249d38b3e8133199407240878df6021a01ec7c9007901463e68050812f1c843d240898cd206ba041c0152a3501be385830c80d3099415b40658ab205aa02dc70d0b9100be01781be80a313a42b9400d801a016c026c55d062e03f4b6482fb02721bcc37d82e7014a0fdc018c4e10111003602d8031001a5ccc29c93d300a10036006805b006215640b587090e1624b404b804d18ce47a40328c0327ea013e159946c809b016c018800d0ab205ac384870b125a025c03784e10e8607640278b9b088e0984bbc9683163e0c0c0b94031801a029c384870b00b6025c0268069198232242a58bad00ee020c0e6866d00625d72034c00d014e1c243858097016a34ac394809907aa01a457c82f308b2219c6014099809a025c5238a4500b614e40068cfd1806147c33984630ee20984178878b12761194984859b1d4a051404c40b5801a029c384870b00b6013405a80bd0c12147c5e6826105e214fc5a797c101da45bc56140bd812e029c0068709016a1c2c026854b175a168c5e0826103f618e45a0823719e102d602d800d24ee073475e894d07be29fa053c04900b5026e0768554812f568402d406180c210a2032c04d001a4db494a806880c31f34b6485330df642d202dc05b241e019202dc06500b61c240308d6d001a11ac5f2809724022b7204bc93523be4a2c62580fd24c602145b4832b2d82067c23a40858ada025a030c06100c901ee076862480c34aec00680611ada2f9465183df2fbe2da2037c7090e4a50bc633405b80ca139438d800d00de4fc428e805b00f6300c3898783127a23cc08784e508d60544c08811106f2358463383cf06e22e1a03dcbe509ca1c6c9f8805b001a01ec2c78111189501ee651811b256e02145b4406f80ca01bc0308d6d09ca026c39e846b001a029c07684c901f60d5c0128be5194601ec2c78321029a312a053c09b17ca003465183df06e22da2037c06f0137026c95c8b688137016c5f28d6d010b003438992bb0d26312c398830b2d4a0bd456e4083995a002403b407b801a2da45f282c1194501be032806f001a00c402d8b691ada0f74651406f89ca11ac16382cb00de13341a3825108562752037c32105960b1c39e806f0992423c78b83b702ed01be35083210712527409e809b143d016e006805b1d7901a667e80091af9019602684f5001a343c231806519c2147c1ff8d6d0a964dac3f3893f27521c4c1d0406587fe343c0268d6d0a96019456e80091ab2003495c96c925762da412e8be518960c2ca2782f5209d01966b6872f001a00246ac8595009a118c0308ca3108a2f92026d2131a6e0034916804d192e020c916806904f601bc02685a10e12003464b821906462d740eb83030e1616bc481894100c90136916832d1a9e0b3c026807a80df484c037408385e22f62026c04d001901ee64b92b916ba01a40068bd90e262b4433a871680df012469b406980d248140348c41125a34da034d21318824aec1ff800d17b2325c178829d1a0a01a438487290e26353c321968300ca2d74181893523be08dc5688d4522de4b5c07696c319c501a690e8d3680cb00349b687851a7e19cc0048cd680c3003433682ff0012356202fc0ed0481016e0048ab480a30fb403b404f801a4f545cd404d97b20bd4568403b81da0c4a002c351000a0d2a018d0e705e20bcc53f400d881601443de83350f9a1c24006804d0a25003602887bd066a013c3e6805b001a2524435870900624aec18b80fd2eda0f4c01d836280b701443de833525764ae41b1830b06850146018855700a1013e2058549009e014695a8030809f00c40b587092b420cd402683630a265004187824d06860f4c931930d0461013649680308097157409b4031809a0da402580310815012e1b4872f009e0d0c025836307a64aec193837d0ed5013e027804b06c64874205404f86d20f4c1ff83350e5e012c1b192bb0e121c3c2058031064e0f4c130922d2db65f0418a82b101da0df423183c30a21012e025804d87fe0cd2025c04b2572012c07e836924260c542a584630ee61cdc1a1869306161e8c4a4831705f65b24a0e82e70aca0f4c379825d0c9a345ca0483548097102c13d83ff017e1c24024c4ed028100c62a5922d0629009e087826c803f0f9c22985150c860baa00cd2bb0275005612b8015001615f41718522802b018400f8015000a5db4013801500be001490f80dd249e550c00c954701e50066002805f249e005400c82590099009e00f80051a4e005200fc015025a007c2b6818900c1007e002811f2cc20e2c2b2806e80331eec9a6401580be007c2be8027002a515400c8123023e109a00cc01f00be15f427983b5090200c400c404781fa149200ac01f004e095c002807b002a014409d8398808b0bf427383fa80670acc29e4031823a51bca4a4027800a07bcaa1401f80c2007c06f92bb00f5007e00f8027000a043c09b4027804e1b0c363801f000a043c09984210912) (q (ReplayFast.packedGroup 6 0x404173815b0c9a195409d80cd0239009e0608021009a01d401380710b52008400382292fee251c3f080f72b520bd40d440758042152406180fd25760becb64831724ca536c08082e70272037c03a8655026a15aa061c04d00410306084802080e3008401ec0fd0e420bec18b94db0aca0db41734021804200f490e8021018200f403b8027031a030c07482f104c20ca45a1922d0e4a2cf44968a5d0c121164231807081071c94157874f01065af433385ec81d301dc0608b0501d2009a061c027031a030403b80c3160a03a64a68a72818f24b430440c380ee0984010922d018200f401380c3167a29742a583130c1203b418e920c8187009c178894d2ef22ada060c03d004202a42ae856f0157409426c4071841624d2010c03d00e25f7c03b802106122cfa038c6090e5e009c055803d00420c0c03b818d06122eec59f82f104c203046df8015028201c4bf98cd50c72337a060c54b2ec63352055c03d004e52d411a872f007a07040138bbb0e2603546df854b19a900860138077018207ec0108bbf0d1e01fc5394021815618242b6803d01560082060c03d0156182403b85490182115c66f40c1804e4a8c4a38635177502ae05585490a964f0466a40ab804e01dc0fd872f01561e7a01ec077004e00f42c780c124262ee2060c077004e00f42c781d903e603042a586091776052c345943914e5030601e8077004e163c18391e50157251c8e58a72807b06b403b8b91184600f49168c20807b009c3898797007a0c0c9ee8b1300a35b0c0768313007100f6013871305e207ecb41854b0e4a1cb43048c2b00a2309a013c027072d00a623182610e1e06d42fb84652f45009e0148609245a0a942a5803d00ee1cbc14a80270552160414f4027804e0a8418e80290c121cbc3b98043083208dc0ac855d0d4e0a6c030c2d506c1010e2ae822e807b009c95d82a08053009c15092bb00ee00f41548309053e00a401382a101ba019418e841904aa5df4076894723f617da01ec0272fbe0a82014c027054203742ac8083002a036418e82c5069a095408581150b19009e13d82a10086009c150804305321e5c20c850925720a54154869300521d6416a823b0032252c4a4925d120221ac47296410d620a7c2fd85f904be1c3c12582ac80531e5c28480c7072d009e398803d117a252c92e890100524ae414a806d0f66177c01340298542010c14f8731117a251c8fd802900ed00f61cb85390079011e17d815a8087001c18380768053541414a4027852a2454b7e81791e620a6a010c4570c1100663988694801b136c69e4007a5760bec1818007002a0d2407e834d01f25f6492782e703ca1954326877f0032047421c812b0199001e1819547001a4ae41ff806d0052001c01c830b0665003630a97bc800f011c01483032a8e0ffc95c80fd05ca01b417386550c9a1bec379800d0b72001c9d185d700420eb41bb82fd08f2032438a88e280430c2c1e24007860603f417382e5008e4ae41ff806d047600a4aa381e5004a197c382800d059e0d341a480a10596066c3b0802106060b9437d82e70caa175c32686f30b7201b411d81e52a8e010c0039495030238a2003c30305ca0b9c32686f30b72551c0f2802506a60b3c08e8aa520de12240aa8a651fa603a40038027082e44f479392c1018207d403390e5296e438a013c133027212f4013404787fe4ae407e8303001a00c41a683490ebe0282018d54705ce079417280250c9a1bcc09281cb23a604cc0ba9409196900a6181954707fe4ae407e82e500da0b9c32a864d0df61bcc006802927460494937803100c2593c8e98399026604e406f84bd0912011a030c5d70b7220240308d6717d63144bd58d5e80c30c2c0ae96a9172900a618183ff257203f4036800d069a0d2405082cb0ebe1d84014803180720c2c571402986060b9417395470c2a01b40f280250cbe1c14167823b00420bd402e830b17d5008684b912f20ea437c898800701d200a40d983a9283e4b0489680ab2ae20152006c2fb06061594010800d25765b2407e86f30df64994173803101bd0036006857b0aee0c0c17d95470ab25b2407e86f3024e030a006c303001a018495c8303016906be3878574810f211c0ff823b047e0f9400083451e41008e0118393010e459a0c0c181076506b603b826127d906ae0828014817b4ae405e41a585d609c4a2b829083430ffc050419f8e161c3c1fd4189811a107a0bbd7a1078905ce01c81d9050505c679e85bc82d70c6c1e6415382a64a440a440e181c2110405040bf8ce65d62006c0bf0019031e063800c816b1aa405a415b82b600320b3c6a90741005600a800c80f301e4006416388260032041c083001900f601e800c8227044c00641058d52041206ac0d5001905662f4800c829724e40064149a55600320a0c52d001901c6038800c827f14ac00641358d52520a098c51b001904be934800c825b1aa41c1412b9f460032094d46f001904963548acc82475a7c0064121adca003208fd3e10019046eba0800c8233600c006410fae3e0032085c2e3001903ee9b9800c81f31f2c00640f38d360032073c6990019039633c800c81c3110c00640d98f9e003205fc015017d032e387870b088901b605e806d05f6056a063c015062e02fe3e78dce817b03f4036877f002a0c5c17d97530032040417381470692) (ReplayFast.packedGroup 6 0x2fac5718019004e199c4b2850701b5008e1ff802300321cf401386670e9a1cc4345805d09ba01a4389968d2a720c0c4b285492f9202a40a8935b070a05ec09e95a280d329e4a1c8ba880bb008c00c80270e9a001c95c881f1296251c92e87e100ba29e458596fd04ee2f8a02ed2011c32147410380bb0351008e1ff8019004e1d34628803900ba2e540118007257203ac58c402387fe2e54389802718a21a2c9d68c1100fe0c4c283896480330ffc013801918a200e402e8c31172a1cbc38980691b7e5cd416782610626152c181896501da5d8461e4019804e008c39880191792065c389858f2e6a001c6414019804e008c00c8a790e26097c2c78aa3000e501428e8207159606a431c893115b50066013868b0e62199ca1c80691752001c95c881f1616252c0e9823b0032497410985df2dfa05e47988be280d30ffc34586670e260bd4b9a95390606001c4b297632d2d008e1ff8beb15c61c4c12f82f5019e1cec302929b1ffe01cc1c6869f2522598c27e8069047a0ffc65480211a2a34f426093c3056a152418189652f92008c0e740cf87fe345439b8beb04be2b8c0138d67025a32a400392b916de5bf40bf884f10d64a1c0db80cf051104b61ff80271ace2b8c00483ff03aa1a245f5825f0e263454333877100420a5c69e812d28d624eca518dd2825b1184bcd4107802220240ae8107025a093c1ff8d5f0022375c0238c9e825b0ffc0ae81071abe2f84008812d0b1e327a096c51d01f2005410380fb0941041e1ff81071abe2f8400888090eca5a32083c3ff1abe001c1838c9e81d3320c1838c3081cf2b2c61e94391921004623e83ff0022041c1ff83b100220f1439880e70d160a1c3358065000e4ae445e83911296006411d81d324ba177c10996fd02f23cc41d9406985f60c5c07e806880cb0ffc1d883ab09ba03a2008c3ff02820c6c95d83b101ce1a2c0968719058e1cfcb1e814d07661cb4008879b129623cc480828709ba19ac0a285df029201940058a9082931c6492b84852e1d05161ff83b10e5a1a2c2e3835f0d5d00460a083ff0a921cfc18d82c7029a0ec4be497df002212c41d2412d87fe050418d80e707720ec405081df0e1e061c157814526c65f7c09641458bbe179c15583b282830e441ff83b125760eac0a081df028a1cbc39683a507661814a2d414587fe4aec1d583b1028a0ee20a0c3ff07620c241dc80e72ed20a1a073c3ff07720ec407380d52576077c1d5872502820e440a2c4dd0c850506073813f863603cc39080e5002a04d41198149013a064c0c783ee826b1c840f081dd28120092073c3ff01ce04fc083c1df007a137a03cc7210efa039400a831b00f204d432f81dd2bee5024083413581e61df4311814907a2064c012413388120f141dc849508fa0e9409687310b2a1c54231972b0db636ca096c3a50a924f04258412ba8424db2092c44504760b7208ed33d0349043664193a71921024613f82ef05ea0bcc5d24005800a0d243e685850121042e003896481ef007401040e982ee0a1a063c3e726ca0ff2062cb5b07ba062a061c6672db6008428f8789126a0f0c3b880770aaa08dcbef81d101da58fc06b8d2480ef0cbc2ae8076818310c422084b90a3e0082052c06d0cdd025633781d3154501deb48856f031e1362021c66718ee58c4071404184ce008201fc3ff076200fc346838f2f820ffc01f868d071e1a241bb823707fe0ec401f868906ee13fc021403f87fe0ec401f804107fe0084024839f05fa1c3c1d682b30cd2157402194010d060ddc21885e72a5e5bca021c55d07fe0084076804905fa0e7c916831f07860dfc021807586420daa021c37b075a098c062838f03764ab4440886b11ca1b3c24b919c80830ffc1d8804907fe0dec01f83ad0762010406982fd0a7248b418f847708f60084334839f2f8203141c786cf03ae21b4434877523f6013c03a885480830ec40108049073e0bf438782b30e560ec429c8263245a0c7c1e1877708ee11ec33497c100960e3c0eb96e106ee10d41bf8463120e01c40278075067a398201fc3ff076224b41ff837b00860e3c0eb8021076248b418f83c30eee19a41bf8463007e0bf4130921d073e1c3c3948907095e0434000403f87fe0dfc021837b00420e3c0eb83b105fa4874130831d076248b418f846307861ddc334839f0e1e1ca4483859706ee1d242ae869f0272027c052803f0082177203ac59b0b320ec4916831f08ee11ec07880ef09f61f4c41181430aba3aa2038c59b0b3253d473e404f8b36166473a81451d49010e1ff83b1065e0ffc0108043073e5f2c197922d063e0f0c1bd87770cd2013c496837f0e5255042a482370d4e0d841bb404f91aa240c1bd82fd066612bca0540218042013c1ff8338809f0ffc0274065820a04b429b9256809f0084673804f0a72036408c404f804256840268077245a336c02780650c12118c0108bc704c21c4c3e687712c6624ecb5b8abb19ee1cec85a88670c0a33ba027d5a1009e031c01095a1009a01dc02780712c6624d4913893b04c20bc413d8d010e16199c9168cdb13f227ec3b884630e521194984863f0b365c54000836701e203bc55d87db0faa22444128311028608ec04a404f80423404385804d00ee30bc1318bc705e2013cb19407180422f1a013c0e7027d008601380210efe03f495d82fb062e)))) (q (q (ReplayFast.packedGroup 6 0x438a921308120ec411b83b30c725f7c1d2401383aa1a3c0a791bd0a06071a006c013004600645ca82cf000213749b6893523be484c5ea8237001a4a245f1402387fe2faa00cc3ff059e10fa009c0190046009c0098038804f009c178800126da24ec472893d11e619b41ee8b4908d61d2c088856d010a077c02d8b66804f0bc4000936d10ce5f7c55e402387fe004c571401987fe0004336801903322b8a00cc0010cda484c2ca872f002621142318aca80270bc4000871100261ab40004013a6da0002008c001044a0a1a005c01501f203ea004c2f5240224f499e822b242e062a000c0190022002400080d50cce004c389800b257613743c28935244e477c49e89010d16008c64f824f1a6609841ef81d500fe502cbc58b6506066034685808b029e355a011c0092576008c64880092576002c008800101aa199c009871309ba1e1449a91df2f16320c163874d063a03740f48df30e0a05e4017818b26b61faa011c0110012000406a866700261c4c00592bb09ba1e1449a922723be0f7c011978b063a009c5318b4928160374307402780120004b1e97df004d00be004800100161cfc3a6935b0b95009e00580110012000406a866700261c4c95d84dd0f0a24d48ef978b04c2489c49e868b157a34340ea940b301a053a011c00b0022002400080d50cce004c1ef8713257613743c28935244e477c5ab8acb063658f4a058d3501da5cf496b401980120704000401387fe00240098bd501fe0c7495d9761087d004e1ff80090002035439f82c7257613d45f0831d087e05342df811102cd0036bef8bc880170ffc5f583ff002200240008d5f257632a406a9633127a002c69e86670e7e0b1c0068b6f063658f40a68d670b7e2b8c2cb868927be0082006c009000204441ff801100124aec654800101aa199c6af800b1a7a0b0407880ef0d1a075c1029633127a240492e893b04c21c4c51487711a2a118cb5b8d670c0a24c401080890eea00bc87a91830429002e1ff8beb07fe002400080d500224aec6548ae303aa199c02f836680030ffc0008ae307fe002495d800119522fac1308d5f145228ac00881df0e161dc433a9201062624ec07692131a7a189468a8463289a359c3a481630e5221140508070800300042b183ff00124aec00881df003219d438584dd0f0a24d49138023087e002c0068027281603b408f86250025009e00580230022006433a81df0e16002495d84dd0f0a24f4006866f19225d742a4969708ae047c020818a802700840088013129a4fbc053401380124aec00896970219002e1ff8009257600640ef8023087e004433a870b09ba1e1449a92270e4a02840828dbf00161524009823b278202949f7807b2815008e00492bb09ba00340ef872500221c2c01180790f8a36fa011c3ff0022006433a81df0e16002495d84dd0f0a24d48ef893b11ca00343928023007a043c082800b02d5008e004823707fe002400880192576137433a81df0e161e1449a9227063624ec472800d027e0284345818700460abc07696f328162f8a000c3ff00124aec26e800d00020c6c02e855302da009c0d5810502a501761ff800900020c6c95d84dd001a1c8401381ab020a0394b668135083a0274097403da576062c10792d6804f0454000852f0a3a004400c81df00124aec26e800d00461a2c347810f1a6a1d14bef8d0c8047002418d80110cea5cf4b1840018a5e147400492bb00321374008867503be1c9438580230dc618dc3728001291e58c408a83030a9204dc06e9697129a4fba011c3ff00124aec00c81df087e150c010852f002219d438584dd0f0a24d4913893b127a1c943b88023129a502c0da8b5701da118c3128b48804702543378c910d261dd200cc1df00124aec00c83ff087e2a8c26e977914c500661ff800d03be1c94008870b00120c6c00c82ed001604fc05095971b7e0d3c49d8549055e23949e096f315da415c56d401987fe4aec26e8105027d003612780092576327c5f082610022077c38582f12ef22d943b89201062624ec49a91df046e355ca2692d70a92140c9e08d3280130ffc008801903be002495e8d5f000e4ae45b2824f0d26160c5f04009802200641ff802317d600240ef8c510566055c0ce400987fe008c00681df0e164ae417d810916de2b8c0138d3d020a002401080bf127a099c08d8d6680470ffc011803d235d008e1ff81df001a1c2c01182cf05e20984bbc8169033a141c189402387fe003439081df00460174608806900421a040e49451033901a6608872123ce24ec47281c9301e1b2c072405d83be1c94390870b000e4ae4b9a80e50012008433991e72d4a24ec34981c91631008e01e84dc801b00f426e83ff007a46bc01180e50e42077c385805d001a30440e4893b08b2060a006c3ff0e160764618811f242600845d6800c80bb0ffc0ef803d235e3144654802301ca1c843859213001a047c01080bf039224ea013c3ff2ec9008e1ff802317d6009c17d83190209009e1ff8c5104be077c159870b0a6a32a2011c66703be1a2c01e84dd0e0658c407485490a964f0407340198022041c1ff80270cce1d3400c802317d62b8c17a805d25720bec5b780010d1a074c0818d3d00d250a449e87750176008202ec3ff00462fac571802719520174a828903074d01a61ff80bb098101761ff80231952) (q (ReplayFast.packedGroup 6 0x3c03d85e70bbe0004026870b0106081415581952fbe2f2c2aa826100762b02041c66700020134345801b127a24d4913800f23be1d64bc680332f16020cbbe888d0a7224b40728a5f12fe26040e681d52816008407684fb009e1dd2041c01b126a477c019978b001e01ec2f385fb0bf2177cbc685490eb224ec472893d1202211c3458001009a1c2c3338771032a5b9c11d81d303fa1ac42188743099e34e429c892d0b1a024407289c5305e021c15d9616806700cc047800f00f617c42fd85f90bbe006c49d88e5127a240442387250d160004026922d0e16199c3b885390106272c4e4819519264cbc01080890bea2a8411d81ff047e1ac41f28ea4810700cc333800f00f6179c000804d011e48b404180c50be2177c00d893523be5e342a487590606489c1ee8b0916b21014b8b8a6103224a44a05967301da527404f8138810700cc047800f00f6179c2ef801b126a489c000804d245a0814155819517ae2b3c04d940a80670004916800f009a006c49a91df0eb20c0c3858521030a00cc6078051162d00ce007801b126a477c3ac8001009a48b41838033174d01ee007801b126a477cbc685491276239449e89010e4a1a2c000870b0cce14e4b89401b80020134007870b2b2e006c179807b0bbe17c40418791232e008203dc00f2b2e006c17981d905da000438580b10f22008401c807b06125b6c44640b1801e565c047c001009a020e916851480f70004007870b1f16020c1e5401b801e1154acb8001009a48b400d80210a3e145200dc07b001e115428e95970e4a0004026922d0cce157422096db0e86029428a84cf0be64724048854b003651dc8bd407b801e115428e95970002013491684310aba1d0c26785150be64724048854b28ee4baa03cc019047601fa02cc025047601ca021d2b9062e02d2007c00f0162000403c808d011d003e333800f000206340f983df04c2163c02180e3125a2c8419080508087199c00781f329da24d48ef826107be0634000922d2f162d7cbe0803b15a5003e000800f0042010c55596db0119010e95c831701fa5b2417d95470aca0b9c05a86f3034201641478126801f003c95c8317009a068405a400f8d160634007885d126a477c03d8c99278248142a4804280f70634007885d127a212c49a8aab0d1636bc14280e30a920004a008683031610c40f580c0800f177c2f8932f000d00360138e4b0019002e03d8e4b001501e607d807881870ffc061405387fe014a070c3ff01c101661ff8058808b0ffc02240b187fe02c2064c3ff019103ee1ff8372815f0ffc057407d87fe01f207cc3ff0a1903ce1ff850481d70ffc14540e987fe13c2073c3ff10b103961ff921481bb0ffc3c340db87fe12ba06ac3ff0955033e1ff8498819b0ffc50940bf87fe284205ec3ff135902ee1ff89aa815b0ffc4b740a787fe2aba050c3ff08f102761ff8ba081330ffc592409587fe3182045c3ff131d01fe1ff8b5480f70ffc5e9407987fe3312039c3ff162101c61ff8c9c80db0ffc4f0406987fe277a032c3ff17bd018e1ff8b6280bf0ffc684405d87fe352202dc3ff075901561ff839e808f0ffc1c7404187fe0dea01ec3ff06ed00c61ff8332805f0ffc18f402b87fe0bf2013c3ff176900961ff8a8480470ffc56b401987fe2b2200ac3ff15e500461ff8970801b0ffc659400b87fe3472004c3ff1a85001e1ff8bf48003001c004804707fe002400680010b4a32a4008866f0d26002c01580208017001c0054011800e002406a800d17524eb407c8011002a484c00080f30642048c08982ed15460abc7d891bb0bbe048426a4009801a00640048ba88033077c008800d0002006405e866f15461374900893d12764cf443194571cde0834608401987fe00040088007001a16940048ca90d262a8c26e802b02ca1ba4010835d0a8604a2004c007002a1dfc95d82fb001100460038015001a0eac3bf92bb05f6056c004c31701fa04ec080834905ce051cbec864d0caa04c4066400787fe00340038ba919521a2c1d5921300022a8c26e92010806002449e893b126a077c60893ad267a218c8ef871b0e621fd4a2b879b055e177c4959696800f0ffc00092bb000e4ae417d806d062e03f417381d10032008c11d801118a23f6c6b34011a57201b4011823b0032004400380012d5202645f1402387fe006495c806d25760004571803915b61784a154019ad921bec18b82fb0aca4ae495d80ac80230ffc18b82fb01fa0b9c32a80010b4a5b2491a9547257201b400392bb07620f141dc82870e2a05947c3823b11c6077c87083b300624e8cb1b400d87fe484c0068011081234f42c78bd480230ffc0088ae307fe004400680190e6e1cd468a8d6708d6021200cc3ff00220ec417981d5000200341318e3107fe484c008801909820ec417980010e220034131827b0932165408580231a2a118c095402380c61a9c054856d15ea46cc1ac802500aa04f4862401987fe00441d882f300021c44006826304f6484c24c85951ba60ad449d893502164c24913846311fa141c68a401180220004388800d1bda163c53c4011801a07640ef827b059e004407c868b00c9004600681d903be0ee438d830704f60b3c90980010b4a0a1c26e89a90e7a04ca006c3ff059e00341d883c50772098400c83910612075c26e801105ad00661ff83b904c2) (ReplayFast.packedGroup 6 0xff417c82bb0aba005cbbe81cd004a10f200bc0010aba1c3c0038437086601341fe922d07c6179c2cb80090e4a1dcc4a58949128e23cc47281b523f65bec2b48fd50ea2119c234843d0736135c18485f702fa232407880168023004438785e7063a00243928001009a48b43458773000e157400d83e704c2124c4a4977d08a60734012c6a700c1006e000855d00221c3c29c85e700121c94026868b0ee6001cbc584630c72252c4a4826112022394049816f2e2649dc16a40118bce002418e8001245a001c175978b0aba252c47989011faa11143d982dc801f00040038011001e008c00d870f125a0be2007c237001d008e49683808037003c18e80090bce5b1c2c9936302f20de42a48c3a803308dc1eb4011801e006c00c806f0021006e03b80008033193409a4011801e001c00885df055612ea008c001245a0024003936308a2152c08e892e801f00243928001009a48b40038015001e004400f4015925a0002007c00f0002013400383fd001b0244006401180125e2c4a488e512962404007831d0002013434580070022067c1418d390cd608ec26786b1086215743a14011800e0024bc58949128e47ec008830908c61c942a58799006a252c480925d0d16123416e81250cd6015c3d996410bf217ec05986bb214e426485d40118612118c392854b0f3200d43b98581066200a2007c0090e4a00049168007014a114c4968445019610f4130854b08c6082c42f8293040209d2006c0092efa251c8fd8309063a0004003892305b65bfc17c400b8612114a004c001000e003405c800b00b600ac02a804d007e0024997920301b6177c0af980f10c202da006c00700aa00ac005805b05661cac006804d09c200fc04b80a101923e3a006d20508d6001c0d0800d010a00f2006c0070086010401780cf00aa00ac005805b05661c3c34491c12de624bc49491fb0062036cc0688fc8017001c95d803f00160c7499792030bbe00c406d815f0abe1da4023400b800e00ac95d804100aa02842f88009017224b40d0900d00610026003803f00aa01043bb802b04c20284298802f0b2a1c3c39484630fee23847258030800f003c00d8001245a001c011804d00e200540168935244e036c03281db00be1ca449d870b0ee20984232893d267a392c00495052816075405f80cd10c62404423827b0cce14e4008800b01a209d413c930903620aec0af863724060084006806304761ecc35885f90b7a021c758400d8ee20004916804d0036001c038806504c2003c00a802d12761c2c0118935244e036c0ed805f0e52502c13d893d108e033405f950508ca199c0ea801100160344a26800c8023008c033806b03fe58fc031800d846e0172005c0f5103a20843eb889102c239cc1884007801e0004026801b002a00b449d870b0cce1dc429c892d000e029c0128011015a0064130872908c611949848d170c7e166c127836701da03bc078804f0fa6147c411889700420d940a183751d2d001e0008015125a14e4026801b01b6003c016893d1202211c99e86670ee2001c005800d00fe01e434687b31ce61ac42ef815f08624cbcb398021090a021c99d400d8036014400040078002013400d80db002a030c0078729000214e4026801b01b600b449d88e5127a2404423870b0cce1dc4006802700e602f405d80590d1a07fc3d986b1010217ec003843105a60084043903a804f0754231800f0e520004026801b002a00b449a92271276218c13d870b0cce1dc4130924328165414422846501de03c42cd8637004e022c01d4027801e1ca4000804d003600b449d870b0ee211943cc8863127a2404423866703fe08ec3d981170d6217e413a874f057612a4a6b400d800214e4026801b01b6003c016893b11ca24f44808847267a1c2c3338069078e01b4013800d01ce029434681ff0f661ac40d7808108620b4c0d1903b004101460618014805b036cacb401580360004026800f00a600540579596802b006c000804d01ba014c0168321001e1c2c00a80508077223c1884033af921d1c05184c303ce287a00ac935244e24f44798033003600040268053005a0c84007870b0aba5b6cbe08fd501b60084076926101ae23f423080190d460052019c01b0002013406e8053245a003c385866700ca01f4a7682f128d900b600d800f0cce00ec2ef8075005a02640398dfb29d900b600d8001009a037403a803b0bbe1574007870b0cce1a340eb807b01aa069c016887d006610c4341407b80ea199c000801b009a0374007870b060a02bc0d340758002006c02680528077000400d804d00a6000400d922d001e199c01d826300ea018c0e6807300420bc4159851f096501d6007803b04c6006c38586671c0e0c140d382f3004900ee00d800f0cce02640eb803b28b60254075809d06ce5a8c2f3868d05a2565c3e0893d04125a1201dc01b0132075c333809d06ce5a8c019c0ed00020c0c06f804a80370004026800f003624d48ef875900f6177c2f380332f1600ec03a8089014a07640418b1481130c2493194cf0315020e2f385df0d96516c0ec977d163901d600d893523be003c03d85df2f1a15243ac830300ea028c04140758076003c00d893523be5e342a48074810700ec00d893523be003c03d85e70eb20c0c49d8001009a1c2c0c5851917320984028403b803624d48ef80332f16))) (q (ReplayFast.packedGroup 4 0xc00980f8801f002c0038005001200340ec846f08da00040268539008a1c3c91680f30e4a1a2c3b9854b2f16118c4a58949120223940da97131d5217e42fd8170801b00042ae8007000a0004026804508be0acc1fc83f50e1e48b407980090d161dcc00683fd018e152c231894b12924d8c48088e51f2617e42fd919d1d52134c2de400d80020134003800508be0024022868308621864000804d0d95002e2ae8000800b0044002800b1296001c15f8749001a08dc222400d800e000402683fb00120c2434f803705b9002e00680150002013491680090d16001c3ac978b018e00640054005801a0054000804d245a00243458007002e00144a487592f16002c0634005802e1c3c0068011001e0abc18e80090e4a0004026868b000e1e64472801b0a9614e400e84cf000a1d44253842305da177c069837900965c5c076844f05b6062a00ec0092f16252c480854b00021574007831d0e4a1a2c2c5874301c2008416a801d2e2603b43a7983b0f55006e000801700121c94026922d000e007a00cc00d002200049168009000e5e2c00c40178002005c2ae80a901561d0a00bc00f055e0c7400084eb081e04f42bd85852ee1003600880150002001c0118007000201341fe8237001a10f2008c015001e0c740048725000201343b980070022) (q (ReplayFast.packedGroup 2 0x160008007000601342068009060e1b64131894723f6062420f83212f960b7a001c001009a00240038005000619ac0b94003800e0014000804d008a1c3c91680f300121a2c3b98539001a0764057849500725de4bb480e90606002c007845b08d61a0c27084310d66057439093b9091e00841ae83c30066) (ReplayFast.packedGroup 1 0x3000a036400040058006000429c81188007000402480070006107c0038003000a0e8c000922d07d2002404697df0aaa5b6c07180ed01ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38830 : (runProg 6 (evenMask 217) (s38830,get4 s38830 0) p38830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h74 h78 h79 h86 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38830 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z6847 u64 64),(R u1 Z4 1)⟩,⟨Z1101,Z4604,Z1101,Z1101⟩,⟨Z1971,(R Z5413 u90 90),Z1971,Z1971⟩,⟨Z2692,Z6057,Z2692,Z2692⟩⟩,⟨⟨Z228,Z3593,(R Z7369 u64 64),Z228⟩,⟨Z1349,(R (R Z5085 u86 86) u90 90),Z1349,Z1349⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5551,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2785 117),(R Z6294 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3800,(R Z7530 u64 64),(R u78 Z633 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5193 u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2304,Z5706,Z2304,Z2304⟩,⟨(R u121 Z2942 121),Z6434,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z938,Z4219,(R Z7740 u64 64),Z938⟩,⟨(R Z1790 u39 39),Z5306,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2492,Z5861,Z2492,Z2492⟩,⟨Z3158,Z6609,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3447,(R Z6958 u64 64),(R u65 Z30 65)⟩,⟨Z1161,(R Z4660 u48 48),Z1161,Z1161⟩,⟨(R u103 Z2021 103),Z5446,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2713,Z6169,Z2713,Z2713⟩⟩,⟨⟨(R u103 Z317 103),Z3641,(R Z7432 u80 80),(R u103 Z317 103)⟩,⟨Z1387,(R Z5107 u86 86),Z1387,Z1387⟩,⟨Z2208,(R Z5567 u48 48),Z2208,Z2208⟩,⟨(R u117 Z2845 117),(R Z6329 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z743 79),Z3839,(R Z7611 u64 64),(R u79 Z743 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5219,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z5808,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6477,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z968,(R Z4303 u90 90),(R Z7767 u64 64),Z968⟩,⟨(R u4 Z1833 4),(R Z5326 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5918,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3235 u64 64),(R Z6649 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3506,Z7031,(R u4 Z145 4)⟩,⟨Z1195,Z4707,Z1195,Z1195⟩,⟨(R u103 Z2058 103),Z5484,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2735 53),Z6206,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R Z7466 u80 80),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R Z5160 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨Z2902,Z6358,Z2902,Z2902⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z3879,(R Z7666 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1643 96),Z5254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u106 Z2391 106),Z5826,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u121 Z3036 121),Z6525,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z1006 68),Z4368,(R Z7814 u64 64),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5359 u90 90),Z1871,Z1871⟩,⟨Z2613,Z5981,Z2613,Z2613⟩,⟨(R u96 Z3303 96),Z6721,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3564,(R Z7256 u64 64),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u57 Z1242 57),(R Z5065 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5502,Z2083,Z2083⟩,⟨(R u117 Z2752 117),Z6249,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3775,Z7503,(R u4 Z551 4)⟩,⟨Z1474,(R (R Z5176 u48 48) u86 86),Z1474,Z1474⟩,⟨(R u106 Z2269 106),(R Z5689 u48 48),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2922 57),(R Z6400 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z869,(R (R Z4163 u48 48) u86 86),(R Z7711 u64 64),Z869⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R u103 Z2438 103),(R Z5843 u48 48),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3097,Z6560,Z3097,Z3097⟩⟩,⟨⟨(R u117 Z1065 117),Z4419,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1935,(R (R Z5397 u48 48) u90 90),Z1935,Z1935⟩,⟨Z2667,Z6018,Z2667,Z2667⟩,⟨Z3331,Z6801,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z6877 u64 64),(R u1 Z9 1)⟩,⟨Z1134,(R Z4624 u48 48),Z1134,Z1134⟩,⟨Z1975,(R Z5417 u90 90),Z1975,Z1975⟩,⟨Z2696,Z6069,Z2696,Z2696⟩⟩,⟨⟨(R Z254 u14 14),Z3601,(R Z7399 u80 80),(R Z254 u14 14)⟩,⟨Z1367,(R Z5090 u86 86),Z1367,Z1367⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5555,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u53 Z2807 53),(R Z6302 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3806,Z7562,(R u79 Z641 79)⟩,⟨Z1568,(R Z5200 u90 90),Z1568,Z1568⟩,⟨Z2316,Z5795,Z2316,Z2316⟩,⟨Z2946,Z6449,Z2946,Z2946⟩⟩,⟨⟨Z944,(R Z4228 u48 48),Z7751,Z944⟩,⟨Z1799,Z5310,Z1799,Z1799⟩,⟨(R Z2502 u80 80),Z5866,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R Z3182 u64 64),Z6617,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3472,(R Z6991 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1173,(R Z4669 u48 48),Z1173,Z1173⟩,⟨(R u103 Z2026 103),Z5450,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2717,Z6178,Z2717,Z2717⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3647,(R Z7442 u80 80),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1391,(R Z5111 u86 86),Z1391,Z1391⟩,⟨Z2213,(R Z5571 u48 48),Z2213,Z2213⟩,⟨Z2859,(R Z6337 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z747 79),Z3859,(R Z7642 u64 64),(R u79 Z747 79)⟩,⟨(R u79 Z1591 79),Z5226,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u78 Z2378 78),Z5812,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3002 57),(R Z6490 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4308 u90 90),(R Z7781 u64 64),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),(R (R Z5333 u48 48) u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2579,Z5953,Z2579,Z2579⟩,⟨Z3247,Z6666,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3534,Z7186,(R u4 Z153 4)⟩,⟨(R Z1207 u32 32),Z4720,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2062 103),(R Z5489 u48 48),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2739 117),Z6218,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3732,(R Z7475 u80 80),(R u68 Z373 68)⟩,⟨Z1429,(R Z5164 u86 86),Z1429,Z1429⟩,⟨Z2239,(R Z5673 u48 48),Z2239,Z2239⟩,⟨Z2906,Z6366,Z2906,Z2906⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3883,(R Z7677 u64 64),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5278 u48 48),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2401,Z5831,Z2401,Z2401⟩,⟨(R u121 Z3040 121),Z6533,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z1013 68),Z4389,(R Z7839 u64 64),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R Z5383 u48 48) u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2637,Z5989,Z2637,Z2637⟩,⟨Z3307,(R Z6763 u64 64),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3574,(R Z7282 u64 64),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z5070 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5506,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2756 53),Z6257,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3782,Z7510,(R u4 Z564 4)⟩,⟨Z1498,(R Z5180 u86 86),Z1498,Z1498⟩,⟨Z2274,Z5693,Z2274,Z2274⟩,⟨(R u57 Z2929 57),Z6406,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z887,(R Z4179 u86 86),Z7721,Z887⟩,⟨(R u106 Z1740 106),(R Z5294 u48 48),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u79 Z2443 79),(R Z5847 u48 48),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3101,(R Z6566 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z1078,(R Z4487 u48 48),Z1078,Z1078⟩,⟨Z1942,(R (R Z5401 u48 48) u90 90),Z1942,Z1942⟩,⟨Z2672,(R Z6026 u64 64),Z2672,Z2672⟩,⟨Z3339,Z6823,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R Z6902 u80 80),(R u1 Z15 1)⟩,⟨Z1150,Z4645,Z1150,Z1150⟩,⟨(R u103 Z2007 103),(R Z5424 u48 48),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2701,Z6081,Z2701,Z2701⟩⟩,⟨⟨Z281,Z3611,(R (R Z7410 u64 64) u80 80),Z281⟩,⟨Z1373,(R Z5096 u86 86),Z1373,Z1373⟩,⟨Z2189,(R Z5559 u48 48),Z2189,Z2189⟩,⟨(R u53 Z2819 53),(R Z6310 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3827,Z7576,(R u78 Z686 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5207 u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2321,(R Z5799 u48 48),Z2321,Z2321⟩,⟨(R u57 Z2951 57),Z6457,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z952,Z4252,Z7756,Z952⟩,⟨(R u103 Z1808 103),(R Z5315 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2506 u80 80),Z5870,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3207,(R Z6625 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3491,Z6998,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,Z4676,Z1178,Z1178⟩,⟨Z2030,(R Z5474 u48 48),Z2030,Z2030⟩,⟨(R u53 Z2723 53),Z6186,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3689,(R Z7448 u80 80),(R u4 Z340 4)⟩,⟨Z1397,(R (R Z5131 u48 48) u86 86),Z1397,Z1397⟩,⟨Z2220,Z5575,Z2220,Z2220⟩,⟨(R Z2883 u64 64),(R (R Z6345 u64 64) u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z3866,Z7650,(R u79 Z751 79)⟩,⟨(R u79 Z1598 79),Z5230,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u78 Z2383 78),Z5816,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3012 57),Z6498,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z984 4),Z4324,(R Z7790 u64 64),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z5337 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z5965,Z2598,Z2598⟩,⟨Z3261,Z6682,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R Z7214 u64 64),(R u4 Z157 4)⟩,⟨(R u96 Z1216 96),Z4729,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,(R Z5493 u48 48),Z2067,Z2067⟩,⟨(R u117 Z2743 117),(R Z6230 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3738,(R Z7483 u80 80),(R u1 Z405 1)⟩,⟨Z1450,(R Z5168 u86 86),Z1450,Z1450⟩,⟨Z2250,Z5678,Z2250,Z2250⟩,⟨Z2910,Z6374,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z840 65),Z3954,(R Z7686 u64 64),(R u65 Z840 65)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5282,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),Z5835,(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨(R Z3073 u64 64),Z6541,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1023,(R Z4396 u48 48),(R Z7852 u64 64),Z1023⟩,⟨(R u117 Z1914 117),(R Z5388 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z5997,Z2658,Z2658⟩,⟨Z3311,(R Z6779 u80 80),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3581,(R Z7319 u64 64),(R u65 Z207 65)⟩,⟨Z1303,(R (R Z5074 u86 86) u90 90),Z1303,Z1303⟩,⟨(R u121 Z2121 121),Z5524,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2760 53),Z6273,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z619,Z3787,Z7516,Z619⟩,⟨Z1507,(R Z5185 u86 86),Z1507,Z1507⟩,⟨Z2285,Z5698,Z2285,Z2285⟩,⟨(R u121 Z2933 121),Z6414,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R Z4187 u86 86),Z7728,(R (R Z913 u66 66) u86 86)⟩,⟨Z1750,Z5298,Z1750,Z1750⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z5851 u48 48),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6574,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z1088,Z4496,Z1088,Z1088⟩,⟨Z1949,(R Z5405 u90 90),Z1949,Z1949⟩,⟨Z2677,(R Z6041 u80 80),Z2677,Z2677⟩,⟨Z3353,Z6831,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z6934 u80 80),(R u65 Z24 65)⟩,⟨Z1154,(R Z4652 u48 48),Z1154,Z1154⟩,⟨(R u103 Z2012 103),Z5428,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2706,Z6094,Z2706,Z2706⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3633,(R Z7425 u80 80),(R (R Z307 u15 15) u39 39)⟩,⟨Z1379,(R Z5100 u86 86),Z1379,Z1379⟩,⟨Z2198,Z5563,Z2198,Z2198⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6318 u80 80),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z3832,Z7588,(R u78 (R u74 Z696 74) 78)⟩,⟨(R u96 Z1583 96),(R Z5215 u48 48),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z5804,Z2346,Z2346⟩,⟨(R u121 Z2974 121),Z6466,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z961,(R (R Z4287 u48 48) u90 90),Z7760,Z961⟩,⟨(R u4 Z1825 4),(R Z5322 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5894 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3230,Z6638,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,(R Z7021 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R Z2053 u39 39),Z5479,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2728 53),Z6194,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3696,(R (R Z7452 u64 64) u80 80),(R u4 Z347 4)⟩,⟨Z1409,(R Z5136 u86 86),Z1409,Z1409⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨Z2897,Z6350,Z2897,Z2897⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z3875,(R Z7659 u64 64),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1636 96),Z5234,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5820 u48 48),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u121 Z3026 121),Z6506,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z990 4),Z4361,Z7797,(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),(R Z5355 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,Z5973,Z2608,Z2608⟩,⟨(R u96 Z3297 96),(R Z6698 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,(R Z7237 u64 64),(R u68 Z163 68)⟩,⟨(R u96 Z1228 96),(R Z5058 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2072,Z5497,Z2072,Z2072⟩,⟨(R u117 Z2748 117),Z6238,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,Z3746,Z7492,Z517⟩,⟨Z1470,(R (R Z5172 u48 48) u86 86),Z1470,Z1470⟩,⟨(R (R Z2265 u42 42) u48 48),Z5685,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z2917 57),Z6386,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4129 u86 86),(R Z7696 u64 64),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2434 79),(R Z5839 u48 48),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3088,Z6549,Z3088,Z3088⟩⟩,⟨⟨(R u53 Z1041 53),Z4413,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1928,(R Z5393 u90 90),Z1928,Z1928⟩,⟨Z2662,Z6006,Z2662,Z2662⟩,⟨Z3323,(R Z6787 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3586,(R Z7352 u64 64),(R u65 Z214 65)⟩,⟨(R Z1313 u10 10),(R (R (R Z5081 u48 48) u86 86) u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5528,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2780 117),Z6285,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3794,Z7522,(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5189 u86 86),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2297,Z5702,Z2297,Z2297⟩,⟨(R u121 Z2937 121),Z6422,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z917,Z4197,Z7733,Z917⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨Z2485,Z5856,Z2485,Z2485⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6598 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z1097,Z4509,Z1097,Z1097⟩,⟨Z1963,(R Z5409 u90 90),Z1963,Z1963⟩,⟨Z2683,Z6049,Z2683,Z2683⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z6855 u64 64),(R u1 Z5 1)⟩,⟨Z1102,Z4613,Z1102,Z1102⟩,⟨Z1972,(R Z5414 u90 90),Z1972,Z1972⟩,⟨Z2693,Z6058,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u14 14),Z3594,(R Z7387 u64 64),(R Z249 u14 14)⟩,⟨Z1358,(R (R Z5086 u86 86) u90 90),Z1358,Z1358⟩,⟨(R u106 Z2176 106),(R Z5552 u48 48),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2787 117),(R Z6297 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3801,(R Z7551 u64 64),(R u78 Z635 78)⟩,⟨Z1553,(R Z5194 u90 90),Z1553,Z1553⟩,⟨Z2308,Z5707,Z2308,Z2308⟩,⟨(R u121 Z2943 121),Z6441,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z940,Z4220,Z7745,Z940⟩,⟨(R u103 Z1792 103),Z5307,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2494,Z5862,Z2494,Z2494⟩,⟨(R Z3179 u64 64),Z6610,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R Z6970 u64 64),(R u65 Z33 65)⟩,⟨Z1163,(R Z4664 u48 48),Z1163,Z1163⟩,⟨(R u103 Z2022 103),(R Z5447 u48 48),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2714,(R Z6173 u80 80),Z2714,Z2714⟩⟩,⟨⟨(R u79 Z321 79),Z3642,(R (R Z7433 u64 64) u80 80),(R u79 Z321 79)⟩,⟨Z1388,(R (R Z5108 u48 48) u86 86),Z1388,Z1388⟩,⟨Z2209,(R Z5568 u48 48),Z2209,Z2209⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6330 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z744 79),Z3841,(R Z7622 u64 64),(R u79 Z744 79)⟩,⟨(R u96 Z1588 96),Z5220,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z5809,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z2999,Z6478,Z2999,Z2999⟩⟩,⟨⟨Z969,(R Z4304 u90 90),(R Z7768 u64 64),Z969⟩,⟨(R u4 Z1834 4),(R Z5328 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5922,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3237,(R Z6650 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3527,(R Z7033 u64 64),(R u4 Z146 4)⟩,⟨Z1198,Z4708,Z1198,Z1198⟩,⟨(R u103 Z2059 103),Z5486,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2736 53),Z6210,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3727,(R (R Z7467 u64 64) u80 80),(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),(R Z5161 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z5584,Z2236,Z2236⟩,⟨Z2903,Z6361,Z2903,Z2903⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z3880,Z7671,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1645 96),Z5255,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5827,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u121 Z3037 121),Z6526,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z1008 68),Z4376,(R Z7817 u64 64),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5360 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,Z5982,Z2623,Z2623⟩,⟨Z3304,Z6725,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z175,Z3566,Z7261,Z175⟩,⟨(R u57 Z1248 57),(R (R Z5066 u48 48) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5503,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2753,Z6250,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),Z3776,Z7504,(R u4 Z554 4)⟩,⟨Z1495,(R (R Z5177 u48 48) u86 86),Z1495,Z1495⟩,⟨(R u106 Z2270 106),(R Z5690 u48 48),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2926 57),Z6401,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z875,(R (R Z4164 u48 48) u86 86),(R Z7717 u64 64),Z875⟩,⟨(R Z1736 u42 42),Z5291,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u79 Z2440 79),(R Z5844 u48 48),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3098,Z6561,Z3098,Z3098⟩⟩,⟨⟨(R u117 Z1067 117),Z4420,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R (R Z5398 u48 48) u90 90),Z1937,Z1937⟩,⟨Z2668,Z6021,Z2668,Z2668⟩,⟨Z3333,(R Z6805 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,Z6878,(R u1 Z12 1)⟩,⟨Z1135,Z4628,Z1135,Z1135⟩,⟨Z1976,Z5419,Z1976,Z1976⟩,⟨Z2697,Z6070,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z263 78),Z3603,(R Z7400 u80 80),(R u78 Z263 78)⟩,⟨Z1369,(R Z5093 u86 86),Z1369,Z1369⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5556,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u53 Z2808 53),(R Z6305 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3809,(R Z7566 u64 64),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1571,(R (R Z5201 u48 48) u90 90),Z1571,Z1571⟩,⟨Z2318,(R Z5796 u48 48),Z2318,Z2318⟩,⟨(R u57 Z2947 57),Z6450,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z945,Z4240,(R Z7753 u64 64),Z945⟩,⟨(R u103 Z1802 103),Z5311,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2503 u80 80),Z5867,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3183,Z6618,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3475,Z6992,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1174,(R Z4671 u48 48),Z1174,Z1174⟩,⟨(R u103 Z2027 103),Z5451,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2718,Z6181,Z2718,Z2718⟩⟩,⟨⟨Z334,Z3649,(R (R Z7443 u64 64) u80 80),Z334⟩,⟨Z1392,(R Z5112 u86 86),Z1392,Z1392⟩,⟨Z2215,Z5572,Z2215,Z2215⟩,⟨Z2878,(R Z6338 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z748 79),Z3860,Z7643,(R u79 Z748 79)⟩,⟨(R u79 Z1593 79),Z5227,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u106 Z2379 106),Z5813,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 Z3003 57),(R Z6492 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4309 u90 90),Z7783,(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z5334 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,Z5954,Z2581,Z2581⟩,⟨Z3258,(R Z6670 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3536,(R Z7190 u80 80),(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),Z4725,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2064 103),(R Z5490 u48 48),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2740 117),Z6222,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3733,(R Z7477 u80 80),(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R (R Z5165 u48 48) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,Z5675,Z2240,Z2240⟩,⟨Z2907,Z6369,Z2907,Z2907⟩⟩,⟨⟨Z811,Z3884,(R Z7681 u64 64),Z811⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5279,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2413,Z5832,Z2413,Z2413⟩,⟨(R u121 Z3041 121),Z6534,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z1015 68),Z4391,(R Z7845 u64 64),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5385 u90 90),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,Z5990,Z2639,Z2639⟩,⟨(R u96 Z3308 96),Z6767,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3575,(R Z7292 u64 64),(R u1 Z193 1)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z5071 u86 86),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5507,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2757 53),Z6261,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3783,(R Z7511 u64 64),(R u4 Z566 4)⟩,⟨Z1499,(R Z5181 u86 86),Z1499,Z1499⟩,⟨(R u106 Z2279 106),Z5694,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2930 121),Z6409,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z888,(R Z4181 u86 86),(R Z7722 u64 64),Z888⟩,⟨(R u106 Z1743 106),(R Z5295 u48 48),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u103 Z2444 103),(R Z5848 u48 48),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3102,(R Z6568 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z1079,(R Z4488 u48 48),Z1079,Z1079⟩,⟨Z1944,(R (R Z5402 u48 48) u90 90),Z1944,Z1944⟩,⟨Z2673,Z6033,Z2673,Z2673⟩,⟨Z3341,Z6824,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z6910,(R u1 Z16 1)⟩,⟨Z1151,Z4647,Z1151,Z1151⟩,⟨(R u103 Z2008 103),Z5425,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2703,Z6082,Z2703,Z2703⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3613,(R (R Z7422 u64 64) u80 80),(R (R Z303 u15 15) u39 39)⟩,⟨Z1375,(R Z5097 u86 86),Z1375,Z1375⟩,⟨Z2191,Z5560,Z2191,Z2191⟩,⟨(R u53 Z2821 53),(R Z6313 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3828,(R Z7577 u64 64),(R u78 Z687 78)⟩,⟨(R u96 Z1580 96),Z5210,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2342,(R Z5800 u48 48),Z2342,Z2342⟩,⟨(R u57 Z2953 57),Z6458,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z954,(R Z4256 u90 90),Z7757,Z954⟩,⟨Z1815,(R Z5319 u90 90),Z1815,Z1815⟩,⟨Z2507,Z5871,Z2507,Z2507⟩,⟨Z3208,(R Z6626 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R Z7000 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1179,Z4683,Z1179,Z1179⟩,⟨Z2042,Z5475,Z2042,Z2042⟩,⟨(R u53 Z2724 53),Z6189,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3690,(R Z7449 u80 80),(R u4 Z341 4)⟩,⟨Z1398,(R Z5132 u86 86),Z1398,Z1398⟩,⟨Z2221,Z5576,Z2221,Z2221⟩,⟨Z2891,(R (R Z6346 u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z3868,(R Z7651 u64 64),(R (R u79 Z752 79) u80 80)⟩,⟨(R u79 Z1599 79),Z5231,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u78 Z2384 78),(R Z5817 u48 48),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3013 57),Z6501,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z986 4),Z4336,Z7791,(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z5338 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2601,Z5966,Z2601,Z2601⟩,⟨Z3263,(R Z6685 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3543,(R Z7226 u64 64),(R u4 Z158 4)⟩,⟨(R u96 Z1217 96),Z4731,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2068,Z5494,Z2068,Z2068⟩,⟨(R u117 Z2744 117),(R Z6233 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z3739,(R (R Z7485 u64 64) u80 80),Z493⟩,⟨Z1452,(R Z5169 u86 86),Z1452,Z1452⟩,⟨Z2252,Z5679,Z2252,Z2252⟩,⟨Z2911,Z6378,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4125 u86 86) u90 90),(R Z7687 u64 64),(R u65 Z843 65)⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨(R u103 Z2429 103),Z5836,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3074 u64 64),Z6542,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u53 Z1027 53),Z4404,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),(R Z5389 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2659,Z5998,Z2659,Z2659⟩,⟨Z3317,(R Z6781 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3582,(R Z7331 u64 64),(R u65 Z208 65)⟩,⟨Z1310,(R (R Z5076 u86 86) u90 90),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z5525 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2761 53),Z6274,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3789,Z7518,(R (R Z620 u14 14) u15 15)⟩,⟨Z1509,(R Z5186 u86 86),Z1509,Z1509⟩,⟨(R Z2293 u76 76),Z5699,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u121 Z2934 121),Z6417,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4188 u86 86),(R Z7729 u64 64),(R (R Z914 u66 66) u90 90)⟩,⟨(R u106 Z1752 106),Z5299,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2481,(R Z5852 u48 48),Z2481,Z2481⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6581,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z1090,Z4504,Z1090,Z1090⟩,⟨Z1954,(R Z5406 u90 90),Z1954,Z1954⟩,⟨Z2678,(R Z6042 u80 80),Z2678,Z2678⟩,⟨Z3355,Z6833,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R Z6936 u80 80),(R u65 Z26 65)⟩,⟨Z1155,(R Z4655 u48 48),Z1155,Z1155⟩,⟨(R u103 Z2013 103),Z5429,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2707,(R Z6097 u64 64),Z2707,Z2707⟩⟩,⟨⟨Z310,Z3635,(R Z7426 u80 80),Z310⟩,⟨Z1381,(R Z5101 u86 86),Z1381,Z1381⟩,⟨Z2202,Z5564,Z2202,Z2202⟩,⟨(R u117 Z2836 117),(R Z6321 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z3833,Z7593,(R u78 (R u74 Z697 74) 78)⟩,⟨(R u96 Z1584 96),Z5216,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2347,Z5805,Z2347,Z2347⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6470,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z964,(R (R Z4288 u48 48) u90 90),(R Z7762 u64 64),Z964⟩,⟨(R u4 Z1827 4),(R Z5323 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5898,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3232 u64 64),Z6642,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,Z7023,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,Z4697,Z1186,Z1186⟩,⟨(R (R Z2055 u39 39) u48 48),Z5480,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2729 53),Z6201,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3719,(R (R Z7460 u64 64) u80 80),(R u4 Z351 4)⟩,⟨Z1410,(R Z5137 u86 86),Z1410,Z1410⟩,⟨Z2230,Z5580,Z2230,Z2230⟩,⟨Z2899,Z6353,Z2899,Z2899⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z3876,Z7660,(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1637 96),Z5249,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2388,(R Z5821 u48 48),Z2388,Z2388⟩,⟨(R u121 Z3027 121),Z6513,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z999 68),Z4363,Z7801,(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R (R Z5356 u48 48) u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,Z5974,Z2609,Z2609⟩,⟨(R u96 Z3299 96),(R Z6710 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3548,Z7244,(R u68 Z169 68)⟩,⟨(R Z1231 u86 86),(R Z5059 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2073,Z5498,Z2073,Z2073⟩,⟨(R u117 Z2749 117),Z6241,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3750,(R Z7500 u64 64),(R Z518 u15 15)⟩,⟨Z1471,(R (R Z5173 u48 48) u86 86),Z1471,Z1471⟩,⟨(R Z2266 u42 42),Z5686,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2918 57),Z6393,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4131 u86 86),(R Z7704 u64 64),(R u65 Z854 65)⟩,⟨Z1706,Z5287,Z1706,Z1706⟩,⟨(R u103 Z2435 103),(R Z5840 u48 48),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3093,Z6550,Z3093,Z3093⟩⟩,⟨⟨(R u53 Z1043 53),Z4415,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1929,(R Z5394 u90 90),Z1929,Z1929⟩,⟨Z2663,Z6009,Z2663,Z2663⟩,⟨Z3325,(R Z6789 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3587,Z7358,(R u65 Z218 65)⟩,⟨Z1341,(R (R Z5082 u86 86) u90 90),Z1341,Z1341⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5529,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 Z2781 117),Z6286,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3795,Z7525,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5190 u86 86),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2299,Z5703,Z2299,Z2299⟩,⟨(R u121 Z2938 121),Z6426,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z922,Z4200,Z7735,Z922⟩,⟨(R Z1787 u39 39),Z5303,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2486,Z5858,Z2486,Z2486⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6601,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z1098,Z4511,Z1098,Z1098⟩,⟨Z1965,(R Z5410 u90 90),Z1965,Z1965⟩,⟨Z2684,Z6050,Z2684,Z2684⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z6862 u64 64),(R u1 Z7 1)⟩,⟨Z1129,Z4615,Z1129,Z1129⟩,⟨Z1973,(R Z5415 u90 90),Z1973,Z1973⟩,⟨Z2694,Z6061,Z2694,Z2694⟩⟩,⟨⟨(R Z250 u14 14),Z3595,(R Z7394 u64 64),(R Z250 u14 14)⟩,⟨Z1363,(R (R Z5087 u86 86) u90 90),Z1363,Z1363⟩,⟨(R u106 (R u74 Z2177 74) 106),Z5553,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R Z2805 u86 86),(R Z6298 u80 80),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z639 79),Z3803,(R Z7556 u64 64),(R u79 Z639 79)⟩,⟨Z1564,(R Z5196 u90 90),Z1564,Z1564⟩,⟨Z2310,Z5792,Z2310,Z2310⟩,⟨(R u121 Z2944 121),Z6442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z941,Z4224,(R Z7747 u64 64),Z941⟩,⟨(R u103 Z1796 103),Z5308,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2497,Z5864,Z2497,Z2497⟩,⟨(R Z3180 u64 64),Z6613,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3470,Z6980,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1167,(R Z4667 u48 48),Z1167,Z1167⟩,⟨(R u103 Z2024 103),Z5448,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2715,(R Z6174 u80 80),Z2715,Z2715⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3644,(R Z7434 u80 80),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1389,(R Z5109 u86 86),Z1389,Z1389⟩,⟨Z2210,(R Z5569 u48 48),Z2210,Z2210⟩,⟨(R u117 Z2847 117),(R Z6333 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z745 79),Z3854,(R Z7632 u64 64),(R u79 Z745 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5221,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u106 Z2375 106),Z5810,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 Z3000 57),Z6485,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z970,(R Z4305 u90 90),(R Z7775 u64 64),Z970⟩,⟨(R u4 Z1836 4),(R Z5331 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z5946,Z2560,Z2560⟩,⟨Z3243,Z6654,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3530,(R Z7035 u64 64),(R u4 Z147 4)⟩,⟨(R Z1203 u32 32),Z4717,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2060 103),Z5487,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2737 117),Z6213,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3729,(R Z7472 u80 80),(R u68 Z367 68)⟩,⟨(R u96 Z1425 96),(R Z5162 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2237,Z5585,Z2237,Z2237⟩,⟨Z2904,Z6362,Z2904,Z2904⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z3881,(R Z7672 u64 64),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1647 96),Z5256,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5828,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u121 Z3038 121),(R Z6529 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z1010 68),Z4387,Z7821,(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5361 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2634,Z5985,Z2634,Z2634⟩,⟨(R u96 Z3305 96),(R Z6730 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3568,(R Z7264 u64 64),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),(R Z5067 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),Z5504,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2754 53),Z6253,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3778,Z7506,(R u4 Z555 4)⟩,⟨Z1496,(R Z5178 u86 86),Z1496,Z1496⟩,⟨(R u106 Z2271 106),(R Z5691 u48 48),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2927 57),Z6402,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z882,(R Z4168 u86 86),Z7718,Z882⟩,⟨(R Z1737 u42 42),(R Z5292 u48 48),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u103 Z2441 103),(R Z5845 u48 48),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3099,Z6562,Z3099,Z3099⟩⟩,⟨⟨(R u117 Z1069 117),Z4480,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,(R (R Z5399 u48 48) u90 90),Z1939,Z1939⟩,⟨Z2669,Z6022,Z2669,Z2669⟩,⟨Z3335,Z6806,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,(R Z6880 u64 64),(R u1 Z13 1)⟩,⟨Z1137,Z4640,Z1137,Z1137⟩,⟨(R u103 Z2004 103),Z5422,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2698,Z6074,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z269 78),Z3606,(R Z7401 u80 80),(R u78 Z269 78)⟩,⟨Z1370,(R Z5094 u86 86),Z1370,Z1370⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5557,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u53 Z2810 53),(R Z6306 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3823,Z7567,(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5205 u90 90),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2319,(R Z5797 u48 48),Z2319,Z2319⟩,⟨(R u57 Z2948 57),Z6453,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z947,Z4248,Z7754,Z947⟩,⟨(R u103 Z1803 103),Z5312,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2504 u80 80),Z5868,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3205,Z6621,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z6995,Z88⟩,⟨Z1176,(R Z4672 u48 48),Z1176,Z1176⟩,⟨(R u103 Z2028 103),Z5452,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2721 53),Z6182,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3651,(R Z7444 u80 80),(R u4 Z335 4)⟩,⟨Z1393,(R Z5113 u86 86),Z1393,Z1393⟩,⟨Z2216,Z5573,Z2216,Z2216⟩,⟨(R Z2880 u64 64),(R Z6341 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z3861,Z7646,(R u79 Z749 79)⟩,⟨(R u79 Z1595 79),(R Z5228 u48 48),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u106 Z2380 106),Z5814,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 Z3010 57),Z6493,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4311 u90 90),(R Z7786 u64 64),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z5335 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,Z5961,Z2582,Z2582⟩,⟨Z3259,Z6678,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3538,(R (R Z7201 u64 64) u80 80),(R u4 Z155 4)⟩,⟨(R u96 Z1213 96),Z4727,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2065 103),(R Z5491 u48 48),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2741 117),Z6225,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3735,(R (R Z7478 u64 64) u80 80),(R Z384 u80 80)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5166 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2241,Z5676,Z2241,Z2241⟩,⟨Z2908,Z6370,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z814 1),Z3885,Z7682,(R u1 Z814 1)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z5280,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z5833,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3052,Z6537,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1016 68),Z4392,(R Z7847 u64 64),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5386 u90 90),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2648,Z5993,Z2648,Z2648⟩,⟨(R u96 Z3309 96),Z6777,(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3577,(R (R Z7306 u64 64) u80 80),(R u65 Z202 65)⟩,⟨Z1290,(R Z5072 u86 86),Z1290,Z1290⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5508,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2758 53),Z6262,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z599,Z3784,Z7512,Z599⟩,⟨Z1500,(R Z5182 u86 86),Z1500,Z1500⟩,⟨(R u106 Z2280 106),Z5695,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2931 121),Z6410,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z894,(R Z4183 u86 86),(R Z7726 u64 64),Z894⟩,⟨(R u106 Z1746 106),(R Z5296 u48 48),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z5849 u48 48),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3103,Z6569,Z3103,Z3103⟩⟩,⟨⟨Z1081,Z4491,Z1081,Z1081⟩,⟨Z1945,(R Z5403 u90 90),Z1945,Z1945⟩,⟨Z2674,Z6034,Z2674,Z2674⟩,⟨Z3351,Z6827,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,(R Z6916 u64 64),(R u1 Z17 1)⟩,⟨Z1152,Z4648,Z1152,Z1152⟩,⟨(R u103 Z2009 103),Z5426,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2704,Z6086,Z2704,Z2704⟩⟩,⟨⟨(R Z304 u39 39),Z3620,(R Z7423 u80 80),(R Z304 u39 39)⟩,⟨Z1377,(R Z5098 u86 86),Z1377,Z1377⟩,⟨Z2194,Z5561,Z2194,Z2194⟩,⟨(R u117 Z2833 117),(R Z6314 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3829,Z7586,(R u78 Z688 78)⟩,⟨(R u96 Z1581 96),Z5213,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2344,(R Z5801 u48 48),Z2344,Z2344⟩,⟨(R u57 Z2955 57),Z6461,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z956,(R Z4259 u90 90),(R Z7758 u64 64),Z956⟩,⟨Z1818,(R (R Z5320 u48 48) u90 90),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5872,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3209,Z6630,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3496,(R Z7008 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1180,Z4689,Z1180,Z1180⟩,⟨Z2046,Z5476,Z2046,Z2046⟩,⟨(R u53 Z2725 53),Z6190,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3691,(R Z7450 u80 80),(R u4 Z345 4)⟩,⟨Z1403,(R Z5134 u86 86),Z1403,Z1403⟩,⟨Z2222,Z5577,Z2222,Z2222⟩,⟨Z2894,(R (R Z6348 u64 64) u80 80),Z2894,Z2894⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z3873,Z7653,(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1633 96),Z5232,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u106 Z2385 106),(R Z5818 u48 48),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u57 Z3014 57),Z6502,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z987 4),Z4340,(R Z7793 u64 64),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5339 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,(R Z5969 u80 80),Z2602,Z2602⟩,⟨(R u96 Z3294 96),(R Z6686 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3545,Z7227,(R u68 Z160 68)⟩,⟨Z1218,Z4732,Z1218,Z1218⟩,⟨Z2070,Z5495,Z2070,Z2070⟩,⟨(R u117 Z2745 117),(R Z6234 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3741,(R (R Z7487 u64 64) u80 80),(R Z514 u15 15)⟩,⟨Z1455,(R Z5170 u86 86),Z1455,Z1455⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5680 u48 48),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z2914 57),Z6381,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4127 u86 86) u90 90),Z7691,(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5284,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2431 79),Z5837,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3075 u64 64),Z6545,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u53 Z1032 53),Z4408,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R (R Z5390 u48 48) u90 90),Z1924,Z1924⟩,⟨Z2660,Z6001,Z2660,Z2660⟩,⟨Z3319,(R Z6783 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3583,Z7333,(R u65 Z212 65)⟩,⟨(R Z1311 u10 10),(R (R Z5079 u86 86) u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 Z2126 121),Z5526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2762 53),Z6277,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3792,Z7520,(R (R Z621 u14 14) u15 15)⟩,⟨Z1518,(R Z5187 u86 86),Z1518,Z1518⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨(R u121 Z2935 121),Z6418,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z4192 u90 90),(R Z7731 u64 64),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u106 Z1755 106),Z5300,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2482,Z5854,Z2482,Z2482⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6593,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z1093,Z4505,Z1093,Z1093⟩,⟨Z1961,(R Z5407 u90 90),Z1961,Z1961⟩,⟨Z2679,Z6045,Z2679,Z2679⟩,⟨Z3357,Z6835,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R Z6940 u80 80),(R u65 Z27 65)⟩,⟨Z1156,(R Z4656 u48 48),Z1156,Z1156⟩,⟨(R u103 Z2014 103),Z5430,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2709,(R Z6098 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u79 Z315 79),Z3637,(R Z7428 u80 80),(R u79 Z315 79)⟩,⟨Z1384,(R Z5103 u86 86),Z1384,Z1384⟩,⟨Z2204,Z5565,Z2204,Z2204⟩,⟨(R u117 Z2843 117),(R Z6322 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3835,(R Z7596 u64 64),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5217,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2348,Z5806,Z2348,Z2348⟩,⟨(R u121 Z2977 121),Z6473,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z966,(R Z4291 u90 90),Z7763,Z966⟩,⟨(R u4 Z1828 4),(R Z5324 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5906,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3233 u64 64),Z6645,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3503,(R Z7026 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1189,Z4700,Z1189,Z1189⟩,⟨(R Z2056 u48 48),(R Z5481 u48 48),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2731 53),Z6202,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3721,(R Z7462 u80 80),(R u4 Z352 4)⟩,⟨(R Z1415 u32 32),(R (R Z5158 u48 48) u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,Z5581,Z2233,Z2233⟩,⟨Z2900,Z6354,Z2900,Z2900⟩⟩,⟨⟨(R u79 Z757 79),Z3877,Z7661,(R u79 Z757 79)⟩,⟨(R u96 Z1639 96),Z5250,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u78 Z2389 78),(R Z5822 u48 48),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3028 121),Z6514,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z1002 68),Z4365,Z7806,(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),(R Z5357 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z5977,Z2610,Z2610⟩,⟨(R u96 Z3300 96),(R Z6716 u80 80),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3550,(R Z7247 u64 64),(R u68 Z170 68)⟩,⟨Z1235,(R Z5061 u86 86),Z1235,Z1235⟩,⟨Z2076,Z5500,Z2076,Z2076⟩,⟨(R u117 Z2750 117),Z6245,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3753,Z7501,(R u79 Z538 79)⟩,⟨Z1472,(R (R Z5174 u48 48) u86 86),Z1472,Z1472⟩,⟨(R Z2267 u48 48),(R Z5687 u48 48),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z2920 57),Z6394,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,(R Z4132 u86 86),Z7706,Z859⟩,⟨Z1712,Z5288,Z1712,Z1712⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z5841 u48 48),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3095,Z6554,Z3095,Z3095⟩⟩,⟨⟨(R u117 Z1062 117),Z4416,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z5395 u90 90),Z1931,Z1931⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3326,(R (R Z6792 u64 64) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3589,(R Z7361 u64 64),(R u65 Z219 65)⟩,⟨Z1346,(R (R Z5083 u86 86) u90 90),Z1346,Z1346⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5530,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2782 117),(R Z6289 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3797,Z7526,(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1530 96),(R Z5191 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2300,Z5704,Z2300,Z2300⟩,⟨(R u121 Z2939 121),Z6429,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z930,Z4208,Z7736,Z930⟩,⟨(R Z1788 u39 39),Z5304,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2488,Z5859,Z2488,Z2488⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6602,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z1099,Z4512,Z1099,Z1099⟩,⟨Z1966,(R Z5411 u90 90),Z1966,Z1966⟩,⟨Z2689,Z6053,Z2689,Z2689⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z6873 u64 64),(R u1 Z8 1)⟩,⟨Z1130,Z4620,Z1130,Z1130⟩,⟨Z1974,(R Z5416 u90 90),Z1974,Z1974⟩,⟨Z2695,Z6062,Z2695,Z2695⟩⟩,⟨⟨(R Z253 u14 14),Z3596,(R Z7397 u64 64),(R Z253 u14 14)⟩,⟨Z1364,(R Z5088 u86 86),Z1364,Z1364⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5554,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2806,(R Z6301 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z640 79),Z3805,(R Z7560 u64 64),(R u79 Z640 79)⟩,⟨Z1566,(R Z5199 u90 90),Z1566,Z1566⟩,⟨Z2313,Z5794,Z2313,Z2313⟩,⟨(R u121 Z2945 121),(R Z6446 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z943,(R Z4227 u48 48),Z7748,Z943⟩,⟨(R u103 Z1797 103),Z5309,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2501,Z5865,Z2501,Z2501⟩,⟨(R Z3181 u64 64),Z6614,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3471,(R Z6981 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1172,(R Z4668 u48 48),Z1172,Z1172⟩,⟨(R u103 Z2025 103),Z5449,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2716,Z6177,Z2716,Z2716⟩⟩,⟨⟨(R u103 Z323 103),Z3645,(R Z7435 u80 80),(R u103 Z323 103)⟩,⟨Z1390,(R Z5110 u86 86),Z1390,Z1390⟩,⟨Z2212,(R Z5570 u48 48),Z2212,Z2212⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6334 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u79 Z746 79),Z3858,Z7641,(R u79 Z746 79)⟩,⟨Z1590,Z5223,Z1590,Z1590⟩,⟨Z2376,Z5811,Z2376,Z2376⟩,⟨(R u57 Z3001 57),Z6486,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4307 u90 90),Z7778,(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z5332 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2576,(R Z5950 u64 64),Z2576,Z2576⟩,⟨Z3245,Z6658,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3531,(R Z7036 u64 64),(R u4 Z152 4)⟩,⟨Z1205,Z4719,Z1205,Z1205⟩,⟨(R u103 Z2061 103),(R Z5488 u48 48),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3730,(R (R Z7473 u64 64) u80 80),(R u68 Z372 68)⟩,⟨(R u96 Z1427 96),(R Z5163 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨Z2905,Z6365,Z2905,Z2905⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z3882,Z7676,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1650 96),Z5277,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u78 Z2394 78),Z5830,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 Z3039 121),(R Z6530 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z1012 68),Z4388,(R Z7832 u64 64),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),(R Z5362 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2635,Z5986,Z2635,Z2635⟩,⟨(R u96 Z3306 96),Z6762,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3570,(R Z7277 u64 64),(R u1 Z180 1)⟩,⟨(R u121 Z1276 121),(R Z5069 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5505,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2755 53),Z6254,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3780,Z7507,(R u4 Z563 4)⟩,⟨Z1497,(R Z5179 u86 86),Z1497,Z1497⟩,⟨Z2273,(R Z5692 u48 48),Z2273,Z2273⟩,⟨(R u57 Z2928 57),Z6405,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z885,(R Z4171 u86 86),Z7719,Z885⟩,⟨(R Z1738 u42 42),(R Z5293 u48 48),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z5846 u48 48),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3100,(R Z6565 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R Z1070 u86 86),Z4484,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1941,(R (R Z5400 u48 48) u90 90),Z1941,Z1941⟩,⟨Z2671,(R Z6025 u64 64),Z2671,Z2671⟩,⟨Z3337,(R Z6817 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R Z6883 u64 64),(R u1 Z14 1)⟩,⟨Z1146,Z4644,Z1146,Z1146⟩,⟨(R u103 Z2005 103),Z5423,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2700,Z6078,Z2700,Z2700⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z3608,(R Z7409 u80 80),(R (R Z277 u66 66) u86 86)⟩,⟨Z1372,(R (R Z5095 u48 48) u86 86),Z1372,Z1372⟩,⟨(R u106 Z2183 106),Z5558,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u53 Z2817 53),(R Z6309 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3826,Z7575,(R u78 (R u74 Z685 74) 78)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5206 u90 90),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2320,(R Z5798 u48 48),Z2320,Z2320⟩,⟨(R u57 Z2950 57),Z6454,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z948,Z4251,Z7755,Z948⟩,⟨Z1805,(R Z5313 u90 90),Z1805,Z1805⟩,⟨(R Z2505 u80 80),Z5869,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3206,Z6622,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3489,Z6997,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,Z4675,Z1177,Z1177⟩,⟨(R u103 Z2029 103),Z5453,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2722 53),Z6185,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3675,(R Z7445 u80 80),(R u4 Z339 4)⟩,⟨Z1394,(R Z5114 u86 86),Z1394,Z1394⟩,⟨Z2219,Z5574,Z2219,Z2219⟩,⟨(R Z2881 u64 64),(R Z6342 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z750 79),Z3862,Z7647,(R u79 Z750 79)⟩,⟨(R u79 Z1596 79),Z5229,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5815,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u57 Z3011 57),Z6494,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4312 u90 90),Z7787,(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),(R Z5336 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z5962,Z2585,Z2585⟩,⟨Z3260,Z6681,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3539,Z7213,(R u4 Z156 4)⟩,⟨Z1215,Z4728,Z1215,Z1215⟩,⟨(R u103 Z2066 103),(R Z5492 u48 48),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2742 117),Z6226,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3737,(R (R Z7482 u64 64) u80 80),(R u1 Z398 1)⟩,⟨Z1447,(R Z5167 u86 86),Z1447,Z1447⟩,⟨Z2242,Z5677,Z2242,Z2242⟩,⟨Z2909,Z6373,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z823 1),Z3886,(R Z7684 u64 64),(R u1 Z823 1)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5281,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),Z5834,(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3072,Z6538,Z3072,Z3072⟩⟩,⟨⟨Z1018,(R Z4395 u48 48),(R Z7850 u64 64),Z1018⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5387 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2649,Z5994,Z2649,Z2649⟩,⟨(R u96 Z3310 96),(R Z6778 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3579,Z7308,(R u65 Z206 65)⟩,⟨Z1299,(R (R Z5073 u86 86) u90 90),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5523,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2759 53),Z6270,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z618,Z3786,Z7513,Z618⟩,⟨Z1505,(R Z5183 u86 86),Z1505,Z1505⟩,⟨(R u106 Z2282 106),Z5697,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2932 121),Z6413,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z4185 u86 86),Z7727,(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨(R u106 Z1749 106),(R Z5297 u48 48),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u79 Z2446 79),(R Z5850 u48 48),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3104,Z6570,Z3104,Z3104⟩⟩,⟨⟨Z1087,Z4492,Z1087,Z1087⟩,⟨Z1948,(R Z5404 u90 90),Z1948,Z1948⟩,⟨Z2675,Z6037,Z2675,Z2675⟩,⟨Z3352,(R Z6828 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R Z6931 u64 64),(R u1 Z18 1)⟩,⟨Z1153,(R Z4651 u48 48),Z1153,Z1153⟩,⟨(R u103 Z2010 103),Z5427,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2705,Z6093,Z2705,Z2705⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3632,(R Z7424 u80 80),(R (R Z306 u15 15) u39 39)⟩,⟨Z1378,(R Z5099 u86 86),Z1378,Z1378⟩,⟨Z2196,Z5562,Z2196,Z2196⟩,⟨(R u117 Z2834 117),(R Z6317 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z3830,(R Z7587 u64 64),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5214,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2345,Z5802,Z2345,Z2345⟩,⟨(R u121 Z2973 121),Z6462,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z958,(R (R Z4285 u48 48) u90 90),Z7759,Z958⟩,⟨(R u4 Z1822 4),(R Z5321 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5874,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3211,Z6634,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,(R Z7015 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,Z4691,Z1181,Z1181⟩,⟨(R (R Z2052 u39 39) u48 48),Z5478,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2726 53),Z6193,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3692,(R Z7451 u80 80),(R u4 Z346 4)⟩,⟨Z1404,(R Z5135 u86 86),Z1404,Z1404⟩,⟨Z2224,Z5578,Z2224,Z2224⟩,⟨Z2895,Z6349,Z2895,Z2895⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z3874,Z7658,(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1634 96),Z5233,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u106 Z2386 106),(R Z5819 u48 48),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u57 Z3015 57),Z6505,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4344 u48 48),(R Z7796 u64 64),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5354 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R Z5970 u80 80),Z2607,Z2607⟩,⟨Z3295,Z6694,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,Z7229,(R u68 Z162 68)⟩,⟨(R u96 Z1226 96),(R (R Z5057 u86 86) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2071,Z5496,Z2071,Z2071⟩,⟨(R u117 Z2747 117),Z6237,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3743,(R (R Z7488 u64 64) u80 80),(R Z515 u15 15)⟩,⟨Z1469,(R Z5171 u86 86),Z1469,Z1469⟩,⟨(R (R Z2264 u42 42) u48 48),Z5683,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2916 57),Z6382,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4128 u86 86) u90 90),Z7693,(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5285 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2432 103),(R Z5838 u48 48),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3087,Z6546,Z3087,Z3087⟩⟩,⟨⟨(R u53 Z1038 53),Z4412,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1925,(R Z5392 u90 90),Z1925,Z1925⟩,⟨Z2661,Z6002,Z2661,Z2661⟩,⟨Z3321,(R Z6785 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3585,(R Z7342 u64 64),(R u65 Z213 65)⟩,⟨(R Z1312 u10 10),(R (R Z5080 u86 86) u90 90),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u106 Z2164 106),Z5527,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2763 53),Z6278,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3793,(R Z7521 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5188 u86 86),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2296,Z5701,Z2296,Z2296⟩,⟨(R u121 Z2936 121),Z6421,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z4196,(R Z7732 u64 64),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R Z1761 u66 66),Z5301,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2483,Z5855,Z2483,Z2483⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6594,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z1094,Z4508,Z1094,Z1094⟩,⟨Z1962,(R Z5408 u90 90),Z1962,Z1962⟩,⟨Z2680,Z6046,Z2680,Z2680⟩,⟨Z3359,(R Z6838 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3446,(R (R Z6945 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z1160,(R Z4659 u48 48),Z1160,Z1160⟩,⟨(R u103 Z2018 103),Z5445,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2710,(R Z6100 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3639,(R Z7430 u80 80),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1386,(R Z5106 u86 86),Z1386,Z1386⟩,⟨Z2207,(R Z5566 u48 48),Z2207,Z2207⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6326 u80 80),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3837,(R Z7604 u64 64),(R u79 Z742 79)⟩,⟨(R u96 Z1586 96),Z5218,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2356,Z5807,Z2356,Z2356⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6474,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z967,(R Z4295 u90 90),(R Z7765 u64 64),Z967⟩,⟨(R u4 Z1831 4),(R Z5325 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5914,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3234 u64 64),Z6646,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3505,(R Z7030 u64 64),(R u4 Z144 4)⟩,⟨Z1192,Z4705,Z1192,Z1192⟩,⟨(R u103 Z2057 103),Z5482,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2732 53),Z6205,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R Z7464 u80 80),(R u4 Z353 4)⟩,⟨Z1418,(R Z5159 u86 86),Z1418,Z1418⟩,⟨Z2234,Z5582,Z2234,Z2234⟩,⟨Z2901,Z6357,Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3878,Z7665,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1641 96),(R Z5251 u48 48),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u78 Z2390 78),Z5824,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 Z3029 121),Z6518,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z1004 68),Z4367,(R Z7807 u64 64),(R u68 Z1004 68)⟩,⟨Z1865,(R Z5358 u90 90),Z1865,Z1865⟩,⟨Z2611,Z5978,Z2611,Z2611⟩,⟨Z3301,Z6719,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3563,Z7253,(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R Z5064 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2082,Z5501,Z2082,Z2082⟩,⟨(R u117 Z2751 117),Z6246,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),Z3756,Z7502,(R (R Z543 u73 73) u76 76)⟩,⟨Z1473,(R (R Z5175 u48 48) u86 86),Z1473,Z1473⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5688 u48 48),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z2921 57),(R Z6398 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z864,(R Z4144 u86 86),Z7708,Z864⟩,⟨(R Z1734 u42 42),Z5289,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u79 Z2437 79),(R Z5842 u48 48),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3096,Z6557,Z3096,Z3096⟩⟩,⟨⟨(R u117 Z1064 117),Z4417,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1933,(R Z5396 u90 90),Z1933,Z1933⟩,⟨Z2666,Z6014,Z2666,Z2666⟩,⟨Z3327,Z6798,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z225,Z3591,Z7366,Z225⟩,⟨Z1347,(R (R Z5084 u86 86) u90 90),Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z5531,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2784 117),(R Z6293 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3799,Z7527,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u78 Z1536 78),(R Z5192 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2302,Z5705,Z2302,Z2302⟩,⟨(R u121 Z2941 121),Z6430,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z935,Z4217,Z7737,Z935⟩,⟨Z1789,Z5305,Z1789,Z1789⟩,⟨Z2491,Z5860,Z2491,Z2491⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6606,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z1100,(R Z4596 u48 48),Z1100,Z1100⟩,⟨Z1968,(R Z5412 u90 90),Z1968,Z1968⟩,⟨Z2690,Z6054,Z2690,Z2690⟩,⟨Z3378,Z6844,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38830 ok38830)
