import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s31389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 8560280132286187012132) (lf 90117)) (node (lf 127005875298467) (lf 131948912230407) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117047) (lf 1144019866924793920) (lf 140200686117047) (lf 140200686117047)) (node (lf 16175145129) (lf 7010501415318493364236) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476770955) (lf 105562176487429) (lf 8191237177614407335996) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 7527136367765052981292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736542807803314182) (lf 1022424876948422668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454063665) (lf 6493992582353198022670) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 837768490630152197) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 131948912230446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1974481) (lf 1022431474957811738) (lf 1974481) (lf 1974481)) (node (lf 1908921) (lf 6493947550754970746902) (lf 1908921) (lf 1908921))) (node (node (lf 4228128783) (lf 918839882200645637) (lf 4228128783) (lf 4228128783)) (node (lf 864792845495992488) (lf 8855355989767643299894) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967087313) (lf 1022424879901212728) (lf 14967087313) (lf 14967087313)) (node (lf 3211559) (lf 8117450182627737239578) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3408231) (lf 8560145025396877279270) (lf 1204363)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 35738222010401) (lf 1035940071327055948) (lf 35738222010401) (lf 35738222010401)) (node (lf 1941707) (lf 7231952416195958210572) (lf 1941707) (lf 1941707))) (node (node (lf 11611021453) (lf 837764097751072812) (lf 8191345275000580702288) (lf 11611021453)) (node (lf 26941189365801) (lf 1026915279752052780) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698520779) (lf 1022413881966198798) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 8117423154432903200782) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 1035926877187244037) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 7527109350565335220276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1022431475360464928) (lf 51132995510293) (lf 51132995510293)) (node (lf 1148555360443547838) (lf 6936714444521079078934) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1297071879269580816) (lf 1080969472611582016) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9224227824150619963546) (lf 7527136375461634375738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892579) (lf 1130524465366270012) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 8560081971703559094304) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3482023) (lf 8117423173124600873008) (lf 122887)) (node (lf 3154468899) (lf 819749693805674540) (lf 3154468899) (lf 3154468899)) (node (lf 106115288670369) (lf 1144034160575987796) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584194605) (lf 7010429358823966933006) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 981883680853491758) (lf 132504104607889) (lf 132504104607889)) (node (lf 100344827939109294114947140) (lf 1022424877485293588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056371) (lf 6936696429023057936404) (lf 2056371) (lf 2056371))) (node (node (lf 10805797005) (lf 981884780365135877) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730988573316399126) (lf 8855355988668131672116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955625001034) (lf 1022438072698765348) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 7010609507207108591638) (lf 3211529) (lf 3211529))) (node (node (lf 55528894275619) (lf 1080976068271767557) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953559227) (lf 1026922976333430842) (lf 12953559227) (lf 12953559227)) (node (lf 9003056068993060733092) (lf 1022438074846249028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 7305793446681575456800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 8117423177522647384120) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 9371756731943835041836) (lf 33538393350157) (lf 33538393350157)) (node (lf 55531042021443) (lf 9372026978707803340900) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584210991) (lf 6936669404126758780942) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 112159246352430) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 918839882200645678) (lf 12148170899) (lf 12148170899)) (node (lf 14966988943) (lf 1022424877619511318) (lf 14966988943) (lf 14966988943)) (node (lf 8523800679) (lf 7010591491709087449108) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832279693) (lf 102260219002885) (lf 14832279693) (lf 14832279693)) (node (lf 9076653868811560468630) (lf 9372026952319524274228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 846773493613166640) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 8560280124589605617686) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 131948912214021) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956087) (lf 9372026955618059157562) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 8191147092427720228900) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 8117360117232259432486) (lf 548875)) (node (lf 1035927981128999046) (lf 1026940568519524357) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1144019871287689398) (lf 8486529200181396406336) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 893003) (lf 8191093036038052151308) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 119855827861509) (lf 8117450202418946539582) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8855301941074556616748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 1022438071088152588) (lf 4899528773) (lf 4899528773)) (node (lf 132507057856689) (lf 7010555459613533536270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 864790093427638324) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 1144034160575987758) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 1022408385615937568) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056379) (lf 7674539171474529533974) (lf 2056379) (lf 2056379))) (node (node (lf 4228079639) (lf 105562042433600) (lf 4228079639) (lf 4228079639)) (node (lf 34638576115739) (lf 1144014369366638646) (lf 34638576115739) (lf 34638576115739)) (node (lf 14966988961) (lf 855787289937690684) (lf 14966988961) (lf 14966988961)) (node (lf 3375405) (lf 6125057710773940551712) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8560280133385698639910) (lf 1597587)) (node (lf 15637749927) (lf 1144039658134208517) (lf 15637749927) (lf 15637749927)) (node (lf 4362575905) (lf 9371927886321861476428) (lf 4362575905) (lf 4362575905)) (node (lf 1958091) (lf 7674692288364302270476) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 918828887084204037) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 8412697176895033917484) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663115) (lf 1022421578547707918) (lf 1663115) (lf 1663115)) (node (lf 13651122103079349665842) (lf 8560226076996030562318) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6107127827) (lf 1080962875676033076) (lf 6107127827) (lf 6107127827)) (node (lf 9002857885867424645268) (lf 8412553066105004310580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 999887084851019808) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040449) (lf 7231871356900223533078) (lf 1040449) (lf 1040449))) (node (node (lf 12953329809) (lf 1144019866924613639) (lf 12953329809) (lf 12953329809)) (node (lf 35738222026805) (lf 8412580091001303466042) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930430971973) (lf 1044959920737026108) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 8117396142730743578656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3473779) (lf 8560172052492199690288) (lf 1171591)) (node (lf 3959775243) (lf 981879282806931500) (lf 3959775243) (lf 3959775243)) (node (lf 869299194036617376) (lf 1080983764853276758) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 893005) (lf 6124994650483552600078) (lf 893005) (lf 893005))) (node (node (lf 11879456911) (lf 1144008872278605868) (lf 11879456911) (lf 11879456911)) (node (lf 1080969475564863632) (lf 100061195714606) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121509793800333) (lf 1022438071625023508) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 6125057704176870785044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845205) (lf 1080963973643681797) (lf 12684845205) (lf 12684845205)) (node (lf 105015777091735) (lf 1026919677798547508) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 1022418281623388198) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 7231979443291280621590) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1144026464464650316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 1026922976333447226) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616103) (lf 1022431477910601798) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 8117504229121800667168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3408255) (lf 8117450199120411656248) (lf 1187973)) (node (lf 90673421184014633310388236) (lf 8043600165833586163756) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926090784102505085681668) (lf 1022398488668962828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194343) (lf 8117261024846317568014) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 8926183470) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1144019866924613678) (lf 12550824099) (lf 12550824099)) (node (lf 999913480043151502) (lf 990874388038123542) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986798647) (lf 7010609506107596963860) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889287708812) (lf 981886979388424197) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11511025036863824265240) (lf 8855274924974350483510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 1022424879364341808) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 8412526040113556504708) (lf 139646903238740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576148527) (lf 8486421113790339317824) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273498665) (lf 8117234002149041668108) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260753) (lf 8117396144929766834212) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8117396146029278461990) (lf 1138821)) (node (lf 3288670247) (lf 1035947770123173978) (lf 3288670247) (lf 3288670247)) (node (lf 1581121) (lf 9372026958916594040896) (lf 1581121) (lf 1581121)) (node (lf 909355) (lf 8117315066942334484492) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 139647037456389) (lf 8191345265104976052286) (lf 1155085)) (node (lf 61027123601455) (lf 8412634126500250615852) (lf 61027123601455) (lf 61027123601455)) (node (lf 7047028805) (lf 1022398488803180558) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587504) (lf 8191183109130111352846) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84023517546404981246148614) (lf 98961684070405) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1080990361923141678) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 1130504672277626912) (lf 6107603027) (lf 6107603027)) (node (lf 1711431637323710524) (lf 6789122477532624715798) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375858203) (lf 981890277923356677) (lf 6375858203) (lf 6375858203)) (node (lf 11584834534455803985946) (lf 1144014369366655030) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1712289) (lf 1022424880169648188) (lf 1712289) (lf 1712289)) (node (lf 3522861) (lf 8560027928508030550048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3342697) (lf 8117396151526836600880) (lf 106501)) (node (lf 12416589993) (lf 1080990363332509798) (lf 12416589993) (lf 12416589993)) (node (lf 4362477601) (lf 8855473095452583051340) (lf 4362477601) (lf 4362477601)) (node (lf 2056395) (lf 8191237151226128269324) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 94566926155820) (lf 1140973581) (lf 1140973581)) (node (lf 91882494649641645491159056) (lf 8855464070661142249516) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 44535388921925) (lf 1022438071222370318) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 6124994653782087483412) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 837769595174993974) (lf 50031738707979) (lf 50031738707979)) (node (lf 65425170178103) (lf 864790090139303988) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232641372183) (lf 1022408385884373028) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7674638250666331865110) (lf 3195139) (lf 3195139))) (node (node (lf 87650737709102135901454371) (lf 112159112216652) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094124085) (lf 918836584202731578) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280612) (lf 1022431477373730878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 7674692299359418548256) (lf 3178809) (lf 3178809)))) (node (node (node (lf 204807) (lf 3449251) (lf 8560289146082511536176) (lf 204807)) (node (lf 12550758563) (lf 1144008871808188460) (lf 12550758563) (lf 12550758563)) (node (lf 13356277955) (lf 1144039658134208598) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 7010438366023221690382) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 100064618266670) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 864793387331960878) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 1022407285433204758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958517) (lf 8117306064141126238228) (lf 958517) (lf 958517))) (node (node (lf 14832607387) (lf 1144014369366392837) (lf 14832607387) (lf 14832607387)) (node (lf 100617327796375) (lf 1080962874132316212) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1022421580158320678) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 8560145016600784257046) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 119852807913477) (lf 99517145063587) (lf 99517145063587)) (node (lf 864795044787683500) (lf 8412697184591615311930) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 108203214782563847118798918) (lf 1130525566220091472) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 6494001601647080685604) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 3539327) (lf 8560280143281303289912) (lf 1138699)) (node (lf 97318390292645) (lf 7084387488397454164012) (lf 97318390292645) (lf 97318390292645)) (node (lf 112163408068740) (lf 1130491476795719692) (lf 112163408068740) (lf 112163408068740)) (node (lf 1958119) (lf 6789122473134578204686) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 126452763508782) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 1035940071326973998) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770662473870) (lf 1022405086678351898) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2023607) (lf 7674701299961603538964) (lf 2023607) (lf 2023607))) (node (node (lf 990895282853150860) (lf 1035930177937129530) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 101717107974313) (lf 864791189785149494) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376087639) (lf 1022438073504071728) (lf 6376087639) (lf 6376087639)) (node (lf 3424547) (lf 8191075029336124031002) (lf 3424547) (lf 3424547))) (node (node (lf 56628003266595) (lf 125351037157381) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216705583) (lf 981890277923520576) (lf 69823216705583) (lf 69823216705583)) (node (lf 13282160193960348811304) (lf 8117243009348296425484) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391829) (lf 8117414159328276348964) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 8560136018197622521894) (lf 1138823)) (node (lf 3825541157) (lf 1144034160575987717) (lf 3825541157) (lf 3825541157)) (node (lf 35738356162593) (lf 1080976068271833164) (lf 35738356162593) (lf 35738356162593)) (node (lf 13355938164704931299370) (lf 7674638245168773726220) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9887797121270329483268) (lf 810742499986800684) (lf 8191291225207982391364) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 1026915279752036396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107521091) (lf 1022405085873045518) (lf 6107521091) (lf 6107521091)) (node (lf 1085497268139327664) (lf 8117414147233648443406) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 100065692762246) (lf 981883680853491717) (lf 100065692762246) (lf 100065692762246)) (node (lf 134702591025317) (lf 7527091336166825705524) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569923) (lf 1022421579755667488) (lf 14698569923) (lf 14698569923)) (node (lf 14093884494345342271550) (lf 7674566193072293806102) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6375858191) (lf 1026926277217255488) (lf 6375858191) (lf 6375858191)) (node (lf 105015911276699) (lf 8855464076158700388406) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 936852083230507068) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 6789194540624220913696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3457387) (lf 7231970450385677025328) (lf 1155205)) (node (lf 1400875) (lf 1144046255204073477) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 131948912230484) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941613) (lf 8560280119092047478796) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 981879285692973100) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 864790088797028398) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132727140421) (lf 1022418280415428628) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635))) (node (node (lf 14698111115) (lf 918834388467810358) (lf 14698111115) (lf 14698111115)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1022420480512458788) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 7674674279463350894614) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 1026932874152804428) (lf 12013854883) (lf 12013854883)) (node (lf 4362575917) (lf 8486421110491804434490) (lf 4362575917) (lf 4362575917)) (node (lf 128108474179749) (lf 1130525565012131902) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 7231979448788838760480) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3391869) (lf 8117414170323392626744) (lf 598033)) (node (lf 24741897609229) (lf 810742496564248620) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 8117243010447808053262) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252850316) (lf 105562042269742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 1026922976333217838) (lf 3959873587) (lf 3959873587)) (node (lf 14966989003) (lf 846759199962005526) (lf 14966989003) (lf 14966989003)) (node (lf 2007269) (lf 6789194534027151147028) (lf 2007269) (lf 2007269))) (node (node (lf 12684894349) (lf 864793391962521658) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651925158) (lf 8486529193584326639668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1022438072832983078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 8117459187627968741398) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436579) (lf 125353251864660) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592315) (lf 8486529196882861523002) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 1044959922884509788) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7231871364596804927524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033271307) (lf 94567060045829) (lf 8191210156016643063868) (lf 5033271307)) (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 1630279) (lf 1022418279878557708) (lf 1630279) (lf 1630279)) (node (lf 62129856913489) (lf 7674566188674247294990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 139646432821253) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 119852807913518) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513271052884049936) (lf 846761398985261082) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023657) (lf 8117504222524730900500) (lf 2023657) (lf 2023657))) (node (node (lf 6375612443) (lf 1144016568389681157) (lf 6375612443) (lf 6375612443)) (node (lf 106115288703145) (lf 9371810780636921724982) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587355) (lf 1022420481854636088) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 8191201130125690634266) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 126452763508822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341879) (lf 981890277923536960) (lf 8523341879) (lf 8523341879)) (node (lf 132506789404841) (lf 7674566187574735667212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359063) (lf 7674701308757696561188) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 6789194543922755797030) (lf 155655)) (node (lf 819747502366670982) (lf 131950455947350) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 140200551866551) (lf 8412697187890150195264) (lf 140200551866551) (lf 140200551866551)) (node (lf 1080992019110461608) (lf 7231862344203410636812) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 105562042269703) (lf 8117504244514963456060) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 864785692092792876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504451858438) (lf 1130511268005314572) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7583965233) (lf 6936714440123032567822) (lf 7583965233) (lf 7583965233))) (node (node (lf 10182981044251920580612) (lf 837768495663366196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 139646433148974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712273) (lf 1130517866014703642) (lf 1712273) (lf 1712273)) (node (lf 135256306679992) (lf 6936669408524805292054) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6375612431) (lf 918839886025949248) (lf 6375612431) (lf 6375612431)) (node (lf 1531963) (lf 9371864823832450269238) (lf 1531963) (lf 1531963)) (node (lf 14967087265) (lf 1022438074040942648) (lf 14967087265) (lf 14967087265)) (node (lf 3227943) (lf 8117504225823265783834) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3424615) (lf 8117450189224807006246) (lf 1335435)) (node (lf 11342766245) (lf 1080989262411497477) (lf 11342766245) (lf 11342766245)) (node (lf 4362575929) (lf 1080976068271849548) (lf 4362575929) (lf 4362575929)) (node (lf 1941675) (lf 7674674273965792755724) (lf 1941675) (lf 1941675))) (node (node (lf 13758505101) (lf 864785690750451717) (lf 8560280156475442823248) (lf 13758505101)) (node (lf 35737416622125) (lf 1035922479141011500) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 1130504671069667342) (lf 13758980235) (lf 13758980235)) (node (lf 974899) (lf 8191210130727875624974) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 837768492375031860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879364) (lf 1130517866417356832) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1148555359906676926) (lf 7010501420816051503126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12953329809) (lf 1080969472745799744) (lf 12953329809) (lf 12953329809)) (node (lf 9224218816401005428890) (lf 864793388674187322) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 999902478013808700) (lf 1859779) (lf 1859779)) (node (lf 3473717) (lf 6936804522011184791584) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3359091) (lf 8191210149419573297200) (lf 188423)) (node (lf 3959808043) (lf 864785690750468140) (lf 3959808043) (lf 3959808043)) (node (lf 869299194305118384) (lf 1144039658134208596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 893029) (lf 8191020979543525720078) (lf 893029) (lf 893029))) (node (node (lf 5436219409) (lf 1080958476085460997) (lf 5436219409) (lf 5436219409)) (node (lf 864788446778294416) (lf 1035926877187244078) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100344827939109294114947084) (lf 1130511268542185492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 12684894363) (lf 1026920777309929477) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091763) (lf 9371864822732938641460) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625000986) (lf 1022439172210409508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 7674692293861860409366) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 1080976069681348684) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665325) (lf 1035930175722389562) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 1022439174357893188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7674728328156437577760) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1106053) (lf 3539325) (lf 8191210153817619808312) (lf 1106053)) (node (lf 33538124849165) (lf 6863008545114027376684) (lf 33538124849165) (lf 33538124849165)) (node (lf 55530505183301) (lf 9372026979807314968678) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735143) (lf 7010456380421731205134) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812127763) (lf 5637521413) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 105558753935406) (lf 12550856883) (lf 12550856883)) (node (lf 14966907023) (lf 1022425977131155478) (lf 14966907023) (lf 14966907023)) (node (lf 8523800663) (lf 7674674278363839266836) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607381) (lf 102263507550266) (lf 14832607381) (lf 14832607381)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1022420481317765168) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 6493974574551758274586) (lf 3522847) (lf 3522847))) (node (node (lf 6641602578041397330052) (lf 131950321729620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 918839882737614912) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 6936615359831718608908) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 6936804524210208047140) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 8560081975002093977638) (lf 286739)) (node (lf 1035927981061849222) (lf 1026940570734198874) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 139650863194298) (lf 8855464081656258527296) (lf 139650863194298) (lf 139650863194298)) (node (lf 892971) (lf 6936723446222775697420) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 126452897726469) (lf 8191237178713918963774) (lf 11476885643)) (node (lf 26941189349415) (lf 9371810775139363586092) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436416071) (lf 1022439170599796748) (lf 5436416071) (lf 5436416071)) (node (lf 132507057660081) (lf 7674638246268285353998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 864790093561856052) (lf 5838675991) (lf 5838675991)) (node (lf 101716973740181) (lf 1035953265466703918) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 1022413883174158368) (lf 16174948497) (lf 16174948497)) (node (lf 958557) (lf 8117261029244364079126) (lf 958557) (lf 958557))) (node (node (lf 6375563287) (lf 105562176651328) (lf 6375563287) (lf 6375563287)) (node (lf 34638576050203) (lf 1026920777310191670) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810641) (lf 1022421581634715708) (lf 1810641) (lf 1810641)) (node (lf 3391789) (lf 6789140497428692369440) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3211625) (lf 6936804530807277813808) (lf 1597603)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 35737953509409) (lf 8486529206778466173004) (lf 35737953509409) (lf 35737953509409)) (node (lf 1958059) (lf 8191201122429109239820) (lf 1958059) (lf 1958059))) (node (node (lf 3154255887) (lf 918828890909671468) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446957) (lf 8855419034664868462636) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698504387) (lf 1022424877082640398) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 8191345238716696985614) (lf 2023669) (lf 2023669))) (node (node (lf 6107127819) (lf 1144013269854748677) (lf 6107127819) (lf 6107127819)) (node (lf 1499191) (lf 8855274923874838855732) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1022439171941974048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 925761) (lf 7674593214670058078230) (lf 925761) (lf 925761))) (node (node (lf 1335331) (lf 1144019867529101376) (lf 1335331) (lf 1335331)) (node (lf 35738222026797) (lf 8486367067296275890234) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930430971941) (lf 1130531062436134972) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 8191183119025716002848) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3506547) (lf 8117504237917893689392) (lf 1237127)) (node (lf 11611234467) (lf 1026915279751725100) (lf 11611234467) (lf 11611234467)) (node (lf 869298094524989600) (lf 1144034160575987798) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 892973) (lf 6493929531958414721038) (lf 892973) (lf 892973))) (node (node (lf 14026940559) (lf 1144008872412823596) (lf 14026940559) (lf 14026940559)) (node (lf 1080969475564830864) (lf 1026920777309929518) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8707854109071898132676) (lf 1044959918052671508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 6936714443421567451156) (lf 2007157) (lf 2007157))) (node (node (lf 14832328853) (lf 1080963975053443126) (lf 14832328853) (lf 14832328853)) (node (lf 135802505339063) (lf 1080962874132299828) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 846767996055027750) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 7674701301061115166742) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 1144026463994478599) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 1035930175722405946) (lf 12953559221) (lf 12953559221)) (node (lf 65427989127239) (lf 1022438074980466758) (lf 65427989127239) (lf 65427989127239)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3441023) (lf 8117504242315940200504) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 8412535047308448284716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 1022399588180606988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114734831) (lf 8191048001141289992206) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 9060401198) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 112155823800366) (lf 12550824083) (lf 12550824083)) (node (lf 1071971074081079438) (lf 1022438071759241238) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986667575) (lf 7674692292762348781588) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282853200020) (lf 1026922978548154426) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11511056563710617518104) (lf 9371783759039157452854) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810637) (lf 1022431476434206768) (lf 1810637) (lf 1810637)) (node (lf 3293473) (lf 7231844337501482516506) (lf 3293473) (lf 3293473))) (node (node (lf 8412526040113757855876) (lf 139646433132551) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341815) (lf 8855355995265201438784) (lf 4228341815) (lf 4228341815)) (node (lf 62129454227529) (lf 6124994649384040972300) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293521) (lf 7010609514903689986084) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 8560118003799113007142) (lf 1204357)) (node (lf 3825541159) (lf 1080983764853276677) (lf 3825541159) (lf 3825541159)) (node (lf 35738356228145) (lf 112155958083660) (lf 35738356228145) (lf 35738356228145)) (node (lf 811083) (lf 6936768482219049484300) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 139646903238663) (lf 7674737355146901635140) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 9371864818334892130348) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047094345) (lf 1130484879860072462) (lf 7047094345) (lf 7047094345)) (node (lf 8892402629997261095088) (lf 8560117990604973473806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100065692762246) (lf 98964972666932) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916265447573) (lf 1144040757645852718) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 846764697520144416) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 6936696430122569564182) (lf 2089087) (lf 2089087))) (node (node (lf 4228046863) (lf 981890280809250880) (lf 4228046863) (lf 4228046863)) (node (lf 11584825526706189451290) (lf 8412697182392592056374) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122060556337312) (lf 891816086956720188) (lf 122060556337312) (lf 122060556337312)) (node (lf 3359023) (lf 6789149504627947126816) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3359083) (lf 8191183127821809025072) (lf 172037)) (node (lf 15637815465) (lf 1144040757645852677) (lf 15637815465) (lf 15637815465)) (node (lf 106115691421881) (lf 9371981929517390020684) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056363) (lf 8191291194421656813580) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 94566926172204) (lf 2214731791) (lf 2214731791)) (node (lf 91882494649641645356941328) (lf 9371972904725949218860) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 51132458688581) (lf 1022399588717477908) (lf 51132458688581) (lf 51132458688581)) (node (lf 2007219) (lf 6789077440436839301140) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 864791188308672517) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 864790090273521716) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 1022413883442593828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 8117360108436166410262) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 112159246434380) (lf 11208532131) (lf 11208532131)) (node (lf 4094124077) (lf 918836584336949306) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076771388835266596) (lf 1022438074443595838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211577) (lf 8117414157129253093408) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204805) (lf 3187075) (lf 7010609525898806263864) (lf 204805)) (node (lf 12550758539) (lf 6862999537914772619308) (lf 12550758539) (lf 12550758539)) (node (lf 13624713411) (lf 1080990361923141718) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 7231799294908138962958) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 102263507337262) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 918836583665713198) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 1022408384944848918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564565) (lf 6789149498030877360148) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805747853) (lf 1144014369836744758) (lf 10805747853) (lf 10805747853)) (node (lf 105015642742935) (lf 1144013269855027252) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1022424878693253158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 7305793441184017317910) (lf 3326221) (lf 3326221))) (node (node (lf 125905424130211) (lf 119855693643860) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 8486484160886587736122) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293509) (lf 6789149506826970382372) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006739467) (lf 3211649) (lf 7231979464182001549372) (lf 1006739467)) (node (lf 103915728511147) (lf 7527109346167288709164) (lf 103915728511147) (lf 103915728511147)) (node (lf 125357547602052) (lf 1022407284762116108) (lf 125357547602052) (lf 125357547602052)) (node (lf 2089199) (lf 6936696425724523053070) (lf 2089199) (lf 2089199))) (node (node (lf 14161207443) (lf 126452897726510) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 1080976068271767598) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 1022407285701640218) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 7305793440084505690132) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813719) (lf 1080966172666970117) (lf 2214813719) (lf 2214813719)) (node (lf 12416639157) (lf 8043645207327418089526) (lf 12416639157) (lf 12416639157)) (node (lf 8523604059) (lf 1022439173015715888) (lf 8523604059) (lf 8523604059)) (node (lf 3457315) (lf 7674638252865355120666) (lf 3457315) (lf 3457315))) (node (node (lf 56628540203047) (lf 125353251864662) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341883) (lf 1026926274868314176) (lf 8523341883) (lf 8523341883)) (node (lf 13282160193960214593576) (lf 8117261023746805940236) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424597) (lf 8191201135623248773156) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 7231979452087373643814) (lf 1204359)) (node (lf 7046766629) (lf 1144034161046044762) (lf 7046766629) (lf 7046766629)) (node (lf 4362592305) (lf 1144026463994544204) (lf 4362592305) (lf 4362592305)) (node (lf 1958125) (lf 8117360102938608271372) (lf 1958125) (lf 1958125))) (node (node (lf 9731940491) (lf 819749699107340332) (lf 8560226106682844512324) (lf 9731940491)) (node (lf 91277957943850287122137102) (lf 1080958476085788716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107521035) (lf 1022407284896333838) (lf 6107521035) (lf 6107521035)) (node (lf 958547) (lf 8191201123528620867598) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 8855256909476329340980) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1130507970812559392) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 8117288050842128351254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10551960982613844508694) (lf 1035933474257108997) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 105015911211163) (lf 9371972910223507357750) (lf 105015911211163) (lf 105015911211163)) (node (lf 811075) (lf 1022431477239513148) (lf 811075) (lf 811075)) (node (lf 3260721) (lf 6936768493214165762080) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1220741) (lf 3506539) (lf 8117414165925346115632) (lf 1220741)) (node (lf 3154485291) (lf 1144046255673950320) (lf 3154485291) (lf 3154485291)) (node (lf 106115691389089) (lf 139646433149012) (lf 106115691389089) (lf 106115691389089)) (node (lf 7584194661) (lf 5534689832924518449166) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 1026915281966759980) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 918833285130780718) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 1130504671472320532) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 6051252713483388846100) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 100061195714565) (lf 14698373275) (lf 14698373275)) (node (lf 65425170161703) (lf 9371810779537410097204) (lf 65425170161703) (lf 65425170161703)) (node (lf 52233044189267) (lf 1022421580024102948) (lf 52233044189267) (lf 52233044189267)) (node (lf 3514795) (lf 8117396137233185439766) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 1035940071326973957) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094074925) (lf 8855355991966666555450) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229124) (lf 1044959920871243838) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326265) (lf 7674701306558673305632) (lf 3326265) (lf 3326265)))) (node (node (node (lf 335897) (lf 3416479) (lf 8191201146618365050936) (lf 335897)) (node (lf 33538124898317) (lf 8043591158634331406380) (lf 33538124898317) (lf 33538124898317)) (node (lf 14161633475) (lf 9371981937213971415130) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 8191029986742780477454) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 105562176487470) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1035930175722176558) (lf 12282405043) (lf 12282405043)) (node (lf 14966988999) (lf 1022420479572934678) (lf 14966988999) (lf 14966988999)) (node (lf 2007221) (lf 7674638249566820237332) (lf 2007221) (lf 2007221))) (node (node (lf 14832377997) (lf 864793392096739386) (lf 14832377997) (lf 14832377997)) (node (lf 9076653869361651925142) (lf 8855464075059188760628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1044959919260631078) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 8117504223624242528278) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 125353386082388) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823350956091) (lf 9371972912422530613306) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076870068535266394310) (lf 5903597691702104670220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 6936768495413189017636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1812062219) (lf 98965106622469) (lf 8560145037491505184828) (lf 1812062219)) (node (lf 103915728511117) (lf 8412553061706957799468) (lf 103915728511117) (lf 103915728511117)) (node (lf 56630687899719) (lf 846753702403866636) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210993) (lf 8117288046444081840142) (lf 7584210993) (lf 7584210993))) (node (node (lf 1220629) (lf 139646903238702) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 126450682986542) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226405969936) (lf 1022420479841370138) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023609) (lf 8560226080294565445652) (lf 2023609) (lf 2023609))) (node (node (lf 2214780943) (lf 1144016568860000314) (lf 2214780943) (lf 2214780943)) (node (lf 12953526453) (lf 918834385179476022) (lf 12953526453) (lf 12953526453)) (node (lf 2089183) (lf 1130506872911527992) (lf 2089183) (lf 2089183)) (node (lf 3260709) (lf 7674701303260138422298) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553286) (lf 126452897726550) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8523341871) (lf 1026926274868330560) (lf 8523341871) (lf 8523341871)) (node (lf 15638257833) (lf 8117288045344570212364) (lf 15638257833) (lf 15638257833)) (node (lf 3408215) (lf 8117450188125295378468) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286727) (lf 3391835) (lf 7010555472807673069606) (lf 286727)) (node (lf 1035920284480454790) (lf 139646433148933) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105565935583414) (lf 8855419045659984740416) (lf 105565935583414) (lf 105565935583414)) (node (lf 909421) (lf 7674584201973245181964) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 112159112134663) (lf 8191345264005464424508) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 8043645201829859950636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503777987) (lf 1022425976460066828) (lf 15503777987) (lf 15503777987)) (node (lf 132507192074417) (lf 7010501416418004992014) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925139) (lf 837768495797583924) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 1026940568519524398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948557) (lf 1022438072027676698) (lf 16174948557) (lf 16174948557)) (node (lf 2089211) (lf 7010456384819777716246) (lf 2089211) (lf 2089211))) (node (node (lf 6375858209) (lf 918839886160166976) (lf 6375858209) (lf 6375858209)) (node (lf 34638710399003) (lf 981884780365381686) (lf 34638710399003) (lf 34638710399003)) (node (lf 1827025) (lf 1130524465097834552) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 8560226083593100328986) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3457383) (lf 8117504232420335550502) (lf 1597579)) (node (lf 11879653543) (lf 1080989263820882020) (lf 11879653543) (lf 11879653543)) (node (lf 35738221944865) (lf 1144026463994560588) (lf 35738221944865) (lf 35738221944865)) (node (lf 1958115) (lf 8117396131735627300876) (lf 1958115) (lf 1958115))) (node (node (lf 13758734477) (lf 864785695381127212) (lf 8560289163674697580624) (lf 13758734477)) (node (lf 26941189365777) (lf 1080958476085805100) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663171) (lf 846754801915494414) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 7305793436785970806798) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 1080962874132037637) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 837768492509249588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544200348022960848916) (lf 1022438072430329888) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9408965512754617893054) (lf 8117306065240637866006) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319057) (lf 1144019866924613637) (lf 1319057) (lf 1319057)) (node (lf 9224227823600260169882) (lf 864793388808405050) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 1130525564877914172) (lf 1859747) (lf 1859747)) (node (lf 3506485) (lf 7010591498306157215776) (lf 3506485) (lf 3506485)))) (node (node (node (lf 319495) (lf 3391859) (lf 7674728336952530599984) (lf 319495)) (node (lf 3154468875) (lf 918828887084220460) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118368) (lf 1144040757645852756) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693645) (lf 5682272792713718054926) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 1080958477495304236) (lf 9731956877) (lf 9731956877)) (node (lf 1080969475564863656) (lf 1080962874132037678) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 100344827939107644646129676) (lf 1022425976996937748) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 8117288049742616723476) (lf 1859763) (lf 1859763))) (node (node (lf 14832378011) (lf 1026920779524898870) (lf 14832378011) (lf 14832378011)) (node (lf 101717107957911) (lf 98961818550324) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955624935450) (lf 1044959919126413348) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260681) (lf 8117414151631694954518) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1080976069815566412) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107381) (lf 1080966172667183162) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 8117450185926272122912) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187975) (lf 3359103) (lf 8560145035292481929272) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 7084369473998944649260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 55531042054213) (lf 138001326563388) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927727) (lf 7231817309306648477710) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 8926167086) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 1026926274868150318) (lf 12282388643) (lf 12282388643)) (node (lf 16040845455) (lf 1022431474689376278) (lf 16040845455) (lf 16040845455)) (node (lf 8523800631) (lf 8117396136133673811988) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607373) (lf 102260353220613) (lf 14832607373) (lf 14832607373)) (node (lf 35737953558581) (lf 7527109351664846848054) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 1130506872374657072) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 131950455947348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 918839882871832640) (lf 69823350956079) (lf 69823350956079)) (node (lf 62129454243941) (lf 7674485122781442850828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 7010591500505180471332) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 7010591501604692099110) (lf 548883)) (node (lf 1384489) (lf 1026940570868416602) (lf 1384489) (lf 1384489)) (node (lf 139650863194294) (lf 9371972915721065496640) (lf 139650863194294) (lf 139650863194294)) (node (lf 909411) (lf 7010510422517748121612) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 131950455947269) (lf 8117459209618201296958) (lf 13624369291)) (node (lf 34637904994343) (lf 918828887621337132) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047028807) (lf 1130525561656688652) (lf 7047028807) (lf 7047028807)) (node (lf 132506789224625) (lf 6936804512115580141582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5838659603) (lf 918833285130780677) (lf 5838659603) (lf 5838659603)) (node (lf 103915996995733) (lf 1080989262411497518) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 1130500274231050272) (lf 1728595) (lf 1728595)) (node (lf 958525) (lf 8191048005539336503318) (lf 958525) (lf 958525))) (node (node (lf 4228079631) (lf 105558888153093) (lf 4228079631) (lf 4228079631)) (node (lf 11584834534455804051498) (lf 1035927976699150390) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1810593) (lf 1130507972691607612) (lf 1810593) (lf 1810593)) (node (lf 3440941) (lf 6936714450018637217824) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7010591507102250238000) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 4362543153) (lf 8855464088253328293964) (lf 4362543153) (lf 4362543153)) (node (lf 1859787) (lf 7231979437793722482700) (lf 1859787) (lf 1859787))) (node (node (lf 79174434898054) (lf 918828891043889196) (lf 79174434898054) (lf 79174434898054)) (node (lf 91880723694654925561987088) (lf 9371927868729675431980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504331) (lf 1022431474152505358) (lf 14698504331) (lf 14698504331)) (node (lf 2056437) (lf 8560280120191559106574) (lf 2056437) (lf 2056437))) (node (node (lf 6107389979) (lf 1144013270325116980) (lf 6107389979) (lf 6107389979)) (node (lf 34638441930791) (lf 9371783757939645825076) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308438262509764628) (lf 1130525562998865952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 211114689167424) (lf 8117315072439892623382) (lf 211114689167424) (lf 211114689167424))) (node (node (lf 2617548835) (lf 112155823800325) (lf 2617548835) (lf 2617548835)) (node (lf 4362575931) (lf 8855301948771138011194) (lf 4362575931) (lf 4362575931)) (node (lf 57731139018789) (lf 1022424880303865918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 7010609512704666730528) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3539315) (lf 8191291214212866113584) (lf 1368199)) (node (lf 12550774955) (lf 1035922479140683820) (lf 12550774955) (lf 12550774955)) (node (lf 4765294659) (lf 1035953265466703958) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 6789077437138304417806) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 98964972404782) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827363070096) (lf 1080963973643681838) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8117504253868195217548) (lf 1022401787874983958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958565) (lf 7010501419716539875348) (lf 958565) (lf 958565))) (node (node (lf 12684845197) (lf 1080963973643681799) (lf 12684845197) (lf 12684845197)) (node (lf 101717107859607) (lf 1144013269855010868) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1022420480646676518) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 8117423158830949711894) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 1144026464598868044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 1080966172667199546) (lf 12953559213) (lf 12953559213)) (node (lf 65427989127207) (lf 1044959921408114758) (lf 65427989127207) (lf 65427989127207)) (node (lf 3359043) (lf 8191345248612301635616) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1384593) (lf 3473791) (lf 8191291218610912624696) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 8855256905078282829868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115941660810297348) (lf 1022401787203895308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974511) (lf 6051252710184853962766) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 125353251864622) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 112155958018094) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978771065159822) (lf 999881587292880918) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2089207) (lf 8117414150532183326740) (lf 2089207) (lf 2089207))) (node (node (lf 990895282853200012) (lf 1026922978682372154) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11511056563710483300376) (lf 7527136373262611120182) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 7674566195271317061658) (lf 3326241) (lf 3326241))) (node (node (lf 1368103) (lf 139647037456468) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 9371864829330008408128) (lf 69823216705591) (lf 69823216705591)) (node (lf 108807456308923179341512744) (lf 7231799293808627335180) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342673) (lf 7231970443788607258660) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 7010609516003201613862) (lf 1335429)) (node (lf 7046766631) (lf 1080983766262743130) (lf 7046766631) (lf 7046766631)) (node (lf 35738356228129) (lf 981896874993287244) (lf 35738356228129) (lf 35738356228129)) (node (lf 811051) (lf 7010555458514021908492) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 94566925844524) (lf 8117459212916736180292) (lf 9887797105876965343236)) (node (lf 61027123585063) (lf 94563772039212) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663051) (lf 1022399588314824718) (lf 1663051) (lf 1663051)) (node (lf 1085498367919390896) (lf 7010609502809062080526) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134634630) (lf 98965106884660) (lf 10134634630) (lf 10134634630)) (node (lf 134702859493557) (lf 1144046255204073518) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107586627) (lf 1022420480244023328) (lf 6107586627) (lf 6107586627)) (node (lf 8523800687) (lf 7010483406417541988374) (lf 8523800687) (lf 8523800687))) (node (node (lf 6375530511) (lf 1026926274868150277) (lf 6375530511) (lf 6375530511)) (node (lf 11584834533905444192282) (lf 8855419040162426601526) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1859683) (lf 1022425979681292348) (lf 1859683) (lf 1859683)) (node (lf 3408175) (lf 8117315077937450762272) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3391851) (lf 8560118009296671146032) (lf 303109)) (node (lf 15637881001) (lf 1144040758115811430) (lf 15637881001) (lf 15637881001)) (node (lf 106115691421873) (lf 9372026965513663807564) (lf 106115691421873) (lf 106115691421873)) (node (lf 1663147) (lf 8560226075896518934540) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 94567060389932) (lf 3288473615) (lf 3288473615)) (node (lf 106114751766697) (lf 9371981911925203976236) (lf 106114751766697) (lf 106114751766697)) (node (lf 42336231399437) (lf 1022405086275698708) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 7010438369321756573716) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 864791192939266102) (lf 14698111123) (lf 14698111123)) (node (lf 65424767508519) (lf 8043645206227906461748) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 1022418281489170468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 8560081966206000955414) (lf 3260675) (lf 3260675))) (node (node (lf 11476967587) (lf 981896874993221637) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 8043699252721969889338) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307766132901) (lf 1130524465500487742) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 8191201133424225517600) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204817) (lf 3219847) (lf 7231970454783723536440) (lf 204817)) (node (lf 837764100167843978) (lf 7084360466799689891884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14161584323) (lf 1144046255204073558) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 102263641554990) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 102260219002926) (lf 3557187619) (lf 3557187619)) (node (lf 8707854109071898083468) (lf 1022413882503069718) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564533) (lf 7010510426915794632724) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894357) (lf 1144014369970962486) (lf 12684894357) (lf 12684894357)) (node (lf 135801968320663) (lf 8855419039062914973748) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 1022425978204897318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 7674728322658879438870) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499043) (lf 119855827861588) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244535) (lf 8855419042361449857082) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563297027211302) (lf 1130531063778312272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 6936723459416915230756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812045835) (lf 3309953) (lf 7674701321951836094524) (lf 1812045835)) (node (lf 103915728511141) (lf 837764094328520748) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026932878448541828) (lf 1022408384273760268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974385) (lf 7010483402019495477262) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 131950321729582) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 1144026463994478638) (lf 33538661834773) (lf 33538661834773)) (node (lf 1513254010118275088) (lf 1022413882771505178) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114783927) (lf 8117450179329202356244) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214813711) (lf 1080966174076698682) (lf 2214813711) (lf 2214813711)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 1044959919931719728) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 8560081968405024210970) (lf 3178789) (lf 3178789))) (node (node (lf 88858040197222780681601030) (lf 125353386082390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309039) (lf 1080969471202066496) (lf 4228309039) (lf 4228309039)) (node (lf 15638257893) (lf 6051252709085342334988) (lf 15638257893) (lf 15638257893)) (node (lf 3473749) (lf 8560136017098110894116) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 8117423167627042734118) (lf 1335431)) (node (lf 3825606697) (lf 1144034161180262490) (lf 3825606697) (lf 3825606697)) (node (lf 4362592289) (lf 981896874993303628) (lf 4362592289) (lf 4362592289)) (node (lf 1941731) (lf 8191147079233580695564) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 837764092583575557) (lf 8191345268403510935620) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 1144008871808499756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679563) (lf 1130493675953225742) (lf 1679563) (lf 1679563)) (node (lf 958515) (lf 7231979438893234110478) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 9371765743541136310324) (lf 103915996881045) (lf 103915996881045)) (node (lf 119860928987282) (lf 1022424878290599968) (lf 119860928987282) (lf 119860928987282)) (node (lf 1148555360443678942) (lf 8191075027137100775446) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960982613441822734) (lf 1035933476337795136) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 9224227824150620029098) (lf 8855473083357955145782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 990895278759051324) (lf 811043) (lf 811043)) (node (lf 3309873) (lf 7010555469509138186272) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3539307) (lf 8191201142220318539824) (lf 1351813)) (node (lf 3959791659) (lf 1144046255204073479) (lf 3959791659) (lf 3959791659)) (node (lf 106115691323553) (lf 1026940568519524436) (lf 106115691323553) (lf 106115691323553)) (node (lf 925805) (lf 5903624714399380570126) (lf 925805) (lf 925805))) (node (node (lf 5435957261) (lf 1026915282100977708) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 98961684070446) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132727140365) (lf 846758100450377748) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056419) (lf 6125039689778361270292) (lf 2056419) (lf 2056419))) (node (node (lf 981886983751221386) (lf 100064484294710) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 93696104730989123407855654) (lf 918833285667848244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 1022424878559035428) (lf 51133398278219) (lf 51133398278219)) (node (lf 3383707) (lf 8191183113528157863958) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1035940073407561804) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 9371864826031473524794) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074085041039229092) (lf 1022425980218163268) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359035) (lf 8117423164328507850784) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3441021) (lf 8560136028093227171896) (lf 598041)) (node (lf 33538393350181) (lf 8412526040109193527340) (lf 33538393350181) (lf 33538393350181)) (node (lf 1613893) (lf 9372026973210245202010) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 5903651735997144842254) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 112155286683653) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 1080966172666970158) (lf 12550840499) (lf 12550840499)) (node (lf 14027382927) (lf 855766399216762902) (lf 14027382927) (lf 14027382927)) (node (lf 16443547829) (lf 8117360107336654782484) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607393) (lf 918836583665713157) (lf 14832607393) (lf 14832607393)) (node (lf 9076626847213796245654) (lf 9371972909123995729972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398294605) (lf 1022418282294476848) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 8560226081394077073430) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 126450682986501) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211759) (lf 8855473085556978401338) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076870068535266394278) (lf 6051171644292049518604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 7010555471708161441828) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597722763) (lf 100064484048903) (lf 7305793462074738245692) (lf 9597722763)) (node (lf 103915460010125) (lf 8855274919476792344620) (lf 103915460010125) (lf 103915460010125)) (node (lf 56630687883331) (lf 1022420478901846028) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584161873) (lf 8191075022739054264334) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122323) (lf 139647037456430) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638464533) (lf 131948912214062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712333) (lf 1022424877887946778) (lf 1712333) (lf 1712333)) (node (lf 2007273) (lf 8191345242015231868948) (lf 2007273) (lf 2007273))) (node (node (lf 4228128791) (lf 1144016568389681159) (lf 4228128791) (lf 4228128791)) (node (lf 12416622761) (lf 918834385313693750) (lf 12416622761) (lf 12416622761)) (node (lf 17114587355) (lf 1022421581366280248) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 8117423161029972967450) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707747) (lf 131948912230405) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691405495) (lf 1035933474257289280) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175145189) (lf 6125057699778824273932) (lf 16175145189) (lf 16175145189)) (node (lf 3424599) (lf 8117504231320823922724) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 7231916401692590342182) (lf 155659)) (node (lf 8486322021408760414342) (lf 139647037456470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019871287689398) (lf 9371927879724791709760) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 893027) (lf 8117306059743079727116) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 9060384773) (lf 8560280145480326545468) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 8412580083304722071596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 126457193447558) (lf 1022431474018287628) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507191877809) (lf 6936768483318561112078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966046916740) (lf 864790088797028357) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447603) (lf 1080983764853276718) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027432081) (lf 1022407286104293408) (lf 14027432081) (lf 14027432081)) (node (lf 2056411) (lf 7231817313704694988822) (lf 2056411) (lf 2056411))) (node (node (lf 1812127759) (lf 105558753935365) (lf 1812127759) (lf 1812127759)) (node (lf 33539064422427) (lf 1080963973643927606) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826977) (lf 1044959920468590648) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 8191345245313766752282) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3539303) (lf 8191345251910836518950) (lf 1335443)) (node (lf 12416524455) (lf 1080989263955099748) (lf 12416524455) (lf 12416524455)) (node (lf 4362575921) (lf 8855419052257054507084) (lf 4362575921) (lf 4362575921)) (node (lf 2056431) (lf 7010609501709550452748) (lf 2056431) (lf 2056431))) (node (node (lf 7527046280383705464964) (lf 864785695515344940) (lf 8560289170271767347292) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 1144008871808516140) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794251) (lf 1022420479036063758) (lf 1794251) (lf 1794251)) (node (lf 679987) (lf 8117504219226196017166) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1080962875541815348) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 8043618184630142189620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509879316) (lf 1130524463487221792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1040497) (lf 6789149499130388987926) (lf 1040497) (lf 1040497))) (node (node (lf 1581217) (lf 1144019867394883648) (lf 1581217) (lf 1581217)) (node (lf 1548349) (lf 8043645209526441345082) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1044938474623098940) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7674674284960909033504) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3424627) (lf 8117450194722365145136) (lf 581639)) (node (lf 3959775267) (lf 94563637510188) (lf 3959775267) (lf 3959775267)) (node (lf 869299194305052832) (lf 1144046255204073556) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 1144008871808172037) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1144013269854748718) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100344827939109294114897932) (lf 1022431474555158548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1728691) (lf 8191075026037589147668) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 1035927978779656246) (lf 10403094669) (lf 10403094669)) (node (lf 105015777091751) (lf 981883680853753908) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765561280206010400794) (lf 1022413883576811558) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293449) (lf 8191201127926667378710) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 1144026463994478597) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107373) (lf 1144016568389894202) (lf 12685107373) (lf 12685107373)) (node (lf 65428391796839) (lf 1044959921273897028) (lf 65428391796839) (lf 65428391796839)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384583) (lf 3383707) (lf 7674728341350577111096) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 819749695953223724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 55531042086981) (lf 1022395190134030348) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735087) (lf 7674539167076483022862) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 5771739141) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1080969471201902638) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159878) (lf 1130517865746268182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986798679) (lf 8560117993903508357140) (lf 7986798679) (lf 7986798679))) (node (node (lf 846764701211852940) (lf 102263507566650) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94298575369917379513745432) (lf 8043618185729653817398) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810651) (lf 1022421580829409328) (lf 1810651) (lf 1810651)) (node (lf 3244321) (lf 6936696432321592819738) (lf 3244321) (lf 3244321))) (node (node (lf 8412526037914533249156) (lf 139646433132549) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 8043699256020504772672) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498697) (lf 6051198665889813790732) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244369) (lf 7674674287159932289060) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1035947767908483077) (lf 2751782949) (lf 2751782949)) (node (lf 139650796044470) (lf 9371981922920320254016) (lf 139650796044470) (lf 139650796044470)) (node (lf 909387) (lf 7231871351402665394188) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 131950321729543) (lf 8117504245614475083838) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 918828887755554860) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416069) (lf 1044959917515800588) (lf 5436416069) (lf 5436416069)) (node (lf 1085498367919587536) (lf 7674674275065304383502) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 918833288956182580) (lf 5838921751) (lf 5838921751)) (node (lf 99517816152213) (lf 1144039658134208558) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1022418281220735008) (lf 5839167571) (lf 5839167571)) (node (lf 761917) (lf 6493974572352735019030) (lf 761917) (lf 761917))) (node (node (lf 6375563279) (lf 105562176667712) (lf 6375563279) (lf 6375563279)) (node (lf 11584834534455804051482) (lf 1080963973643943990) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832771233) (lf 882808887701962812) (lf 14832771233) (lf 14832771233)) (node (lf 3457325) (lf 8117306070738196004896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3309929) (lf 7674674293757002055728) (lf 1089541)) (node (lf 15637749925) (lf 1080990361923141637) (lf 15637749925) (lf 15637749925)) (node (lf 4362543137) (lf 9371972922318135263308) (lf 4362543137) (lf 4362543137)) (node (lf 1859755) (lf 8117423153333391573004) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 94563637493765) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8486529189186280128556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1679437) (lf 1130517865209397262) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 5903633724897170210836) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1144013270459334708) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930775) (lf 7527136372163099492404) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317907527) (lf 1044959918857977888) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 112159112200268) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 9371810782835944980538) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 1130511271360757822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 7231970441589584003104) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3252619) (lf 8560280138883256778800) (lf 1630343)) (node (lf 11611234443) (lf 1080958476085477420) (lf 11611234443) (lf 11611234443)) (node (lf 97322144410151951708749891) (lf 1080989262411497558) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16175177957) (lf 6936651389728249266190) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 100064484048942) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1144014369366392878) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 1022405086409916438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958549) (lf 7674584206371291693076) (lf 958549) (lf 958549))) (node (node (lf 14832328845) (lf 1080963975187660854) (lf 14832328845) (lf 14832328845)) (node (lf 135802102669463) (lf 981883680853770292) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 1130506871703568422) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8191210135125922136086) (lf 3244301) (lf 3244301))) (node (node (lf 95119098552483) (lf 5772050437) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685058221) (lf 1144016568389910586) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 1022439175163199568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 8560280130087163756576) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368641507460) (lf 3506559) (lf 8191345261806441168952) (lf 92368641507460)) (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 125907840311491) (lf 1022405085738827788) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114718439) (lf 6493974567954688507918) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 125353386082350) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 981896874993221678) (lf 1482805) (lf 1482805)) (node (lf 1071978771065127054) (lf 1044959918186889238) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023655) (lf 8560136008302017871892) (lf 2023655) (lf 2023655))) (node (node (lf 990895282450497676) (lf 1035930177802911802) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115288719541) (lf 864791189650931766) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 990888681689284656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359011) (lf 8117288053041151606810) (lf 3359011) (lf 3359011))) (node (node (lf 56628003282983) (lf 119852807929861) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228341807) (lf 105558888316992) (lf 4228341807) (lf 4228341807)) (node (lf 13282128667113555558440) (lf 7674521151578461880332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375445) (lf 7674692301558441803812) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 7231970444888118886438) (lf 1597573)) (node (lf 3288670245) (lf 1080983766396960858) (lf 3288670245) (lf 3288670245)) (node (lf 4362592313) (lf 1035940071327039564) (lf 4362592313) (lf 4362592313)) (node (lf 614443) (lf 7231916387398939181068) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 810742499852582956) (lf 8560181070686570725444) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 981879282807242796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107537483) (lf 1022401787338113038) (lf 6107537483) (lf 6107537483)) (node (lf 1085498367650955440) (lf 7674692289463813898254) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12215050374) (lf 98961818288133) (lf 12215050374) (lf 12215050374)) (node (lf 101716973625493) (lf 7084369478396991160372) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 1130506871300915232) (lf 6107586579) (lf 6107586579)) (node (lf 8523604031) (lf 7231844335302459260950) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858199) (lf 1026926277083037760) (lf 6375858199) (lf 6375858199)) (node (lf 105016045559963) (lf 9371927874227233570870) (lf 105016045559963) (lf 105016045559963)) (node (lf 827491) (lf 1130512370738184252) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 8560036935707285307424) (lf 3440943) (lf 3440943)))) (node (node (node (lf 565253) (lf 3441003) (lf 7010609521500759752752) (lf 565253)) (node (lf 8560118009301034123428) (lf 1144040758250029158) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691421857) (lf 119852807929940) (lf 106115691421857) (lf 106115691421857)) (node (lf 9224444023323630321834) (lf 8191345237617185357836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 981879282806915077) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833321) (lf 9372026947921477763116) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132458688525) (lf 1022407285298987028) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023651) (lf 8117243013746342936596) (lf 2023651) (lf 2023651))) (node (node (lf 12550627467) (lf 918834384642424837) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680279) (lf 8412580087702768582708) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038389123694614) (lf 846766896543399972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293443) (lf 6936804516513626652694) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 981896877879017548) (lf 12013838499) (lf 12013838499)) (node (lf 4362575925) (lf 8412634134196832010298) (lf 4362575925) (lf 4362575925)) (node (lf 134705812644005) (lf 1022439173955239998) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277113) (lf 8560136014899087638560) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3375485) (lf 7674692312553558081592) (lf 335889)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 13624729795) (lf 9371972930014716657754) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 7674521152677973508110) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 105557411610629) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 102260353220654) (lf 3557187603) (lf 3557187603)) (node (lf 14027415751) (lf 1022418280549646358) (lf 14027415751) (lf 14027415751)) (node (lf 7852433461) (lf 7231871355800711905300) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832378005) (lf 864793387331960837) (lf 14832378005) (lf 14832378005)) (node (lf 7010591510958326464662) (lf 9371927873127721943092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1022431475763118118) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 8117450180428713984022) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 125351037140997) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244527) (lf 9371927876426256826426) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777063) (lf 1022439175968505948) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 7010510435711887654948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3342721) (lf 8117423179721670639676) (lf 2885787659)) (node (lf 97318390243469) (lf 837764094462738476) (lf 97318390243469) (lf 97318390243469)) (node (lf 125358017388676) (lf 1022413881831981068) (lf 125358017388676) (lf 125358017388676)) (node (lf 7584211049) (lf 7231844330904412749838) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 131950455947310) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 5772050478) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513271052884082704) (lf 1130500273828397082) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16577781943) (lf 8560172037099036901396) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228128795) (lf 1080966174210916410) (lf 4228128795) (lf 4228128795)) (node (lf 12416639145) (lf 8855301946572114755638) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 846777891659677752) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 8117396139432208695322) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 126450683002885) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 1144019866924777536) (lf 69823216672815) (lf 69823216672815)) (node (lf 16175145191) (lf 7231844329804901122060) (lf 16175145191) (lf 16175145191)) (node (lf 3490133) (lf 7231979450987862016036) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 8191210143922015158310) (lf 1597575)) (node (lf 7046832169) (lf 1035953265466703877) (lf 7046832169) (lf 7046832169)) (node (lf 35738222010417) (lf 1026932871938097228) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056429) (lf 8560081960708442816524) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 837764097616855084) (lf 8560280149878373056580) (lf 13758472331)) (node (lf 1450033) (lf 981879282807259180) (lf 1450033) (lf 1450033)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 7674701296663068655630) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 1026919680147488820) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 7084387492795500675124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995625029) (lf 1022425977802244128) (lf 51132995625029) (lf 51132995625029)) (node (lf 1148555360443678910) (lf 6125057705276382412822) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1318945) (lf 1035933476472012864) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 9372026953419035902006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876195) (lf 1022438074309378108) (lf 1876195) (lf 1876195)) (node (lf 3375413) (lf 7674638256163890004000) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3285391) (lf 7674701315354766327856) (lf 1613957)) (node (lf 3020251147) (lf 1144046255808168048) (lf 3020251147) (lf 3020251147)) (node (lf 106115557171377) (lf 1080983764853276756) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584194637) (lf 6124985643284297842702) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 1035922479140667397) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 98961818288174) (lf 132504104607913) (lf 132504104607913)) (node (lf 51132458639373) (lf 1022420479438716948) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056403) (lf 6789122476433113088020) (lf 2056403) (lf 2056403))) (node (node (lf 10805797013) (lf 100064484311094) (lf 10805797013) (lf 10805797013)) (node (lf 93696104730989123407855638) (lf 918833285802065972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 1130511269615927332) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 8560117995003019984918) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338083) (lf 1035940073541779532) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557187757) (lf 981886979388637242) (lf 106115557187757) (lf 106115557187757)) (node (lf 8707908163813707907236) (lf 1022431477776384068) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3391803) (lf 8191210140623480274976) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3473789) (lf 7674701319752812838968) (lf 598057)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 55530505150531) (lf 9371981942711529554020) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523751535) (lf 6493947546356924235790) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 112159112134702) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 1144016568389681198) (lf 12148170915) (lf 12148170915)) (node (lf 16040845521) (lf 1022421579084578838) (lf 16040845521) (lf 16040845521)) (node (lf 2023543) (lf 8560081965106489327636) (lf 2023543) (lf 2023543))) (node (node (lf 12684796045) (lf 918836587491065914) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 9371981916323250487348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 1130504673351368752) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 8191345243114743496726) (lf 3211543) (lf 3211543))) (node (node (lf 125906229469349) (lf 126452763508820) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 9371981919621785370682) (lf 4362592311) (lf 4362592311)) (node (lf 9076843046387410583718) (lf 6124958620587021942796) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440973) (lf 8117360116132747804708) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10403029131) (lf 102263507337223) (lf 8117450201319434911804) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 9371783753541599313964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027664485213765386246) (lf 1022421578413490188) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584161841) (lf 6125057700878335901710) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801155093) (lf 819754097153851444) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 139646433132590) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948557) (lf 1022425977399590938) (lf 16174948557) (lf 16174948557)) (node (lf 2007225) (lf 5903651740395191353366) (lf 2007225) (lf 2007225))) (node (node (lf 6375612439) (lf 1144016568994218042) (lf 6375612439) (lf 6375612439)) (node (lf 12953526441) (lf 8412634131997808754742) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 1130507972423172152) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 8191210137324945391642) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 131950321729622) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117051) (lf 1080969471202082880) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241449) (lf 6936714439023520940044) (lf 15638241449) (lf 15638241449)) (node (lf 3473751) (lf 8191345250811324891172) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p31389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36842bf8da50ade27d44f9806e9abf189c8e54d2d91de1ab435a87030c02357c6c283b11a59357e38284270852108c6af8d11235f034c39491bc9b0b189c3848ba912da25ac6c291b100dd34b636086330d5a34b48d78322a3631a5406a844aa35f00ec31983b3235e2664543806f057a2ca28d7c03b235e22f403791ad0346112a8d7c6330576112c0a982849a5b247c48e8b37076601bc8d68a5d165302841424ae5876e0eb459448ef95ca1ab435a91b70e0618048d787050c4e140434a8d2d237a1ca44778997238534b638380d3058203248d8872918062fec5f9856f0abe34b42bf8d26a3631c1c38286310c4e315c621855f239a349a572c6ad0d6a46dc3818601235e2b948d88705145a28ac31391bd235a473e2858694a363189c47791ca98132834505806e91df10d43838db50e12361447783f113b6157c604856f13ea27cc8d64db5941a282c8d649db93b627648d648ef91de23b48d64d8592da25ac8d64c099b7215fc6da4ae58d5a1ad48db87030bee18048d783a70e0e1c1431387091b0a1ca44cb8c031752302433186e117f62fcc8e491c30ade1b3c2af8695057a2b948d883f10e2244a438c4d858c021c1c38286310c4e303462b842f0862357c3468c43237a157c0648d85239b15fc27651b78e0246da8e5c5010d2947268e48729132e142c8e151c98a1646f28e3d0c30f5147163948996a38746f40378729133147063a1884f0fcd46fe15e806ea36f46bc38286270d221a3c21f823101ae46dc8de4779909e1de28deca2b145a01ba8dbc729132e26648db51af8d7a1ad431387090d5a17f48d786910e0616f421f827507a146ee3828709081546e6065806ea36f08c48dac50b00dd202e371856f0a26150c40588110f8a21bc1c891b38c221c628d8c64b150d46be35e86b50db617f438183110b7946b616082bf00dd46ae11e83b3072146a608f8534a34f0d848d2c0ef022942f61e390bca3470b6409690cf0a8646863e387cb1019467e38286f30cde1c7a8c3c6eb230d467642887fca33708c48ccc0d700dd465e3e587c6a32b1eb48c9c841104944d630c91350f8544ce1f69132a3230b641f5838ca31f438442b518d87aa44ca8c5c3d9025a462c1c7861721d9462e1ec90b4a31318b43618556a30f043c1a051858e120b8c1fe83a4a30713fc275514f85c61032857c49d099542b638490ad074642bc17482eb229d1d163a28060a15b1c2431a825104a642b28c0c76722ff213c3da47b9901e1ee28bec3a702d545ee28985348e7b1cf43c451798ca21a3a8bbc8390c3145d6335871ca29b194c253916490b31c2436382e905d645342ac47398e7221628b9c6530a0a13428b1d1630ff945be32c916ea2e309341e3916f814a0a128b6c867100545ae33390e6a2d319ac39151678cda440a08cc0ef02310b2611982c2858b0b2403682c4a2cb19b431b516390a221aa8b0c4a9094a00b28afc5990ba9450e24e9142a2bb08a411185bca2b716842d28204a2b31cf44198618906b186414b883510b61e528abc7110c32215c4338832a2ab089416150b1901642c4873473b8e76202a8a9c0a5050d454642d8804a29f12b48a6c4ab0059452e251849f0059437e86f8804a29317942e95147a27a21aa8a2c5a30b4a00b23f0c8410fc1450e32c9102a28314442ae8540a25344a4432513f8f2e44f64288822a27708ec1538296a17342e430c47ff904a21043ff5139819e0b2a890c71922420a5a89bc619101244d64208838a2670b641c651318a1e14ca897c5410986200c43387dca25b1a0c33e9050a257200c894c86710ad449e38c9121053544964208798a247090c1f8829d0e3244863cc884110d9447e0738106a23b013410147b786d601843db8745907e1d122ebc04d0bae081288dc03d044606cc0f3432986920e0218fc31f0d660ca288cc04d044a080a88bc0ed01d61b2288ac2dd0739444e16d835aa223162434a510f81ee153428e510d807601ba2ecc5a10bb218da885c1b303c9442636d83229f8f089411182809f833f0424584891f853f067e3848f1f81441e32a86510c05441668f848b1a41440e384824d0c6d3e5e24e863680030024000852108d13e468818f97041e3e42881c21504363e22880c04d044e01ba760c147029a3b0287fc04f00dd3f2e33f86831f9543f621f827b059943ee1c090f98db60c9a87bc13f02860c9a87ac15302b20c9a3bbc8550eed3e4e7cc8f93009a089410447d790a61f5a34ed0f10a8a0e3c401869d21e71cf442b8710a1e31ef43e2873d0e76215c40585430a8a1a6c877c6090e2143b63538546a1d70934143814f074543a61bf806ea1cf1b941fc8718a1cb439438888570e7a1ef4421838d0c2a1aa2872c6070c161aa41c690e3908e21443e050c78e0e15dc86350e190ce1ef286fc73910d142ae8558558a1bb1c2412683bf074142fe2cb86d50c8e42fa86dc2dd064d4366401851108ce1cf43f78522a1af167c2dd50d5853e099a869c7070942155a868c37b0645433e0968394a19b043c0cd50cb88de00b2864c1db00dd431e2538550a18b21a4861c85b0f7d4306169838ca17f071c2d950bd849a0e8285dc12d0486150c3538394a173216c41a50b78a22157c2a050b5825a0e42859c86710c942c639d886ea15f155c36383a2a15b155c855c5190a3600b2854c6f50e49) (ReplayFast.packedGroup 6 0x16bc388855b0966134c4e44017803a005c7d785d9133a19a4347898908ce41522eccba90de2349c2ec907c9f5f0f4c32186d11f5e267446c86690d1e262469389590762090c169838d0f7a219c42b87110ac6415628289829f5f2ea437883b71f5e1766139872923ce135e51a86690bb620cc2ec84d70d1d3ebe01d8039007a00fc1438faf0c5610bc394868f20aa0d1c4198a3522ea16040b8401787a6190c2cb86d1007200fc00b8d2723c2256446c83b104860b4c1c6866523d71ef43e188671082204c42b88390b5e47a638886190ab612cc24a84d3130547865d483d30c86165c378801d076e41f4139872923ce47368ef849522c941f63788039007a0a1c315868f239a102a00bcba9053e0f4c32185970da200742d68d27002e256446c83b104860b4c1c686650f7a1f0c3e088671082214442b87991072211c38882970c32156c2e684950d52143429e89930aee154200bc06b00c600542e282050de2005c01f801d076e478480b85cf090e41f28f0cba907a609cc8f091e7a2ea19ac34791e589b218da8f1c13d02d1478633683b70c86165c31b84950e52477e4bd88fb04860b4c1c686652269200e01d803d100547760e391ae8963191436a859704860b4c1c687bd0f86219c4208813107216bc30c84b50962321a8edc2ed0d9139b636d8e6ca3b3090c1f4838ca01f0aec8074d27807200f469351d7807600f48e151d585ba0f1419351d38602474640c88410f4547362c29174a39308f41d5918ca3870dec1e5831ea35f1b542cb8647054608ec1da85b104ce469640b88510f19438e15d90e2a2af174c5fd838ca1c700f401c900f879a0a227e9c62b0d293bde89287c29de7438c3544e6d807600f416d8e6c8f27219c3c94e6d86e60c926fac1c71a7136d61078d5a9b1b00ec01c802f007e320468e8cc11b8e01cc09085e71b1936166c280609b5f01ac03185a1002a081401f8cab1b8e354c2e784dd1b7934fe1ba83fd06b1349e1268d11878e0a1a4e9c9d3007200f46ee80b91cd9274e01c803d13a5339e3368690995f13fc3474c838cd61c7a638c03b007e3b5c77985cf1ded2ea601c803d0d2218ac14149d3816602c46fa49bd8cd2229a4cfc57b22e923be01e803f1fa6404c2d6900e906719a42ee45bb8cda229a27bc3750de21c0a1c3c59f0db217f42dd401d870e13dc01c803f11de178c00e87070e0a18c43848501099e1ca436686430b2e286c4bd89c913d215841d684670e2246c42d743878a020e1a401c37b06491ed64208818870f13dc01c803f11de17dc2f1801d0b2e1c1c38286310c4e1c2434a84cf0c861b341c382bb0f6a258c45889af13d2277c4e983b3047a198c24b856122ad1ed6366803b007a1c1c38286c10e121ab43da89c9137a257c45589b711be1b841d9855f0a220fc487282d905a624e4487837506491ed63668643007600e401e803f0b2e1b0435684670ac616bc6418cc31a7e205c428885d0e220e9c13182ff064e225a1c3c6cd0c86165c38387050e12264c4d38959133a260c33184970ac2262423385110b5e204c40b886710a2200c419885d0a8e18641c3871089ef189c2808695175246b427b88ef0c02189c28086951752241438287090f6a267c3008905082e1c0468847b58c4e1a546da87b492db0fcc1fc8b628f6b189c34a89050c62189c03780cf239a31c469187070c62349c26884bd17c6157c5f344f791de14045d486270d2a180427b8db5195e05ec0ba8ce7234a340a27bc0c1003a23bc28086270d2a2ea48d7896d024a10bc2d387050e1219d420581a10ece1da43b5884f107e203c3da87e910ea13e427b872d00be123c257836b08ee0fe46d751c1909e1d0c03051b789f24704030496d8c021c0403780c919461c14384818112d946c640b885110b946be2808ba90c4e46b434a4db5819201ba6d5cbe314e31ca460d484590b62114354498f940e1ca44c74a559b4a29c41d88a549b4b0ecc1dd8b1e9b4302fc0d0475790aa1d5a6cbca61076229fa6c6c061012636163a687409aff1d9c0d04d7b88ca1eda6b2c48709e1357e42887aa9a9f1b54696c851108e1aa268dc6e10cc613b4275856d08f21c648a385d097f7464c3e147ff8dce14cc3ff85d0975318c431389f58092013c27549db8fca1d3642a874c933f102c68d496d881635fa48fc40b06b12416069806e91df189c453c5010d1d22861d983b1112d007635e86b50c4e1c2435688ef123e17f4348868f0b761c0c2de823101ae00fc0379101003a013c2ee89db1142256c4cf896d07660ec445381e11215228631386bd0d6a177402787050e1222844b68729146d22861dc83b7075a22840f0890493b708c41bd82bb03c525b66d58d4f0b9e365a48fc62713ea247c11886010d21247e4fa88ef17f62ea438489db123e0b0415e896c975327d431389998e021a424b6cba907662a1a48fc91f132e2664037491f86f6247c874896b0762247248fc96d0762247a5fdc62717f61a5420887052391345e06a806e97f723bc3848bfb07720eb453d896d12d646fa5fdc4110e0a1c2439491bd01a6345c20e840b1b1927d647787050d6a1ab438186011a5a35ec4fa842d085e35948d78d1693eb34b447786ad0d6a1c0c3008d5f13b71c1c38289db181a300c5fd8bf30ade157c6d2857f1b41276e3838705058236d48de89db0abe)) (q (ReplayFast.packedGroup 6 0x1eac2ea85d3067a11e42f185ad05fa31c27b2c6cd0c861c442ad856304aa22aa49fc03d00722fec1ff8d8d128a23fc467889b128e190c3668667077608ec0e386e10cda24fa6d7c1950e3124fe1e9899910ce219438c8575127d363600980630226004403480ad00d60054101803d11f624b45158953119228d41dd81c703e6339a26bc5a109ad339e7ea8f1f1cfe10dc0bd8f8897f70aec1268282937b1bc41718d3f040a17dc4de499f8dda320a4ccc59710261e242d882671127178c14f8690904f3f8c79083331fa91efe18082670bb31e8c2cac8410f1d095601c803f0a0a135200bc03f070e00ec01e801d002e1abc2d086c504aa16543df899711b225644ce85d91212190c3668e6d064e0c9449a83a706c60fa416c81f30dd21c4419e8d5f10b91efe35b85a10f7e1014641872917f51efe7368729104d165612a8017007e0e1c00e85950da21adc4cb88d912b2190c1d885d90e22215c43387bd13a60f4c1f88c83134d17663168039007e156c26989830ac626222cac0170d6e00742ca8729133e23ea2cac3b704aa005c35b85a1007e0e1c01e801d0b2a320c3948a3512f60f5c69d8dad145616b42ec45958e52005c01c8255076e1efc35b862d0b2a168401f8387003a224c0ae81432312134c4cc86490c8626e24ccc3d3076e26642c39174933328d450d89c9092e477a3dfc6250c5e01a401c803d00d60a1c3df82c31331224e1db82ef04aa005c35b803f070e007467383d104ae224c4cf8a2a91270edc1e986b7133e18942d08039007e28d44498faf0bb207142f185ad0d1e320468e8daf01723632673c62f00d200e401e806b050e345416184311ac523be2bf81688f7f00ec01e8cbf1a720bf46bc4017807e0e1c01d8063002a00f4035801d002e23bc3898ce70e52265c46c89591212165c333824307e239b41018935080e135c37282d9133a07cc80d8fd70b5a174c410882510b621043df87ad22660cf41d38363063d339e67389091c5b0f1401d803d1a4f1b6c86d4ce78e5223be69388ef1c5a339c4d34e2d91de018c03580151a4e080c26b803f070e339c5fdc06300d60054101803d007e254c47d8a2b146a101c4bd83dd0b2e199437481f320363f5c1d682430b5a46345fd85d291df23bc01d803d125a1b6c8ea4d278de239b4413c99f1259005e031801500d6005c10184d7104e0bbc035838100c60054101803b007a1ca446c8935133a0fdc0f98d27201a3b5417e8fd69a4f1c4c206482780c601ac00a80170406135c01f8387003a209c477c6ed133d209e177806b0702018c00a820312a6269c47d8a2b146a0f7416883650b2e199437481f311de0cf42f187af0ba61f2c4134ce78dda101464149d3848643022a5cf111ce2061c7b244d78bee1bbc4194017807e0e1c00e86f1133e005c12a91c50e52190c2cb86d1007200fc46c89590cce0fc41d8824305a60e343de87c310ce210442b88390e2218642ad849509a6260c25b84b3081638b212acd2713a5005e00e86f1133e00fc1c38a2b002e1bc417780690022018c00a803d00d600742cb864319ce135c16183d10a96081412a83bb038e3f547ed905511b20a3c0568e82a0ab071c1dd841b1f5e45d4335911089af0074378899f134e0edc00e8ce70de223ec4bd83d71f5e102c82a84d70bee28d282ac8fb12f60f5c1db85d9239a178c5d44ce78de201a40358273134e23ec69382c31192071c8d785e319cd005e378803f070e007400b8997133e1ca45154017802e274a12ac01500220954464889f114a2254460866b075a090c16983d70cca18dc1c684952269274e034806b0586220e33691ca8a9717dc334869084e7100c6414017802e349c139854b23c223641f889588a97190c2cb86d1007200fc39488d912b2199c1d8824305a60e343de87c310ce21044098857107247a42d94273803a005c69386f104e6320c4d388fb12f60edc1eb8fae84e7005c69386430b2e0cac3688069005e004403183d304e6220c46c89590762090c16980ad071a274c3de886710261e7c2d985b106020c14248812304421eda139c3d3003a005c69386f1076e3ebc8ba83b70c86165c368803b0072004c00882730bc616c440b885110ba1c442ad905484e7152c3358ba90d1e09cc8f24faf8c86165c36888fb12f6090c169838d0f7a219c409879f10ae16cc18287110a4227a200bc6430b2e1bc43688039007e007400b8c8320f6269c46c86671f5e25641d8824305a60fc41c687bd0f86219c420885710721c4430c855b092a134c4c184b7096638b283ec5130ade150a83dc6f11906478c7d791e709af0edc3948ba9190600fc47d897b07ae135c139907d20f5479e2fb87291469478e1db86f119063ebc39488fb12f647341eb8ba90bc617628f0c3e507b6234a8e6c3b70c86165c01f88fb12f60f5c8e685d904e641f62d690729f5f0b8c12683c70739005e32186f10da200ec01c8013002200741e980170bee3ebc478899d076e349c4b7824305a60e343de886710ae1c442ad8729146a45d482ac57923c53ebe00b85e307a6190c2cb86d1007200fc7d788d90cca349c4ac83b104860b4c8f5838c9f5f005c2f183d30de200741db87291a4e267c2ec454b807600e4009801102e2059c2a5813c8bb3190c2cb86d1007200fc4bd91df11f6090c169838d092a1ef4433881310ae) (ReplayFast.packedGroup 6 0x240c496824307e2080c42b88670f7a21f2101c03f070e2474366864313f1018e00e82a1133e005c2ea8daf007e0e1c401806311da25ac51583f111d1018e00e80170baa36bc15088030c961b444cf8063002a01ac0e382a506560b44101825511a623ec1f686e50e86147c1b1830084ab224c11d84d7038e192c368803d1fae07cc51a896f22661ef412a90f2854b007400b85d51b5e0a8440181c7133e0a9446788d311f60dd416983f30e87234c11e864b071a1ef40d3886708921e2486a42a5803a267c15283ef0e850a9611d81c70b2e192c36880171b5e104401d8039005e00f401f8e011d9a3fdc3c782d313a61ef443388130f121e7c42b89990b62099c18087110c52087c24882a50246156c25f87b709a622123c7c1c70476192c368893106ea09540d387110892217c14f88410f1e099a401c03f070e200c87188ba90071b444cf85d50072018c00a803d00d6165c321881906560b4410184d71006225446988fb11e20aec5d4828307da198c2f182390c560e3434a87bd0f86219c420881310ae20e428285af0e22186425988de90071754401889387d20fdc4bd4819807200f440c8895119e0aec14183750c56112443fc5910d2920662ea880307de267c3a1c3fb12f50a8600b801d0baa36bc01f838700c6005403583d310320cac10184d70542233448e89031246165c12182d90e860e32150c06300d6005400e80170baa36bc40c832b0406135c1e9803f070e24fc15088ed12d6288411d89d30b321d0e0f986e90cca1f0c4208799104a19b414b88930ba50a8600e80170baa36bc40c893f05a20f4c0e382a118e2234a150c01d002e17546d78819127e071c00a864b0da2018c035832b04060f4c11d82a113a61ef4433866d13310a860e384d7002e36bc208803b007200bc01e803f10fe25bc0f98fd51d923f646fe8437086a3e247e8812101720a840d08767109e1d0c4b1846500c1377e0f985d29b5f00e401e83a7137a228448183bb113d26f615d828890330f4c2ea803f070e26f43258819119a2474481823b0d9a21f43de886710ae27e243ec03b00720e4485a81271236159c0d381689033192c1e98411007e0e1c01786d1103224c44a2887d119e090c16989d30b2e071c3de886710261e243cf85b10b66099c1808305043e12441528d8d82461eda40cc3d3007e0e1c40c88ed12d623a64e987bd10ce215c474481987a6071c40c88d305a631c611e838d0f7a219c7ed88e49033071c2cb803f070e0f4c2008c710da2192c333823b04aa1c4442f88571082219c40c878f10721ef42d885b304ce09b430c89d30bc612d44af8505053e1a6212ac23b038e165c368864b0ab6095467382d313a61ef443388130f123f6c2d9826d097e26ba673c95f0ac6258a39ec73d0f7931c651581c71f5d26f601c803d127e403c44b493f87a6200e2ea8039007a403c01f8387112a227c45d89d30f7a219c42b8c708bab17543d5c6db05ba200a2eac06300d600544de820309ae00f401c8bfb007e0e1c2ea899f0f5624fc67383bb119a24b449183f703e63f5c1318e0c99cf00ec01e88951192225c46083f703e63f5c17f8ed4927f018c0358015040600e401e803f127e339c3728d8d119a2474491866704760fdc2cb81f320363f5c70685ad04be174c89f82969b1b018c0358015040600ec01c803d1b1a23b451083f703e63f5c80a8e0d1daa097c17e9005087e40326c6c6e50c96018c0358015040601a40098011038e02b408983f905a21b4401e8feb1fae3a14791833306023f9428f843f051e3f7228fc5970f461e9c42087cb1032218c42685b30e221aa428f88e499cf00f447d892d145628d40e38f64927f225446488c107ee07cc1e090148f5700f401c8bfb00c601ac00a820300d200444a288ff12a6233c44d8643038e199c11d83bb0f56099c05683fb1fae0a3c74247ab8776071c36686430b2e1e343c888510f96205c431883d0b661c4430c855b0966095449c45d580c601ac00a89bd0406135c01e803917f600fc1c38069002600441e983ff015a044c6c6893f0dca17543d583bb119a248c333823b03e6339c78f8e7f1bfa0654130912099cf08ec333825d04c644846f581951bbd1eae008806900c602b401d803d112a225c46081f30f563c7c73f817b034e3e223d5c2f905fe3b4c71f8eb1087605ec75e45d5807e0e1c035801500c626f401e803917f6080c26b83ff1b1a0f4c2ea88ed123a22ec510823b05a207cc3d588e991d227623d5c6670dca217c42e88571082214443387990f56219414e8daf068123a632586d10e22156c2b182551371175601f838700d6005403189bd007a00e45fd820309ae0ffc6c686e50026044c0088069015a0f4c32186cd0baa23a446689230cce07cc67390551082217c4fcc9f91225415611d8597007200fc3cc8825052e174c12f85ad1c1d27e6388855b0ac6095448748e98dca00440348063015a00f416881c719ce23a4366859713be3f6c43388430d52143c4fc48e985a21b940f988e89fc7165c409879f0b620c042f183630e0523a6366859711ca3f6c43388430d52143c4744fdb8d9a190c2cb88130f3e215c2d983050a421c427b2c1f307823f522eac6e5002201a403180ad07a6135c01e8895112e230433381f319ce1754638cf6511611756168859710be21744208851104a))) (q (q (ReplayFast.packedGroup 6 0x20fc007477b907e1dea3a8c83f0ea11e6e41f879a8fd320fc3f44733909e1cca3ecc84f10591f4642787d08f07213c3c147cb909e1f623d7c7cb0f5d1e9e3e587a68f231f2c3c847638f961d8a400c81110011fde40887f68fc720443f14817908245da0d8c84103611d2642887488f4321443d047f390a21fca3eac851102d1f263e487d490631f2441847ed8f921fb2417c7c910ed1f6e3e487da901f203c417479d901e1e723c2c80f0f0920ee40788748e632154398472f90a61cba3bfc8530efd1aa642686a8906f212c35447cd90921aa23b9c8430d51186641e86188ee320ec30c476f906e1862227c7cd089d06c63b981b08e931dc40d847478ede06c2030c74900c11d063a380608e7f1d0403047358e7e0182007c735001d1cde39b800e8e671ccc00747318e62003a641c4670c8a1b4c2628091050e06f42d947c78f8e1f2c4388718933f19742cc9148900b15cc1f9812d071e1a9c1c886170d46184438c886910b620142a445b18b2e16c22d9c5970b65147e329851e910b1c144cf48658e0a320a419c5a11065211e27f88848e8719443a148398cb245c2412c7092179208e38291688ffb1c148ba45d7844a175a3d8c22322391e662cf915c8ec300ec88f411980960462392c70922291c8e111910a840b01341024207809a081a105c04d0415121e02784868e431c14390471f8e0a1c7a38ec7050e451786382871c8bbf1c1439245dd8e0a42a2104c04d0411079601e81e48aab1c1c2aa45538e0e154a1d2c7090749156638385588aa31c1c2a845578e0e155a0ddc5a50375176e2d085e0822b012c08a41178096045a056c0490159029e01c80a6820f00ec08341138096044a2dec59f0b7917062cf85c08b8716842ef45bf8b421772272c5a10bb5078e01e81e283d700f40f541e7807a079a0f4c03d03d111c601f847088eb00fc23a4473807e11ca23bc03f08ed0e76384839c873f1c241cf43a18e120e821d1c70907450e1e2cf85be853b167c2e1429b8c9e0e1a145c70723110676026915a81cb06740724241876604b487890b4833b067430d8e84833b2e7c3948b77034e3af2072c0e50c522e745c786e7159a19942cc894b0ce62e7c1fd85750e523b4c5bb886510da21ac43788671082214440888130f32209441c87fd0ec209042e88daf08f211ec0f7828b1d7a06a403785ff045e2e643d886430d9a16bc30c845d033a0a6405484e90aee160c5ca84cb108d0676566828f0c52189c4a689490536042c8bd8535033a2e5428681270aee156214dc4790c523b2414d84e51d1e1edc2c380bf1cf10a6e83684e90f6e02b405d807d1c650a2e4a68949053a0a3c5c3850f0a6a042c7648ea909ca4292120cb9d159a3b4c43588510ffa21b442087990e5215d41fd86e71cee12342e7847d170e143c29a810b021a0904106821f04420824801424188f22e74332894d1292090414d80a9015605ec27487b70b0e3e4a120c94d12923b241208ed481cb03945ce8b8f0dce2b3433285990516174c411885110d63b4c7428b9e9da70fec2ba8ba885173b4c1454e7f8e0a39fa769ce85173e1ca45bb81a91d7b11242258d1b8782103a145cacd173a19942cc8b8f129601bc1458e85173e0fec2ba8ba90e5221b45bb88410f3220e414e85ff045e2e6432187b10532186405484951a351ec611c824304762da453683bf05010a76828857f0aee2e1c769904e8517252c0378b9d159a07bc5c786e70cca1664145828d051e1ec42ff8b990c861b3414e8b9f0aea2ea4432886d10ce21044098825107216bc2e8861908ba11e424a8d1b09ce02b42bb807d172a133c423c49717011ec65ce8b8f0dce2b344a689491e2e3a145cf8575175239dc43588510ffa2e1c28791a91d92374c6ea80871d510a76382857b0e3a115c35b808681cb3af456680e5173a2e3c37386651d0a2e7c1fd85751752448489388690c2e02a442d84570aee20145c38245a16e2e52072cacd173a087c78b821f171e1b9c3328599129a25242168e85173e0fec2ba8ba91cee21b4435848d08fa210442887990ffa211c5c386cf0a1e1aa429a91a901ca09063db836b016a1ec414e885304820914397c72f001d3c5e5ce8b8f0dce2b344a689491d0a2e7c1fd8575175239dc43588510ffa2e1c76a850f1d92042c29a4ed5a0da15fc2bb906b1da7157c5ca4ec98186022275ecacd171e2e742e78e85173e39de1fd8e769d0b1c143768e7f8af61c7273bc6e70aea2ea443588510ffa44c45c34089891646da043c0ad010e022431b445789de13b422b84869c7f121c2d184590d913836317862d011e45126fecdfd1f4610b47cd4dfd885e10c48154ddf82e205ac03f80a69b5f198c2e94d658db2167c2de8703045a224a638c647038e099a5d4c66513f31b8438c49998b4a18bc0f382828a3f0af428f493fa14e3ffc2d6909c92633f142d68f8e91e300942548d6491d309341e381410509224e1c08702910b19b424e84ec90fb0ddc03748198de218041bb87029007012c02683608f7b39dc78b81871ed51e3e7b78f1b030e39ea3a1c66d0bab13fc34a451f8cda473a031c37b063d005e00b803b007a470c03142a587e20fa44a942a1913622541f4889e84ab166433286e91bbd080e460889b112a227c2cc86650dd207cc121915680c7007400b85d51b5e0a844cf8063119a) (ReplayFast.packedGroup 6 0x14cc35880a90fe22e544cc8b810d5643bc5cf86d917322e1c321856308ce1b2c5c7865b0e2a16ba4ccc4a113311b2e36c8b990b2e1b6c58d8b870d961ac405487c721de2e7c5c786e30a1e3dac5b490bd170211dc2b184670ace42723f8d0ef1fc62e7a299c0a90f8e43bc5cf8ec101521f1c8778b9f0e522ddc05486711296253c3e387f1172a2e1c5c7811720f642a45c085630c92143c36790ef173e1b8c3779015217621ac5cc8ff708f214cc3068ced1a5205f438c50a989fa15942c9507b8dde06a483d806f0bf61c0a80ac50f0fe6467429190ab08ce2e627fbc6ef1fed1fc605487c7171e2e1c8778b9f0dc619c437785110abe40545cc85970c861fc485d8b808fe313f424e84e708f214ce36785330ff61fc439c90a8a1fb0ef439250f388aa11c2877c6f30cde17823e3c7c70ada15ec2bb8b9f172a3f8e5c786db0db22c6c5cc859721de1b8c7f150ef8cce2b32875c659014a1342871c6d71a59436e8b185348f8f1f1c05450bb88ce19142d7c6d30a1e148c3fa87ef0f6a1fe42d785330bc611e42724ff78bea170a3e3c57b173e1ca45bb857b173e2e3c3718577172a144c2b68b870d9e40545cc87c7173a2e023e3c56d0aee2e545c7857b173e1b8c5c390151732190c2cb855f0d9e144c3e3860f0a82201c39d87f31a5a218485d47c78ada15dc5ca8b8f0af62e7c3718b87202a2e6432185970abe1b3c2898ff70f8e1c445b4885d10ae34b48b690b3059e150c38c812707a60f041cf4ff78ad60e9c27e856d0aee2e545c7857b173e1b8c5c390151732165c4a7894b0b0e436c1bd8b1b1fc73fdc7f150db893a1bbc3388703089617ec03780c9019e13ac266848508e540562af86cf0dde144c2fa85c3215611e43fd90150fe21ce43048613215342ec42245c389ca170c30d8799215142b609d90aca1ab06dc0f150c18fee218285ec4a10aca04ec2ab50bb859e1b3c293871101f60e9c17a90d1163542ae37785f50e060dfc299847909ca170c30d90a9a23a06cc2de4801900220da853c2292239401607781149f5f021c2754f6b87e60b4c38c884510d12e76233847a8217021405640a98152401408540a9a00a02a45ce8b8f214e2e7c3738599129e252c3948b7706f643a483d8b1b0a063dac2c98ff71f5d429e80280aaa0f706a4874506d846a180a82ac24d074541461e283a2a00b40145bb857b0e522e7a815c231070140562898533170e1fec807d151216d40368ce8806a00b2e740548b8f0dce15b42cc837b163615ec5cf8577172a3dac7fbc513170e157c368886b10d21fcc69691510e72149c2a082f521dd3f8e38c83fb15993f5e7c785448f8f0fcc3e388048217042c5c7494d894e36bc35c894c848b1914122447b8aba11ec4de4fd183c20c827d7c56717293e6e4348f93a2a226f27c7d12b0e213e2632587109ed73b4c5664f6587820e72427c2210426213a791c02501593c5e27e849d09cd3b5637685e09d9316bc2918ebd8fee206a054c0a91d7a2e7c760c575171d3af62b68daf0d722e3c2b88b95094e2532054c0a9173a2b344a7894b021a2e7c1fd8ba910d2454428184fd00de2e045c78e85172a129c2bb8b870ac63af45cc847708ce162c84e4ebd8db217fc38186b90b161542742c5130ac22fee24b8540933315942a8494d8ace15423dbc21d0f6d252611581ea8ba308cc301447d85720ad4037447b8a46115e3f9880685331d043ce82b2848b119c2d741f18c861c420f7c243072902a65c780a90ada042e2ba8b9f01571bb46d740a98156186c74280a881cb15ec6d740a9815603945ce8b8f159a2e7c1fd8ba910da44948c9810b159a2e7c1fd86210c361b9c33285d108f213ac054872916ed02ae055810d8ce63a12055c0e5159a2e7c055810b87f62e745d4886922a221b4892829f171e1b9c332894f0e5226645bb84790b9e02a48908457170e185c2bb824481572b345cf80e507f62e745d4886d23262e3c33285990dce174423e847b08f2174c0f781f110d64674892894f12961ca45bb80a908ae15dc5ca80ab00de0ae475e8a6d092a192c11d88168157449414f8949129a0ad4536864b047645ec40b82990216043424d80ab17f53af615c80cf14da192c11d8817092e2e042b584d088af115c274c62909d102a614f894f129602a4064829900de08ec15a8a6c81cb253c0724e7788a2121a6d7c6730bc1369685c88209a7f15fc2f04bfb8e5e1cd24dec497228126663938e7691e31b547f142038542080a044c047011121de38490ea90eb0fbc85d4241847a0902043c049010d219e2cf899890b7006447847ff8b321ffa42ac3eb2345200e40191a690a71c1c85548518cce448a427c5991b5d21361dc8da484e71c14139484b8ca626f2424c65317f5210e118890490830b8c69f483f8cc244ea41ec65922a520b60a08ec0903f033c87e45af8b2e16ba080c033020117462cc85d0839700d40e541cd806a07320e4c035039111ae01b846a88d300dc234446d806e11b204bc031012d024e0188092812b00c404a409980620262088c043022107de02281f683f301140fc41f5808a07d20fdc04503f5040e01981028903011c240447f808e11fa241c0470905174e2cc85d28f17216c3c547f190b61fc240ac85b10291dce4338772889f219c227474790ce1d1a408c867103d1fe643387f8801f)) (q (ReplayFast.packedGroup 6 0x12c026921c997332dc69a8d7905fe32e2978c0b319594bbe143921b05094b7696c8dc7091e374a6dad2dd1b6a3512976c2ff24054bae3ac8102a5d30314973c07d01594b9601e8039050d4b8e05c92e180ea024a90dc59f0b4a486a96fc0c3016a32b265fc2ff169132de96f8cbf05f232da96fc2fb05fa34e296ec21b042a34c296dc037006a34f296cc493092236fa96bc0b90182321a915c75724554b5606482caa5a70c5c96642af8d020aba968d2d11aea08446ad52d1843e08546a352cf8d1a41b259bcb31166e119c59752cd8b3e169495552cba1c21e7a964c5ad1a394b1e023804319c54b1630b8546a587167c2d2822f03cd3b2632284671d914b062898542a57f0af434a52bd8b3e168c239486780d201b406880d710cd4aee2cf85a120da174495252b98b42168c24342af851e0aba95bc2b7046a1a4294fc03b253d4ad66a28ccb05fa361a959c59f0b42310c62385e518894ac62cf85a100ce180a957cdd30d0635d2956c20506b94aae11681e6a5531b542d68300a54f343c68382fd19694a969528d0f085a342a952c42f08623572951c22504094a8611a8380a53f03a403f9144a53b20348cb838ea53704e409a802ca2831b748a052998cae435a94bc45108e54a5625384eca527089c10352918366078a947c2e904a20e722edc5db214e1392946c29d045e435a945c65508de0a72944c659050d49fe376927e9fe7035406b84469c5738ac7f9825f20794a1e06780d7099d1a2e063810a8d0f1a2c3438636a50b12842b2855490b31b1c42c48538c6a094412988528bbb100c2ee41eb845a07aa941c6690bee1a3a940c6f106b542c6742856121611a668d686978d32186c34b4caf8ca232ba93fc3ff0e3d49f616886eb0ee549ee7cf8fbb08263e9a42cc559095a21626bfd1c11afd477e37891dea4f3195c14252778bee13da8efc70923bd49d636e81e124e70f241905271840a0d62937c4a709cd49b611582c2a4d7043c7a0526981ae0b0a3e6c8170f9943be2bd90eea4cf485c1688f6aa4cb1ed440452638af21782930c22f03d5497e38286f524bb0b6c364525b847a0e32857c4fd215d43361fc90cca4b30b840828322971f09345c7525782120d6a92ac6f106e6444a8a0c6572281494e9278114a4a3180400b806ea49f03c407982938dfa1be436441f5852607d2926c2fd0391492e089924981e603c436452478046491606380aca487455c30144d589aa1884266524185d209441d1475d82020d9c3dc875a88d3122422681030eba11a291fc7e709e93e5e23984710caa3e5a910d2210e7d48f6311863509a11e7621481a08e830c5c08344ef8dba0a72274c4e909dd0abe3a0879d055d0f961f283d707ba2daa91dc4690f921d4a91cc61b0c5213423aec7c90eb948de24691c0a46b0b6c90a52338dea1c821afc6210c6a0a021abc35f0d760d5a908c0c5242148c62dc8472a45f03d4364522d836e079a915c101000e024a914c34f068a1b22913c42d06d948963bc874f0125488e06f8102a4431d5c081477583f21dfc3ba521f866606b40fc521d8d8a1adc1ae521b8456079a90cc22d03c9485e1688365060148563788358a42703048db4cc3806600dc661521180fa029a907c56b21d5483677989d28fd7203c3f5520b819246ec04352098692045a903c741101e17ca902c5130a1e3102901c1ad0391295613b81e494a70324161484d94aa21341d683b714a5480616e9201073e1bc420652018e120b7436d83a30c5e1b228ffc50f0ee506fe16a81bf060947f63948c04a3f70fec8fcc6670e3147de0c38e7486071e8418151ed87be47b28fac2d12245451e3679146a3e70b8c1fe839e9f131b3c7c451778c8a45da8f8c2d307520e3a8f7c497098947b608786eb23d147ae16783a2a02b04b480a51e986ca0b4419f51e786e647128f2c24d078e0e7280ac3ad07b240528f1c24321694786202871ea3bf0b8c36451d585c60ff41ce51cf838e1b542d851cd87fa0dd41e08444a3970ec44e951c585b64422365c3bf0d95470e1ba8444a35f0b9410251a987de090c86751a78c161c428d1c2db06e60c828cac0b90131464637a84010ce61c7a8c6c2d3231304b41c95187838e0c028bdc5110a8545de23385b2a2eb07841935121881a44828b8c3c50e4944861e29120a2c308ac16550db83e6461a3d7d1610c6d1aa63d786a89fa3436c8734d298dba3f4238ec3ff07821c8438e86bb1a5145a636e90d69fef1b647fb51638c261502893c6d10c96449a8aec6ed0e41456e03e802ca2af1bbc2ed50ab8db242aa588c6671621454e06081a0a2930b443689122a28f192438850d185b24342858c6491f1d215609688550a861844858514183c216f289dc6e5100e1cec696886f0c1a439a5d4cba9228e095289ac6e903e60954898d1950679449e1dd8710a24716643748d2ca2430b741cf511f87d62f8288ac2530741444611e83b32321442e4008534a1a30b4459550bd8db6434285dc5130a2230e283dc10f0dd645ea82ac2d9071d4056878838e9fc70fd41f58adc9ed71e9c3544ec1844e0822694c62b07392e5630b8548971f078441e4b8185ba0c8a5bbc3c720a92c6e0f087f18cae0a723e3c23d05a60e4a38ac50f0a451b2e126839c8d5712842b485568b5f0b743644533849a1c92054c0a90f8e43bc5cf8ec10f8e) (ReplayFast.packedGroup 6 0x131e01b8031098d4f8601980370a554f7e6b79158a78f16649e347378f0a1cda9eec12727b7129c2bb8554a7b304b49d991a123e1476e014802b23b54f5e75e85b2a7ab14ac8f780fb0122059a8e4c2d923921bac779467988ce1b4c2cb84970aba18fc3da87e1102e091433c84c0a3471b6c8d153d381f6149a41bc5230fee20da8f7c55d23dd4f46015846f25190b9e173802ca79f151c9e6c61707214f2e22e8e2381f614aa710ce23097238829e4c7c10a8e184c69653c78dce34b289fc297227e174a9e2c5110cc2090c31f93b31e7a1a7c35293c0a78703a408353c1900e203469691970c2a0e529d9c55d27653cf62ae84971e794e669cc813ca77f00f401c827ea77b04f40748170a77715e494253b188e213ba9b1c4fd268d4d2e014813ca66348bc09e51758dba45d2712d06b0976389289bc55d27613f362cc93629f57033c0534f3da26e4eca763c23105853a6e7398f13032a3ed2748c0ef266139c673d8f1b032a3f32726d34b02fe05ec74d4e3d9c7a3eac78881951ce138f67488f3d0306393242cceaf1d8e065471e4533878614ca429c85310b20e8a2dec6dd0b794ee635c8558a76f1664374936383e64d8a9d8c6d308ce4ec49d9c51127654ed63da87e119054ece24b8546a76349942d953af8c3618a426553ad8fc213129d5c6ef0b7d4ea60b880cf1bbd432e74c8fb302f63d122dec65521ae432c2de53a783b200b2229c45308e14e96206839ea7471b642fa8ff7055716f42e084510caa11c2154c2ab05522ada9d0c22704094e7e89b85469f5f18ac31786351f5d0aae15582a316294e762888546a737035c16642a9855229429ccc0250a394e5e2888844a1970764865528d853a4a340f1539585761eb63298694867b090c16c81f3067a0a5c89287aca7270fac5c453918bc60a7c34b538f8c861b342d8538d8ace146494d85530aaa146c9c5c4ad0059146628c84ab0aa11bce01584590de54e2616e8b76a70f141c03741d583aa1b1c2a841d58aaa154435885190642075494d53858cda15dc27653838ca64e061268280a48349045bb81e4a6ff0ed4151937d847631c29bdc6ed0e3d3f1e12686531f8d4de627e849d241d4dde2b390aca2cf194c2539166a6eb0b8c1d14fd7892e15847eb50ed8cce090c1f888170f8620248768394902b18ec2f2881526bd4dce63893718f22218a9b7c5910d2d44c637481f322624d7e2f28254a4b70b4c1d7925aa6930b8c9af530182424c023aec1230eb938fe0278e3ea25f125c897424f879e093a38ac6cf0e2943362ba90cc90ab15cc42a447b8a2211ea5cec6d317391bce33786f29a2f012c68b527386de49ca137c12304dd4bfe05b92fea5db083c97652b78ca64ada977c1210205493610c924c971f0f145c750a98aee42a2227c59b089d1d262ce8748836316740d847478b3a1d1a18dc22d0635480e107920290cf1874433528b8c3a4bba91ac373246929561158a54909f1b8442748418de22102887c455221d207e118881e84e71bd41394b1b8dba2c6a00ec61f00391ec60d987b08e4700f439146f38de6176a748c17b02fe3a42170c2e126911ff637687fc849f1b740f0883d2516093c125802d05c20414193536d8bfa0a6c334931909c94dae86f8718a4eb0b6c1b79274a6d317f436c84f6a6cf04fc0a380d8a6cb08c40375363908a1ea419e536188e24ca4239535f96ee0b0a8b4c1e322d207929aec2150b5a06b40e5535b8db216f29acc66d05954d5e31084eca6ab194c34953538192042a9a8c431034148c60f2802b24614d3e30d862b05014d363cd8768811b08cc8cc408b811a022c31b534b9e8e060c72747998f3208129a4c2df00594d1e24e84d0a68b19b424e86510c6d471e32484970ac213021a0c2d90682471c1c645af8e1216ba9a1cb7722064d0609b81332289211e3288847267f032404347158ac61c52939c2db24e54cee2cc865d22b1433699d90cca67b0b741de90bca6771d8c43890e6a6730b8c1fe86ca899b13342688655252d4cd617183fd26694cde41090050aad4cd61ba835aa667123c23fc44d08fd4cc61a48112a65f13a473b9319093a19c42764f9788a23e5a996d303090d48be07b922ea65701cc0588094a65319542de532789221d12992c037091e1d12991c6fb0dfe445a990c7530fda13d298fc075262d48fe17e836c8513470491f427f84fe188c144531d85c2442298dc1e32532079a98cc45108e14c5e05e84bb01294c5603a8094a62708d40375311844e0e02987c5fd0c9e1a42924d249022911fe298847e8697039c08a434386960d0c364530d845e43fa91bc047246d48ee009801b00dd0bb60db82ec8633004400c806e86130c6418486c8a457122c27a400d8e9a48aa003c00d000e12fc91d8094a61712fc04a530988a611d2264c4c908e10c6e18481e68617041c185831b0d914c1e281806ea60b39dc981c6710b7d020e0909222810302040418636a60300cc0d087650ece1d5c8e0800302054a461119290a2330d4c88c52218066488297fc0730976025a95fc653257d4bf601c80cd00dd4bee1d483d713a54be632785ba88d3037c290846884df037c17e810084cb0994305826e8b6f16dc88d482181e6045240ac5b1102a2082210c4211ac610ac6bc4421884210946ae52f7810a4512977c62f25dd4bd61b992cca5e7)))) (q (q (q (ReplayFast.packedGroup 6 0x52ba885c2d9021e1bac88554b38ae23a12a58c12d295f4ecc40487b50fc252aaa56c563048a46c438853d58a224f522edc4850bb552ae23382450cfa471aa54c4a70ab1529e3448636a8c30f2ca30536b806600dc296533183e62e6a931c3cb17bf069c2224bdd8ace431a5ecc56b014a19648e44bd38cd6498a5e5c6510ca62a425e1c56f26d641f25dcc96f17ba1c9c5e9496f92de2f645d5c5fd25f125be0868bdf266225ba56dc44b12e30dd4207496f821a2f7c321872917562ee42ad8bc30d9e25bc4b8858d0b162f2c8d686e328e60e9c3888adb10ae42cc8fd54a58cd6528e376926297732ee45d5872917a704345ef4bb9978625bc4b894a30ada15ec2bb8bdf17a61c9c5ee85010d3246b42fe874317b22e745dc54a3a9462f7439380ab17bd528e0d394a18a02164aa4fc5fd0d2d096612c84c4a6b326f49329176a66315d45e5530f890e139a934c2bb2865466e32785fd261e1a3c8cd87029653194c594408b81164cc2166c0d30599410e01081149b73021409e4db785a21b5c422434581924d6499f4315883a10c48218315022e3d3c0b9817b29423dfa18ac41d085241e42179063082210c48218345062a0f3c118819f1b6e3dfc0a892689b6f36e46db81731e9e0d3c9245269a4d2164a1a2c2310702527c1a28f4f02f652869a98ea2868b1bc41a2834d1005527e3788db91b6e3dfc0b98f4f0dfe4922a4ec18b1e7552562b39494a93713fc2654da59b4a0952a4cc1f3181d525e20683a4a92b04ec9ed5453a24e0eec0e3945310b9524e2b88c00a923361497145d58ca21752a47c497102d523654581c71675522e1d883ad16754ade15b92b6a7fb12449fe53d18caa4f429c2c501270945de3699176848b1b4c12251cf8c8e473a18dc1b70635474e32391cf038e474aa44c56321c9521e2af8563184d25362bc894c8c0f14442af91630e22181c3048d2d100e42daa42c5110abe4b128b9c0a522e54726282849f89a2135424f847299bb043c66e91c8a90713fc27354818d520cfa888c64b22211c862028720a8ff157c603547d8456112aa3dc5110a1e312a284c3cb0a114b161f592c4a3b30b648ec438d84860e329f8c12727e1114622884748a93430c8a88548a8f319b427547af8cda1ebaa3bc6430b65433e2cb86450cce090c40b45498a92185c8675475834e42a27cdcf9b0e3151cea31844a895348447d584a909d951c62809466a8df45442a2546da32e21c43e2873b0a2615bc38c860f0a91519e2b39466a8d719b465754698ace069c28094678aee164aa32c6210c521a42a31c7010d2d51860d3844a84f309c413c8636a8bf103c223545d881e110aa2dc5050d2d516615d86531105515e2b585050b2520de2cb8467106d4e9e04f84a309a111be32a914b08de00b293cc24d24f111be23784ca9f2715c47c987fa8dbb1b749d353c98486463a9e0c23b054e09a2423c66d108d4ee600d8106a58b0b6409693c127924b12284c2bb22de18ac284457d8afa129c9dc8daea8ab194c348518fa1920e32888c3b3222243268c787108c2715c43094509a72a0f3405285092192212a355c11302321aaaa29c7a1060144ee2b9913b0a850c0e181885c8b87435c98c85c2a8a3098c8f752b7845a4d3c95b516390ba215c696916d22c5513e8618739234e0e32962d2c507295136175839e9de740342a1461387d60b64288812d2782152430b86131de6433a9e0c3eb05b204b49e0544b8e460d72a24c63b054e473c8d2d1a518e1139637b84e4a88f0b4c18251d1838e473c8e88304a5970b4c11e81c707264b2c182544587e6496aa21c3f32886496c3068ef2a8870fcc2ba86a510d21c62a20c79906b950fe2b98f9b23f550f6696943b900e150222bc52708ae1502a1cd0e110253af623382451d7a1c52a1bc1c71fb54ec61d993b11f114e2e096855f216a1f148cb873b10c64e2aa1ac2bb088d4e2e3888609273912ae315828485cf1b1c17384ab0ab112b628c938b0aa104e609c84ad0ab150ce3298284a8634a3c102542f827647ce1e091f2a85b037c3ae542ba80a21728c4d0e1231150a60b5817100fe04f2a13c225058d509637a840110c9478e1f791e2a84704ec5bb42e785ca0b9aa10c13b27114ec68c791aaa74f4ec49d34f2f8c6a155a744cf9d1e5e05ec74448358b3219940f98834a83f049c9d953cb8cae4f2a9ecc3d927b150768a891628d4b430c35248338dee20ca423c8470e8536be2be8daea837028c16146a58d4a2112a0cc65109fe4d1aa0bcea11e9a05ec7de541589fe12748754673825a4eca2eec6730bb94ec601f803d05394e9e9d393b0973b14445ce541380ca00b2355c51b0d55504625084d0a81f04ec1e2816ca81b128490753cb83c213bc9e59174a3cb10348f2540b95260a8c57a54098ac6157c614540788e6134a872c2d90d9e4392272c67109c934a61e78d28a80b1b3ca0054038d9e309461994018a1e4f1a352c6150d4a0e329ffc4a70aa9439628790e4a7fb16b423553fb8abe45ea9cec55f27394fe608a835aa51b1b64946505185ba41429fbcfbd072e3eca9facab30bca2ad29f9c6ef09c94f5623393d4a7e34f4c0b553ef830e3aaa872c6eb21c94fb6870916d075a157c8c553eb8c6a0a0a261c49709854fa60f9883ea7cf4ecc0bc89bca7cb06cc10253e3878a4dda1c3c657070d) (ReplayFast.packedGroup 6 0x4cde99b81350d5e1d844d484f6a66f1abc362813507960c84312859f09ee543c8f8822f261a490a6cfc5a50b46367a96dcb5d0bca2d7a4d4d3372439219e6e48dbd0976321209ac8670e5604d2433c9a906e626a409a92db06ee10844d589a70c5a167c30e951f00de219c95e8d7b250e4abaa8fc9a90b3e168483653f585a60ec418052db96764b34210859f181a168454581c720da351275ec15b099526a609a832b2a1a47742d085a30b3e121c23985e30c4a18b4a8f89a927ea1894316859f0c3a132c6bd92a50b0e139a6bdcc0d17ee30045f686cd1d7926a62cf85a10c0608bc2d1847325b6083431686c30b22162c2c292bb0aa230344d48bf7180e157c6c18d251b8202fc0928d7aaa3f168c2cf84730c5a1b0ca8f85910b16161495d8d710aa251fc5fb551f9ad218b430e8d6b2a22132c6b884b92a331cac5f655118b42168c24386250c5a4fd62bf84e6a66f08a40ce51f18b3e16840368602a3bb16842cf85d12a19367e94d828a8bcf167c2d093f48843167c2d08c0d0bca303a20fcae9054e2a2a1c5c4211a2a343c20f8d0a84eb167c2d28275060708ac0f24135860604d42cf85a10bce543209ac30307162d8409a8be10d8a1abc1e2832086070c0c1c5ca3b026a2f84a8c8a3f0c4a18b4362861d05de0e2c9668377268630442cf8c61147e28ec316861d156e0ed40e38d39188e4af469e8467186a4e1ca6945e9838e2ada1c5c13517c25464608859f18c21b1430e85a12a1a178c2e892bb162a477455b88e916ed04d6a8c8c110b3e31842d08c630d6e18b4362813507161b54169950d2a1e0d641ae83d3257654442c691f1188e315499b947b278e1f021c5c1352a1a2d841c581352a32304436286af0bd20c940aa92ba8bd316842cf85e6871704d42cf85a10d8a1abc190838b0bcf08bc301438b8d5e04d435b8702826b04d4181c37316c104d62cf8c612a3230441d683632a3e0a7c2588ab705de0c0c94592cd046228fc51d86c30c5e1b142d285a3107a027461a802d026a156c0a78cfb0bce058407c838b0652362a2f3c59f18c2190ca8c8c11075a0f64a7041359b3e158462e813505150c0ea8f951906e60c0a258c2d30daa08f40e38c710bb20c02181c59f18c2168463184b10bce17a45b082d3103e08c41b18c11075a0e0c51c8a3f147a28ec1e882572a42210c181520f9a8216b46e0430384ae167c630864305a61b541b18a39147e28f451d862d0b4a168c181812702924a6c62e920f19121c446648d250172215c09090e123820e4c3a782490125483e51f8a3b241d0c0e2cf8c610c861b5451f8a3b0c5a1b0c0b4855701f63174181920f8ac230d49c3920eaa43190c36a855b02ba0544388830310ba1e8495492bd292334746408cfd01720484a4844b196c2207c1188363182228fc51d806f0b3e318436a82d3075a474c55b85a118c618b406b8b150cca0f5c258920f1869547ea8f95191822167c630837325ea2d84a908ab70e7a2c52a90c59f18c22d8436a951918220eb431686c30c5e18741418165014a05342ab8c3518ba31542b890b0aa3f546460883730b3e3184317861d259a2d8414083a91bea2adaa8ed259013a4512a8dc5a10b3e174422555198b421adc312862d0d8a167c2d1951306ea543c1ae860300da545424384eb2a2f16142785515a08602b2a89c6af09ed4bde07792f6aa23049c0968c5d0ace0a2aa87c59f0b4208a4301550d8d6e1abc3814d199afa359c2158d18aa170bec17e8ff0a89308eca24550997ee1cac62355078c4618ac348479581a63b1a3c5c78b0f294d5e30d9356aa0b1ca439389a0aa07195c2fa935a86070c0c3884a7794ee540c53c4a778ae229daa81d0c70d7229dc2ba80e514fd5406300806ea30719b40278049093a460aa7fc5e5177153f6336862109b21a3aa7dc5f727e542e632590b8a61b00f498654f9844e4472a77d49529dd53de2ba89fea9eb1594a79c4fd09a953c62b393daa9df25345f085751799262e3948bac8afb04ec2be41ef87e647ec86281ee931326244c5806ea5f7039c089473da5f61cf49bf54ed8a264f1a9e6d3cd0d3953ae24e84fd09d553a61ff94e78af64572a72c6f501c9538e3328ef6a8db08c416351b387da439288ac0ad021644522a4c1751d450e562b7851328da15241ca886923655316a62886ca9c30b4c368918ea9bf1b8c2ba87188683043c1a050e38a22438a2c1c2430b05130e3248561098546068c081a0a9bb217c3da91cea9b7191436685610e213bde1f491d903e63bdc14b4fad845e0792128c2e904a20e9279bce951f5a05ec7a04e8d9d1a05ec79b483584760a8c41a4d3b838e34eaa6cd16d216615142a1860f0d421c62a6bc07f005948ce36d803d00760c92200c4012465520e24e9482a2f319ac8bc54d587662a2aa69c4cb02ca133aa68c635099515a625086510a0a15a2a67c0c922a953361d3839ea99715cc2ba8c36a99319b427354c784da02ec13354c58f6a0912797c56702763cbc8284367824a06848c08366a70b129c9c254c38ad642baa60c2bb297f0dbca3054bd8cbe199c57e541587f60f9c57142c9a8d650643a19415019e0b222c1c3ef072115662ac85830aad096630b8258a17308ec85c46138dd6184aa5dc51108ce157429545698ad2132aa5cc4f30ace069c2c954b78ac6119c84e54b5824e)) (q (ReplayFast.packedGroup 6 0xb1c6cb8ff30cfa366a2f3c62f0c3a0a042f388930776358a453c367026a1af4380859f0b421694a61843f257a332c433837f06f6079c453867f2a4a351c9988c5e914f04d42cf85a1114d332e95e81350d7a0d9c219843f0e02530c361859f1ab635d46dd8dc7051a2c545878aff255e119c57a85850b1626646ec855f1611229e6318c61173e07cca914893854e179a433c59f0b422c4c58a85e5161d0d9e95e8366883f0aa420f8c10903f347c68485cf1a5d1af62d085a525250d9e1b38701114d10864aa8a3703e623f21b3c367259a0c5c18887010842371c6d48ccb0b3e54242908dd90b1a15ac69784291af510862108367007a4b3418885a50b3e08b40f286bd256618b4317861d147e31842338c3522de4a1c03746bd9b22108451f8c11075a54c45f044218e5610821c5c23127350d9e316859f0c3a0d9c1c58231103e28ec51f86bd00de542494395348d7b167c6308a3f1476168463181350b4a081c35b862d0d8a1af430e86af2a46173c03780d7019e4a1c71f88671869207e1b3838b0e561c04316859f0c3a16846068c0f182217946e38da9103e224c5fb84cf08ce2fb21c5c7010b3e16841c58c0d181e30442f292af112716846078c110b3e30342f2862d0d86162c2c28dd92a121544a3f438b8e02224c21883670c5a1b0c2cf861d071631841d5858d0b22161c26585512a1254d4a04920e9127167c6ba95250e5631821d5d2c91a5d0e2e21886830cfe374c2c88d2e86cf1c0409a86b70c5e1b1430e86af074e0d9c193889300ce01ac11882812a6221321b3c61d074e18bc1b382310502019c01d953106fa21321b3c03b0c3a1c0409a862d0b3e16842d285a3040e0e048868065020a0e2c04d83ab01963834093814b2536134c1b38c0d18222fdc60394af17d90eae1d3803b00ca54c430e862f0716026c14383ab1c1a0b149b343ab8c3a18bc1d38287026a167c2d080c91aae4a7c1d592b50552549294fd49915d1443609a838106ce26ac8864367874e18bc30e83b9075a0d9c4bf9343253e0a1a1b3c62f0d8a18741d1814706cd54de3958c34aa6b318461a8d878da6361a2f4cc610bd22d82a98c62f0d8a54c26abc61d0c5e0a046a38d571a623534341825d156d54ce58e83b116d527d6312862d13e954be2148d8aaa5731140f98b88a93352645bc52cf8b3e16849675529959e0f7c5745527975e0fa45bc55218f2209b2a1cd1cf2872496a258c92f096225fa1d5cab307562f6aa89c59f0b4a0c0aa76cc81097a36faa61c6250c3a10fc3484d979b2e504e1dd83b3165904d609a94c2a53f00e431786c5253e0e8c9a1809d020a451209ac70102694d2663e8d910976366a9a1c3ad077229fa95acc8f1a8a36a413183ad14fd361e32194ac9a871a344fa4ccd91f623f49a0491f98de342c12f8d06871716942d1806928250d9e14382bf919623249a0413586ce247c9529529057e0d9c48f838b25e61b1435789a7026a0c941e7816302be2a2c5fb8d9f28fe54ba64bcccd192e05ec6784cf38452081209ac2bf1676167c60686cd134e1684607952906ce247c1c583a725e618bc30e8135050602941e3816517da2ebc6cf82d3180e536c60094ed10b904d615f8b3b134e167c606952906ce247c1c592f3026a189430e83d115164d040e38d0719e605d40bc8c9b1a86138434a438b8d8a167c35783210716549c606491f86ce0afca9492f30c5e1b142cf861d0d5e4cdc48f83211b0e30344d38b3b1972039c8a292b51a72071c545809d050d4ad659d89a70c4a18b4362861d29160eec5d793431515361e6c38d0f084634526c3c4292a55247e48f83c7026a247c15f9520923f0afca9492f30d6e1b143578d8707a248cc1928149020a057c70694cf123d4a8e112819c9b0f0afc99b83672a52544c312862d0b42168c1e28d870586294c06b848709d5361e11987611a5e361c95a842f16751566035806905850d9e2d085a506ce4a8c1b380d3057e54a49799513026a1adc312862d0c5e1b1430e83590ab24d2420582c325ca4d0a9a4c0d302864d2420545598c5a1b0c31786c500d608cc205934107461564828815502ba4ad46ec8b570ac20b245a15531a6820e8a1b3c36702690afe0d382be86cf187444142bf857e0d9aa97cd711a82097c6444c799aba34d412f8c789a67086410e8d32857f04d435b86c50b42169415f81350c4a187421a86950a0204d215fc35908920afc1024367aa5204d436286af0642112c99b82bb06ce54bc53043678d8a112c99b862f23aa1abca94832108220d9ca97c76119710d9e35795290d8a0c84a89813506562cb41d98da91a7234546bc868d0432366c0608366aa5b4d0c205552b885e35e2a94d529026a1adc3578703007a4bcc312859f0b4a18047d692bf00dd54a609a803d25e61abc40c91b48567087405f82b2aa4f18bc30e828107162cec6fa8a8aaa4b34cc2d68d68a37f167c2d2803d045646fc0f255239a6216b46a955218d6e1b1415b819d123d546e312861d0d2137d61dd8df4aa27178ca61c135114f189430e88a6a66f16842d292a324394b269648d06826b04d41ba8135266e544a96dc59f0b424b6a99bc135266e26a48f885a10c4a18b42d194c3090e045480281a70042546c05683cd014e05a42bf84f0a987168c2cf84730c3a530a3aec2fd0eb9547e01a82191afd) (ReplayFast.packedGroup 6 0x3282154c3750d79079e453817302ea325209ac2a903ce04d41f583f515bd04d609a82a907a618bc3628f64826b0aa409a952903ce0fd415442b9975e0f7456f41e7857e0ae40f342bf826a0afc5bc41e7826a167c5cd82a907a6079c35b86250c5a18742d186af10fe2de42218449074e1c0c2f185910d2a2e7c31d86cd0b1a2e2423984cb162521fe09a82bf959e0f8c154c13505520afc5bc81e711e2317c95286250c3a1cac43f8b9e91e304d415482bf16f2254c4aa83a711e1317e0f386b70d5e1c0c09a859f05522e6c366864312a62554316861d0b46178c119806f171211cc9438b13a95a2e0a478c3ad2a622daa15fc1350b3e0aa45cd86cd0c860afc47883a70d6e1abc0f387030bc618b430e85a316262e2423994ad29a62e0a589c1350b3e2e6c36686430bc618742d1858b171211cca5690af170523c635b86af03ce1c0c09a89550b3e2e6c31786c50c3a16842258b1311e2180a589c6250c3a1a5406a925091e308bc140832114de37d458e42bf85520ae609a895312aa079c35b86af0e06477411982c100dd0aa615488f105720e9c15f81e70d6e167c2d186af0e061a342398c5f16262c3a62fc62d0c3a534a589c6b70d5e079c38185e315ea361c57f48f183ce4772474c5a10b4a089410348a7999e061c64c4893807616942d1808501d200b22f3c63d0c863182154c2b905520f342f3486785b21e5e11e918e8bcf0aa415f8a510b3e2c3c15c86250c3a0f041e58adf158e50e42f1869110cd12c687088f085530afc2cf86250c3a169425882a91f5a1a4420f88671ae90aa615f84b1026a0aa42f3840d1acd179e2168ae88553294457488fb11fa079c6ae8c7905524a9406695012a3512c625883c7057112c615f8ae9026a079c2038d7d085a359a1b3c5a10b4a0cf6114820685730afc19e82b903ce04d436286af0962336c1b392fb06450d9e1b38ac68963079c6bc81350d6e16842d286af06663534103842184521c0a1b3c1350b4216941b3820b1a990d9e0f38d79026a0ccc66d811305de079c6bc80e7196e4b0c6d485cf2572365215cc2b9057e18bc3628ac707622b7c66683a285730afc1b388fd05722ba21ceccd319de173c67142b983ce1abc36283210b4a167c15c8fad03ce543215cc6af03ce1b1419092330c5e18740ed82b9050a1b1491986af2a390ae615c806e86cf0afc47e86c5057e18bc1b383a3075a2b7a1b3c1e70d8a48cc1d6934115bd0cf62d08b13057f04d42d085a504160afc1b384071aa24a7c19e839d075a362a1cec3a70b4204d42d2820b057e0d9c2038d5103e6224c19e43678c5e1b141ce8421074609d4258836703e616842cf8c5f0d8a18bc1d181e7078a2ddc5af8ab506ca071c69a436789621b14317842107460e7414f85a10b4a04d410581e70d6e1abc6a48365078a2ddc5308b5f0476199414b8797227a0d9c12a44b1857e04d431786c508420e741d182750b421694105859f181a526469883c516ee5232210c2bf0b42169409a820b084210346a84421826a168421081f3146a4d021cec2bf03ce04d42d0839d253e12c42068d191ace1a2c1478ca8896304d431786c5292d0e7615f85a10b4a04d41058d470962269c4d5839c896316842d281350416079c2168d48873b16842d2813504160afc6a386250b3e18742d184b1005a0e74545841f0d221a547d686011a62097c63a80d106310e7615f839c89630afc09a85a10b3e16941058d4703ce1adc312861d0d5e1c0c1ce8a8b083e3eb434a86011a62097c63a80d124750e7609a86c523c90afe2d085a5026a082c0f3862f0d8a0e7425885e70782353422583a31a8e18744748141057e098463a45e7873a07cc1e085a1146a04d4210953089630e7409a85a10bce10840f98a35096210d4a9845e78b42169409a820b0c5e1b146a88435087a0e8c9a98c9f1a1204d408c817b19a50e761ce85a10b4a04d4105833d1aa204d420744b18b42167c62f862f0d8a169487e86cb16be2ad40f48d3a873b0e7416c83830b42169409a820b0bce0e9c1c687c32326095425888938b42167c62f81e704860b641c181350d9a190c8c7855b11260a2c802840f19be0ccc6be4893826a168462d855f2a55179e0f38383026a517435786b703ce1c0c1ce824307061684362859f053e174415d95130642179c3328d971ded179e2cf85a118be2ad4a1c8b5e8963103c6a8439d83ce1adc35783678bc61c0a19ecbb903e62b7a0f3c367026a1af4380862f0d8a187445381e71ab636a419e8439073a36ec44995330672365c67792e5009611f219ec36706f61c040f38d75114e36a409a86bd1ab6187431785a1259a3514140825d156a29bc0f98a5083cf229c1b381350d7a1c04312862f0b3e18742d081e70bce0cf43488c63173e0dec0f992cd1a620a042f4433d8bce079c453836706c604d431786c50b420a7c21c839d112612c46318b9f17c21ba433283e9067912c611886c5114e18bc1b38439073a0a7c30e83630b3e0aec1608017235a46f446594130961224e1bd83668bcf079c2f38b150c3a0d9c160801711fa43a22f3c1e70c3a1c0431286911629079e33a886706ce0dec96d85a50b3e0dfc0f3861d114e18bc36285a10bce10e41ce889325ca0ae466583b129fe2f6a665c36706fe229c09a86bd0b423534210806e91271b14317839d0cea))) (q (q (ReplayFast.packedGroup 6 0x36040919226871701d405d8092870b0a3c67e800d1b020ab409180fb0066167c2d282fd05f634f46c88275258607a488d827d1ad2371c12b8d53190202ec02292e10e9e31e48e0428f801a36041478d1d070a0bec0a18d90870b0a3c68e800d01f618b4362861d0b4a168c35783851902110c69e83250716364494582631132225c0a2929b1b82134c52d8a590aba295a221c28f1a3a0e1400680fb0c5e167c30e85a504ea110c0f481430509110e00686c501f61abc191838b851e332a1c2c28f02823472147c28f017202cc6408cab0072012427092f71b8605fc670428f801a3604217828e855b167c2d0820d044208746e38d690d1a180a147c00d1b02048c0d0800d1b02048c07d87670ed245fc3cd81ad1a7a09d46b4821d051e0bbc1b6428f801a360407d82751ad2087409180330b3e169496181e92236371c12b8d53246e0ab46de828f09ba32aa0d6c76722fe048c10c923e82cb16142a84111817e4d42006c1110e9a05940068d6911e2347405f81ad07160e120d6c0d10196320465581ad00e6024a1c5cd1d1ad20e2c640814f029a110a299c70f1b210e2e05f81ad10fd00361c281110eae167c2d2800d190200e403f8a55029a34f46c882ff02823474090810101b603748a2804b19c1003666681110e9a003465580730126095c0b280d70462544c69e82630f2a3642006cccd071605941c281110eae012429980851a7a164468e8121001a040412b826301b636448a2843f0ab133361c581110eae015408080db01ba0454670438b870a0bbc9668d3d05fe36441c580b91997050c68e438b82ca035c1c281110e9a0e2c43fc09300e6042c655438b85de4b3469e82ff1b2210fc0b2823104ae4b3c1c58675038e371c10d838510fe00cc30e81431a3a0484903801719950e161c28d1d11e316440b2438599fa0e14640816502221d3409092e31a2e095c0d68d911ad208c406b8795887e0b0a1c2ccfd0f2a0e1243fc045199a1af46a947958f2a35a443f88f11a2f037c088875702020bbc17f92cd1a7921fe0b280d1007204443bb811b19c2440468b8d53045a34f40ac8d9104ba4bb23cac1650072037c088875704621e54080811b1a2e33823cac5a50b3e295469e82ff11e10e1668e8cfd070a05d465543859a3a33f40b284e1062305e46e1416582ca35a40ce8d5300660114088877703ea08441c28d1d024236fc1888683236d1d7e25e8098870b05946b481110eee06746a981f50e9a0e14640815902b6110e6c8870f1b810e1604881ad25c2026467e94ed028a37020d6c59f0b4a095c12f92191a7905960888777033a354c0fa874d02ca32ac0d68c8100e6110c68e809304ae544c1c28d3c8887059465581811b5a34640ba8ce11d2233f20d6c231019e06b421f827b058506b62d2859f14aa34f40ce8d5302221ddc3ab8d9105fe4bb412b81ad00fe33f406f810102423474220c4410f2906b6316861d1f56132c0a7815b19fa347406f887e82cb04443bb819d1aa607d43ab80490a6634f40d68d1d0242110c01c807d228a036c0b28d9105fe04020b2c62d0c3a09ec0b284cb2421110e019819d1aa604443bb81f50a6634f41078311008a06b468e874d1902110c6c8843f0ebe095ca489195195353b4453c1511b811d7e0648ec68a67012411881110e9a167c2d2803d259a079452a82ef04ae320400692e1023633f497b8ce0835b04443bb819d1aa634f40d68c81070b0e146c8844384c64bb21c2cc8102221ddc0ce8d5303ea1d340a1815d19fa3704a769314835b056445381ad1b2107d66df859f0b4a030c05b80bd018235a46558c811a3a056452a88a71b2234f40d6c25725d90446088819d844e0672088c0fb0066354c02281ad03ea338408d8d45070a1cfc0888dbf017a3204362859f0b4a030c0608d691a3a08c452a8159088243ea088cd5303ea338408d8d45006601143af83850e7e04446a185851b85044606e811b02220ce46d68d191ad202fc2c88d1c870b338418887011b8e12346de84db09ba370c0ca8caa869302b4010811286231c0496e41f5822e06b66a986b70c4a32a41a48dad088606b409085871a3906b61a48dad06561e04019859f0b4a35146a38dc718f2337c0fa81ad1a7a00f4966822d03ca0c442998d91070a32ac05a80b11a910e1602585a125ee33f41c28d4d177107d60fa81f9195635362e784e31b79351e6a383491b5a0cac3c0823525ea34f40d681f519560c640564d49990229546b44d45842a35126a3c04b0b3e16846a3820f0422085469e8d691b8e46fc8364d47815e011439f8c791a8b1c046e34ca98656354c022875f00661adc3628ce106c2046c06e81111a3235a41088d431b8632a42c38cab02f63472654c5871a3a02fc39f84e11b7e138c6544d438b42168c2988d3b890e36f268cc6250c5a1b1430e82310872346465580490192294c056810b002233f40c58dc30af654b268cc17b032a34742c38dc299bf011410a873e999b01140218d53069a3382665d2d9091a035c87f8dbc996f0d8c35b86af0e061894316859f0b4217446a180d30b3e18742d092510ba132a62458dbc993f01f405780ac98f3123462fd2b91b7909d636286af04ea0c8c90d4b1399564b9c64048f182b23642453c62d0c3a3af4908487f824204022efc2632405110e6e185df0e2e04d215fc0b3017e) (ReplayFast.packedGroup 6 0x2c4e2cb8d4e9003144c400907a951b09847f04a578c923f5a498c18f030e3c7248ace7d0316391a478cf8b05fe3e8a474cf6923ee3c52453c12d11334a742a147f18db21fc2449c72b134d21fe4988fce901f1b4c30947ed834e05c23cbc64b0f2d1e562cb91590f1231c23bec6d31d911d168e783af234914c616986d70ac6192429846bd807200fca7a45578ac64ec2298c3b121920e3a23fd3ed2716215c8d3432786de48ca04bd3212655002605d825f26ba1df43bc87c90e9e4ff4004809686470324a1340b5813a2ba41ec8ade813b0fcc1f38ad080b30bf4777400b80fa000c36186c50b3e1694357800b00b2333c0ad8153028205646758cb301f2336c290826f192a02d404e8cd519de295466890f50b5a32fa04ec059016e02d467282ad19a90166005807d015e01640a9809d1a4202dc9738c98813b01f4005805902a602740a38cf103ce16942cf8a55000611740a982ad07561b140a3862f02be0e8c68a85a1254609bc26e881f020a2ee41d88b58813b002c02c807d02a6057c0b08d0b016a32641378105013a4b4c961950c813b1874001845d0c5e0a04857921080b3002c03e805500b2000c04e8141029a053c65a8d2501ba148408187550fae0c8c68580b50186326469084dd09c2347c23f8d2a864701f468a8cb50016000c22e86c50b3e16943578a550646341c193853119310276005807d0d861b1407c826f0d7a1b0c36280f90016027405b85910e890276362862f02b20e8c361862d02b6155c137859f0b4a324404e8a551942164496f409d800609bc0ad8cb10a42056465380390d8a16942d186af21ea326c17f891516462d1c01683b30ac2027404f8a8c8e8b061c68046bd83ce33c2298c2ff016e2d2469082ad07550c8e00580af0d861b14137810b01f109be01c85a50b4609ba005c00b017601f4001845d0c5a18742d083230b224ae42c58585199e342c68f8d251a560ab49518531097e207c2698c20864702ec05880bd00fa02bc35b86251a4232b46b5858700924a8c6e785e1026a1c5c6d8843d015a103400893652439002e00583230ada31a403e8c6f00061adc312862d0d8616342f08551191204d429094ca864701f463785871915002e6358323190e02dc633800b18da1af40c58c8a8d7b01f42c38c6e864701f42c88c6e80fb02e4059832325ae319c03e8c6b09c205fc645407d81720c8c03e92d7055a323c0598c67254631d426e8c850b9e1d1402492f70d791d16001859f0b4200f451085ad18e51af605c832318da0c8c05c80b318ce4b5c270817919150c8e35e8c9f0645015e02c8057101e17ba35ecc9f08874ae4312862d2a2d0afe37282d9072901f605f82bf088603046b5807d02fe13846b9407d99aa01f42708cf502f235ca14cc38505324b1a346c0df244107d602581f48a6710ac6bf4443817e02e463b4385808e01146aa432381824bc218ec31d25850c4633e92ae80074af400142af8c4a18b427542ad8b3e168434685d085330d3435e428f87661c4213ec50f0a5501f602580ef0645000e0018cc104fa33f403e813f1a3901f61478dc300fa060c655428f84fa33f403e8cab0b0e401468e817b19c109f603e8cab04fa161c0ba8d1c84fb01f4655818f1b8501f603e8ce10092000c6608893051d01f614c8dbf0092000c660827d1b8200ec073914500e201f464094ed017a02543a987ed2456317a14cc049000633044498cfd0b22110a147ccfd051e05cc68e428f84fa37040018cc102aa14ca13ec0031982052c0ab8cfd1a3a15fc188426f8092456a0fac0e722890036316861d2935002e02488928007000c0068d8101f6087410c8d6904ea34f2001c28f1b7e00346c081230006338406e826f190209f4080875900161dec06181f51ad2354c99b88e884fb00346c0859f0b4a0bbc17e82fb1a7a364413e81e884df000c67080dd00860a3c6df800d1b02048c07d80330b3e169405e800b02020bbc17e8d3d04ea4b0c0f48d691b8e4b7412b8681085a0a62005c0431b7e00346c08123006616842d187590e8a122c69d4003851e36fc0068d81024600cc02582ad070a1d643ca80031956010439f874d0eee0abc69e82fd04de040467e80db001607241918c812656098ca7688a71b210c8e2d285a30072535a157c28f1b7e1e5401982ad001a360409180031956010439f874d070a1d6402580fb0d8a16942d186af007a0abc17783230202036c06f802d19fa01fc6408ca926550abe00680fb04ea35a40208d81024600cc2cf85a522364b0c0f48d531b8e095c1574003851e36fc3ca83850eb20ab4025800d1b02048c019859f0b4a21fc6b480031a7a00f497b8cfd01be040417782fb22364b0c0f48d911aa6371c12b827d19be32043a6838a80070e143ac887f1ad20a3c6df8795055a012c0068d81024600cc17e826f020233f4001800b25ee1cfc01c87771902097c0e4487f801a360407d82751a7a09bc9a98cfc8f2b02bc05b80bd16250e161478dbf0ef60e1406181f51ad24a8c6a9438580660a3c6df82ad001a36040918745008e317a156c48b18bd0a3e0068d81024603ec36286af055a0a3c67e80df070a0bbc192810104ea1d6c6b487b9244d0e161478cfd070a110e68e817902ea370c2708caa870b00346c08cb71ad20a3c67e80df001a3604091838502021d6c3dc82ad001a)) (q (ReplayFast.packedGroup 6 0xf44258827002201e445083bb113e49fc4644827807200f44258079284a2324515843b939232044f44011802e194401f829b007200f4425801500d6447426b8011119e226c4a28939128e00be11d80138cca12ca008c2d100d6005488e84d7002e186c01f829b007200f4425867500f200444648895118222ec93f81f304063f542d69016802301ac00a911d002e186c01f829b00f201a401c803d002246f451088ed24fe07cc4b58e0b1faa097c44b401180d6005488e84d700f200f40e38fd5002223ec0f98a34802300f40358015223a071c7ea8045007237fc01f8fed00763b2c36882d1082201a401780130022221405681131d06209c79080b106c610ec08d91d31f1a124410a8d7e9167236445282a711650b2e0348039007a01ac315866b059522ce46c899d12b224d444bc24329c5223e36a91869093090c11e889480b3016482e82ff1dcd0b2e16582828f2b191c3ca48178cda14042bb926e8edf12f4822405985f2016203cc72700f118660348039007a01ac32c824d05064a241df82ca85af0efc13f407980f2278c03c806900d61ca463382d68b8b1b345ac45698ca6005a259c3bb0c92165c25942d785ae192403c803f11ca244c333829b002e27643298597116208ec1dd84b3838e12dc85f84b3224e217c2ca8569102d12ce25984bf2a42186225bc3bb0c92204c40e87d522b21e4442e826d096e449a2b4c4b504d9156633494fa85af01e44f180170ca226ba03cc2d723ae01e20e1c3c123a901e603c855905ae005c329803f053615a42b1876f0de20dd42e281c3117623b448e912710ae43843e6896b05c6223a0e1c03f0536005c32985690ede0dd42b18411007600f42338849119a225c48d942f0ace240c7fd90691dea0fc42ab81c32859212623383750de2158c00b86530c721b3c64088951172212438894ad10ba215c2f187f321c213dc3598715111e1f344b3488f80260ff49fc4849874e1eaa3b7c9451136320447f45c580f20b5c2b480170ca600fc14d85c5117624741dd85731909171603c82d70ad2119c2cb84970a22158c03c82d7002e194c31c86230d9e171446688970cce08ec3b787f30a45171664085c5190a0e9c1d891d5113d17162b788b28ad3005c3288639007e0a6c36789b91156237c487823b0776071c2809469136e157c7c4885f0f6a16542d8939104cd0b5e03c855905ae1ca449a42d79cda1ca4484803f05361ca400b89970ca2194c4c181bf9902229203cd5050ad2215c870885d0f42217c2ca87b511ea199c2ac894b111e1b3c017801500d60c9c49387cd12ea4ce4462864b04760eec4248597038e473c85f8c71102e09b4a63821f08ca118403c8841040a17142f888291062018407f8305037e0b5c39748498ab2252c193892718ea15a442b90e111ea15644a587cd12ea4ce44628c81144a005401e803f00d6210410286d90bea17023e6c3f1239515a62ac894b0d9e39b449395050ad2158c32491270e2223141d8933912e915a62ac894b2a0a39b44938c751386165c3218569118a0eec7c4855f034e42a450a456991ea199c01c803f267219644ba824307e2472c1d894e10f86156c40b849509a515662ac856911ea1f34372803b00721eac8eb81a70ace0f040b4897521a2049ca7b81ee8f5700ec01c81a70ace05c22b4d5050ab31f3403580150656447401c803d007e1ca446987ab0ad20a6c26b80171306265c4ce865308ce07cc2ac88a51fb2383c12f90068f571f3439488d307ee1eac42482d91247090c367803f0536005c31c86510ca622841c6918f21c2158c45589ff286e26e2450c03b007a0e9c03188a0909301ac00a832b223a00fc14d84d70ad225ac4b7895f19ce119c60447ab807200f442487ab00d60054195911d007e0a6c00b8651124622ec51089b9123a158c16889f32856449a491c0170ca21b943678597124622ac48783bb05a2071c4d891ff1fb5248e3e6872911a61b94233856300d60054195911d09ae1b3c49182d118da22cc28788369247119c2b1806b002a0cac88e803f124630260f985672045234e367803f11b20a6c00b856911da18e432988df08ce22542b18c6d10ce23343d588d293ff005c32891d7121d22ae328865311551f366398069007e01ac3e68a1512360a6c00b8c090ca2194c4db8c8111711f3663986e50f9a0b444668927002e1944a1f890e8f9b14446398c8f0dca1b3c01f89ff119a249c333829b002e247431c86510ca6165c4878897092e08ec3e649ff8abe144437286cf007600e44ff9127192223143f88a250c862c4c3888807074e4de40d389c3283e059a648c55f224e144403580150656447437286cf007600fc14d80170c72194432987111156225446088bb08ce0fdc0f98fcd05f63b5a4ffc06b002a0cac88e86e510ba458c8918b130ade27fc510c03f0536135c5104c8f8dca00fca8287291326242414d80170a22157c16889970ca62c4c452885d224d31ce8eb8c8f0e5231ca647c6cf2a0a1ca400b89930c72194c2af88671149322e1688b12990b157c36786491f1e26f2640c4670ac631b263aca2513861b6463a4c798ca2005a63ac03d007e195414e47f1807a00fc3f84c739c5a2562433c3ed0766219a636d127236242fa634c3c1088d319e8eb89889183231426b88c098bf0bdc295432785b60c9a5acc56f2161) (q (ReplayFast.packedGroup 6 0x4fd2188c4f306210a3e325828e91271b4ca5d48498ae241ea365c3af0d9520de3229136904f1b6c87b4101823604023f8c0c901591fb63278bca8f731b6c5c045af8db616ba3d5c6db24e51e6e36d92588eb71b6c92f43218db60c823a8c2bb077e4e0a3a2c6d3106d1d0632891c88e6f1b3c9c5471f8c463eba365c6d525951af600882331209040606e81008b6f1b6c2db44038976100a30ac6170c2a1444871943a8d3712ec6f9468d82ea396233dc61b0c4213aa31cc18103263c6230ccdfb1f9212ec7e245c19bda12f47aa4569830205f472d452d89fa3c5c27492e9247114964de926504890036001845d0ad60032277d46b0e8608cc27f86510cda1274a0c84cb019e1174001914305850c9636d8324896f20849148116896b000c63f84bb1b6112c6008931283ef011439b81f68947041c36d87410e021bec9b08455061510ee1ab91af06b5100e05c9314864f123c249909685630dcc36d82e323ce0c941e187228523190411d82a704cd001e62181c70daa191c2cb82d3047a0ebc00391cf0e8a47448e99439064e204c40e8123043a43843c88393298e09b491187590f361d4498a84b7052219ec1584007875e08f41698c43038e1b5432389eb0876449c25193f5060a100c110812307261f0c3da8595217e531c1368491000d128e32389eb0876449c2f183af047a071c3d187b50b2a42fc133826d053e19fc25f8c4728b6306a201c64713d60ebc11e82d3038e1b544f393f5060a088409180df02061d643ad87b908061f0c3da8595217e531c9934403875e496c20b840306d510ee1d7823d05a6071c36a864710be217442b87b50b2a1e8487090bf04ce531c9fa83050726124410e81230d19100e8ec8afe864f1b541d7823d0e8a474c209943885af14b434d8524854345b4870918a840700449c390ea837f0044037936504661c0a03cc01101ae02349b2870280d7193c2fe935a80d30044025806e807f044c0148486807b423c71784bb211100ee367855f1f1e4e7200bc0250946501a00ac61b0c560a1a008c017002a100c00880791cda00fc0df8203134e236449a86ed05b20fa401d83632262267433791e0807700fc00a820311b20044736893507d20b641218079134e06fc00b86cd0c8601a401d803d00d60c7c1d391d9231e1f0c8c9935f131226742af866f2946264a101d1d7002106fe00891d7002239b400a840300f2269c21d89a080c70ecc858403f80220054201803e802f00542018011002e00fe8eb8958802f0054008803b007a00fc00b8b1b132e0f240314017802a004436d807900d200f401f806b037e13bc8de8997002e1bb41bd870321de180a0dfc1bf1176004400a88a5064e226c16c803d007e1b6c2e085e3080622842fa8202837f0ecc00891d7002239b400a84030db600f401f89970b82193c2fa88b31341005600a856905ad005600a82a10cd606fc25a82a1802239b439580150dda100c20884050962231438f801508220a82258c0150822100c00883b905461cac25885691cda252c44b8a31080a467a2b4c01529ca12d62018411080a221400a44b18e5600542088403002225d4736843b880a221200ac07911f610ec46482a3002910ee0088015053e0f3c9df4015802239b4201807912f60eb447d801500d644744a988970e5628d426b8a3a880738b400842d78e5623d2165c6d107624f22150c61b059500e6153937c80230a8403c810d0022232401c912713d2158c2af89c90d7a286a01cc079021a0a8447d82d7087625ea008c079021a0b5c4bd82a10806004451d863d076212c4368803b00721c442ad83cd0fd912c603c88fb0877215c87083ef23950b5e20180790022043451d843b00f223ec14f82a705ae232221dc079021a23ec150801100d200e401f806b0876272427e849d0c32135426788c90ab619541dd823b224e4dcc8de443b88060f0403c810d002228ec201863d11f619841508039007e10ec16b88c9077608ec6b090391c2612d425f915910ae449a21dc40300f200440868a3b00d200ec01c806b058e1fc44f491bd087610f43d58167296a286a21dc0790d9643743638127295e2f7450d440380f20044086889314750b5e01c803d05ad0a960c081931e1d0a8603c82a0802301e400882a1821a24b20dfc6f51cfd00460088079037e27a421d807900d601a401f829b237a32042b488c8837f00fc14d86ed0ffa15b415081bf132e27641db8c851b5e282a0dfc2a1002e194c0df82a511ca320444a41bf80d201ac0df8988854b005c32987fd0ada221433583b7054a22c464294a311710a961db86d10e7a4dfc0e38c8112c61e3420187a1242e24f2150c0170ca22214368803f05360a9445588df13720edc39e937f038e257c3c684030f42485c150443b98f22722152cc7913050a8663c89388027496c0e384b0802301e4034803f00d6209c14d80170ca2194c0089425119210ec8de4011802e194c4138011074e0f04009889511360a84458889f05a2248a009c06b002a447426b80170ca6194401f829b054a258c47289df13b226bc4248012854b0a9444283d3002e194c3288639007e0a6c460884929c2158c169892311bd23064b58c8112bd0a9603c88fb12a625ec16882a51245001e0039220904f01e4413401180f20044413c92d0af61ff2008c0170ca2186c01f829b0072) (ReplayFast.packedGroup 6 0x146c483452991160b4c7b5451b931a52544ab85290f82146c49991d911ad146e36d8707006e000c37882db06e61b24381851b022a0d7411491070ff114a628786cf006e00cc294483f8e1e20fc457c729021a286241fd495115e239c394872b107d239e394870b11c71cac4718505281a52944f38a05118e143c11e864b006200d401b803304da1e34294c7f30a51238e0868a38915f1ca444ec9790dda2f4c3958972912318f4325897322e62272443c729112120fe4418563107d220e4e394a5138121ee43d88ed120121064e8872b0e5220fe4f094a513cd1e9e45b8a0912322e3c4b444ff8c8613fc0f847918d9e157c44190c11f111e2e28582bd0d2d147e329851f122616ea2e9c575021e3f42257c0cf058d0cde2578337071209a42e9810d1452281431e86d909ee25443c586e90b32279c28787908f170b4447c892b07ea07cc8a088c7125a1e2c41f47918d9e00dc01987730fde14a22e9c3890ba6043451445d3821a09a42f1865d0b3200dc019870113ce2814367850f0a521b9c3fa87ef0b2a464c87087730ba60b3c0f688f90c7a24b412a88c712a249d499c9215125625e41e991ca898f445c0834389821a28a45d58a38866f09a4257833707122eac393857513f90e2613484af066e2eac3d383890e4e1b3c4e0893d0ac6284c2bb84c70fe61e444fe44c78c921f7ca5c84c687131b3c5d582690cc61b842cc86550e4e1fe4509851111ba157c3f787f322da42cc3b9885d216e4fec38c82cf0c12049c1c483d30e2253344b947a784d212bc19b8bab0f4d1fe627e857721521594942814128211e9e39389e0866f275c2cc86e10cc61e9c42089430d9e00dc01989f10a1e14a43f790b30ff21dcc38c83370a69210601b803306ea1bc44eb86cf13e2143c29487ef21661fe43b987190a6a0b3c1e992568f4f15d44f845d18fba45b4a5944af8ba209a425787a70c8a24e440d87f70d9a22ba3d3c6cd0c8a24e440d87f70f221e9c49d481d8aea439a40ac031006e125c2b084c48f4f1b34322893910361fdc3c888e30d9a191449c881b0fee1e44134810d0dce204c40890b3006a19940f9881522be11e44f389e107ee205c38c856f13a11e4601b8033110d12be08686cd0c8a24e440d87f70f2220743d38813102212bc01b8033115e2104443c56304f9210636685a7110e279c3318477108207b44cf85d313c2178c280869890831bc41ba8037000621044b0888b12221b6c16d84f706ba494c1a58cc2915f273c2b1936a8f231a84370810d13ce158c9f045d184d200dc01986430d9a24e4409881b21661fdc2e8879111ba14a4286850f13de26642bc856d11ce281437091fa8f23190c3668939102615ac40e87a70f2220442d3826911c624d44f0892d26be22bc49d933912c2222c48886db0792468c27b81db0c0524d644387410a0a028c03786010d312486380844a8ba3190c49c881b0fee1b342e889b5135a23762af88828ba323743218939103a1e9c3c8881310221b342d3826928d22704496935f115224dc1ba933912ba222c48686db28c2174427b48bf86f65182445c03500660ec4a2348838a224f823bdc3050bb209b2284c7f30f424f84353830489ff46c449c4269806200dc3bd8a2f09fe26ec3248269141e158424b84c50fbe1f5449c8bab143d09a64ee84ff13761924134803700661b3c49a888a89ff1dec51784ff0a12283c441864b281a22fa441c9dd0d9e220c01b82690066222e388885d0fe609f44fb48838a12283c49a89dc8a132774134877b145e1b3c2af851127c21fcc42e81f1143e17f4a3542698ef628bc336888b006e000c4418a0f13ba09a445f893d1376450c5dc83ad0762266c2848920927b1b3c2af851127c21fd43f08031006e19248f7426993ba1b3c4418a0f0abe14449f087f50b2a1f843bd8a2f006e000c01880350c960ecc8f78bb913761c243a19345053e08e41344939806a00dc36685b2926b156c3bd8a2f0ac626eca0c92e92709220e4418935117d220e3bd8a2f006e000c8b3865317720eb44cd82bb0ef6220c5174935874e222c1d988ed177124b6018803527811dee393810d14651d663ac83b7075a2c823accba107622cba1c5c0bb042236141c541f5a5da0bfc3bd87590201004600881f4924f00448dc492380224d0248ec0112a61246e0088d9e92270044a80490f802243fa484c01121592416008919a8d33004434c490380224f8a284c0110a1111be008846e90a7004442944ad802212b2173c01105cd23fe008938c8b7b00442de48fb80224ea247ac011270d23b6008937683ab00440ea424f8022093a170c01105c12396008936491bf0044983408d8022023246cc0111bbd11f6008847c90fb004443e48d380222412421c0111085233e00891b4919b00448d648c98022452a016c011005901be008806e918b004487448c18cce226a3b7c8c10ede412c25d90468edf12fc3b748c19c36386425c8e16917712ec6f848b9821a1032459c26104ba37723d7c26104ba38120f8c6cd03e10ba600886c105d60ba412687ae91633bcc42448ab8d861ae435f86b1249519be3378204914b00448cc48a187ea436a433c64b10cd0b2e16982ca913f0ec4a7043958dc60e5212cc60b04b1226e3718bc2912f1b44a29471f8d9e5212319c6330e3d02761fd809c856710ac15948958da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c2277c5730abe1b3c642875309de1cec430886f0e220ffc30294df17fa1c9c5ff8be50cd217dc65744ef8ae61d4c64285110abe1b3c8bd8541025a1824307871110ae42cca6f8727174a2ffc2778be48ea715cc39383fb190a2b9c1fd809d09de2b82391c55f27f644ac7c445d78092249a000c4b9091e02f427a87e70fca1f443a6800126151206313863109d51136244844d25fe12043ed875284f306cc2eb804d0b721c8c13c88c9261124c60ba8930926f397c7b1817b1e01081e2f1877c837306e4103410982121e3c0b9817b1cd124d67e184bf1bf124ce61a8af515262d0ca248c2e925b1b9437086e3171924ae58c82d916412496064806e923316e49304917893a19c42754911809601341ab490d809a08a403749078da643649d941b7836e07a2009c2d3075e004a45ed0b30e311ebe3d788bc9207144c2888a94888f032422349018c42186c024804f09e123e636986d716b9239e71588e704ba098c70e48e7951a3822471c221024a46041b645b18da616c246ec2630b5a0b02463c8c70d0619fc7c248c79ee619f47ba48bd9fde097c71448b391663a0c12f8de2914719fc8264007969a2a740038bc6908f00dc01a80311c0509165228245148d1ffe786817b1cd51fb614f949e8c0f125c86742c1821a2acc160860714f61fb409387ff15521ca454383fd149629ac2b986e523f621a48a893fb15311ffe3038a7b02761fb63f688c6801b003442347ed821a2acc3038a7b0582292c33383fd14d61ffc554857321ce21a48a8886b233a1b943848aa12966144c0878a910a6e11e4451866d0fda00343a1933f29d51ffe2bb810d15661ca4543860714f622f41e088528c0f23740868ab3117a1ca454388b70c0e0e9c1d88a5d06f61cde466844a8c0f04345598729150e237416083d30c0e29ac54c8a4b0cce090c39b8aa90ffe1b6c52e87cd232e21c4a6f8aa08fff04345598a4b0cce2a6493b84f7155e178c55085750a1e1ffc23c88168c0f0b041e9860691bb2ac408687271565235e7f5905305fa3ba2463c10d15661ca454348afa46a1c8c44542c18582043455988bd0e521c9c5438ab1034e0dd445748c390d2049ca3742c1821a2acc16088a38e4e2ac2160c8a3150e29ac0868ab3117a22dc16083f7149522de0d489130b221a62160c8a3150e22f416088af919a1122160c8a3150e22bc53d837f11462a1c45e83c1088e0b0403748af94d6228c54388af0c0f2a64303856d034e515c5489489154122be1d88a5d11530dec93146078d9e0b640868ab30dca181c55488a910d21e9452548a98d9e0b640868ab30dca430ca2786a520aa156c2b1850d024e434c54848a3821a1ca4559489d8db60dcc3814533843a14ca448c02b004e1472446c3df05a2144c08788450f5247a2445c2db06e60c92210d11d044e1082444c1a702d5221e2bb88fe910708bc11a832487d30fa41654881879642f243dc2d3162521e643c8bf10ac22f8a43cc55f0ac62f9a32fc6630cbe2c42420c231045a09fa3aec0df0eb920fe3d3832105be447240ac60f0c1a50f23fcc59f0db21b223fbc65726b51e9e16d83208f4b0fc48fc479184560c822fccdb710d114a637785f50db21c0a284c6a7071d0ffe33189f88787088c9f240818102029a1cfc1ff0bf220ca1c4c3c32712093416e91750cae07840a38286866f39dc275427d87fe2212134c5fd0d1d093e1348599066e09f412783891302261c367855f0a2223743f787f322da42cc42e898d0dce1dcc167810d26f2269445186630ade41f43c8828f0e32049c1d3895707a60e7a1c4c24f127a261a127c72b049e14a4394838889df15ac277438987121e945ec810d0a111e9608689c68a531cac1278a230c861b3449c881b0fee23744f0450993ce231c1dc8790849f0e2428483b9076e093c03585fd0a5222a48a0890c8a5315ac282945b195e48e411582772835093e44689c11186093c4924509871214243d2850500d617f42949179110d1e964f0879126f2230a294c56b0a0a516c657822b2472146e051806e8a132eac4e043898e560e22250c5fd22810e2632488150fbe1f5449c872907110e06116838084fb0cdc134851b0a52210413483370a3614a4284827d074e0ee41d688af10f61ca444e88ed284221e213ec269006e00cc13e885d0fe60b5a13ec27d0d9e07c47c487110e561ca432487a50ace220c25088e311211e964448919141222dc12789b484fb1b3c2cc803700660e0c3d286e70a1e09f43f787f30ee6217416781f11f121c4439587290c921fe43d389b48f4b1b3c3d2885d0fe64f8428689ef1e5e245a3d2c6cf0e221cac394864913de04ec44193bb140914263678035006e00cc1db85090f4a0c12284c6cf076e142442e87110c921ca43959127059e0b4c1688881107e2592284c03500661422440c3b70d9e166401a803700661b9c287827d24ce1fbc3f9877310ba0b3c89387110e561ca4324883f12d225cca528978907f1fe44a08a1304e628623fcc8830276508c9dd88c68a53261c4c88529120e1fe4a4a89568ff31b3c01b803311161e963d287f705ad14a6440890312ae26343678599006a00dc01986e70a1e09f43fa87ef0fe61ed43b9885d059e0b64147893311460dcc69494771329146e13485990e1e20fc4c389910d9e158c4c0898d0dce143ca4a89570a52) (ReplayFast.packedGroup 6 0x254a3ffc927122a1ffc0bf89a08eb71a0c68644a3825a287a173c75b12c104e609c82e685d30a9c53f409f8d8a0ba200bc09f002d122e95e84a2812f122c04b4a5d9c9a3a6a3afc0bd0ebd082e760820a94970f9c4b6409981760262493c127124d0afe1f682be920f1574483420f841e487a523c66d290507762ff81dc8cdf088c3374a458c8a4f520eac3cf03a9025e05e8096906b0f7441a4a3b9e9a3df40c59090854b3a241528e4b02fa39ba51cc17f0306396205ac1fd06b9027605a809d07de0f8c5d742ed93620bb24f1c04713c528d6313863109e1274636c85ff0e050cbe197832d1e59228e89688a3214926e64dc90a11c6e12ec84e499f933e274249ac5a30b4218b4312930e8c3324d430c4a339c4212f425f9066937326e471884b91c6526e625e84bf213124d64dc893494634dd42064a2f824a047479d420b8f62082c16f83208cf7127433d84ca922f0e642074337922e0cda4d3c22b25224c144d34a2b9dda3b9417c8ed08fef048477241dd83ba1fda514c0331b190cde24e9239066e13524c9c1bd0521032e065810a90b70dec225429da422216c05341d783ae0a724b5c96b1325289637a840494474124341909a944310148ae4a1f8a22226250dc58b099d286624b803a942b159c09e4993932637f24e0c6cf0c2526e625e84b91bed259674b817b1e850c3e187822f24591146228930909d525864b08f308e371c6c4dc40b392ca03040598ea692cb25940d08d7f0ed227042464931800635fc49884891b91284e0a68444938715349cc46f38de614724dac9c30cfa26d2507c4550a390bb6176936083cf079c64b4a0b8cb20a124b3c37b0641229e4538a0b02ea259a505ce6702e6395a504c2132031281638191170615264e21484231f31256606781be8f1f260446381730f1e1d6e341875a8f1f26044c9867f0f1d02e605c867f12b1258633f8f5c92af258433f895693fb35c433f8dd893f31b6c1898702935f27f44fc47bd8f7a26bc0ba81731ca527f634189fc8f1f1e3c46349ff9d1619fc75449fd8cfa413a4fcd04b0cfe428a4ebcffd13ae3be249bc93713f205d40b98e4a93f339bc0c38f0e93bf03240df48a79e3239e40c38f6c8f1f05cc7ae468d8a26229a084c9df02121a343c74311a55e0c4433f8d6a93ef1074217902c93033f2c4c049f38d9e44424f8cf1b032639ea4f7cf8302e63d6a20acfbb1e3206247b6407f80fe029a18cd27b06321052457c8af07a127a67a89021066641924f1c0431eb1278630e862d0995270624589c1264a05ec7524965808625924efc1091e15123624690a28cdf06cc33749dd846624924c8cf1b1f7a06247b742afa5720aba4c1c61d0c5e0a1a40fc61d0c5e0a12255c61b095511364c189908833000c40f8c991a42347c2268c6e863310ac20c905e827b48ec18c813c934b0edc1dd8a8085db269417687f893b318849f5448d89221234849499f824204944cf49d1824204947714009897e00224e7c9d1139e3bac17e8fee93af0bf4835427b82d209ec0b549d1939e0bec17c8ece80b301647fa49cf9fce3b8c17f9056939305f40bd8e9e938704740928f3e92cb011c4b249c18916123c7a9499193223abc08f8ebe806300cc01a80311bcd26ee012934a93730e64364499d8756247c160432789160c9a49cc99d043208848004339865e0ce480848e9927223a24dbc62329a126d608e81251e7126c62d191da91e305340a388f08083010c02049af9cca05ec78349a18306391231cce570c723d2a252c4ed09d2129424349998182124c6bf4931806e03044d048e991d224c472e81931dfd23c64788998935b05cc0be817f1efd260e09089829357028403749a7a63600ac0d9932c934b06dc0f485a50d9126862478d7e933f3b643408ee6808301140208e48933b3fa410d907093370134112806e91e323c417d82fd1f1926664168ebf05f23aea4cbcf3f02f63a4a4cac5132589264e7cf8f7302e63cc24c8c1230242046c788446d891e11b2492c0491249263618c80a6927324c449c818102fa39121b4c33306d11d6e33e8f34863f08ac118831e8e431d6c39040b99c3e19f470c40b1817226340584989931239e24c6c0bd016e376a058cdf9016239e205cc0b9018202cc6f24415a05e105481f489d8de222724c4c6391f75261e33a82c49307049408e8eb293033e7c33e8fa092c33b7c33e8eda92bf25844af8e3a92f704344bac7270e5626aa4b9c1a500dd24b649687188033237c00c813c92df187c31884d092d7109c6fe49698896068e0d1806e92cf05ec784409984be02624b2c0411ca9258e0c1817b1d7125860bd81811d69257e0be8e4092bb1d9c8bf836c92b31a0c71a49578d063bea4a9c96d15d1254632b894b8db2435a234c4b908d1251e36d830f0d9125164a29031042e3fa24a2c219043a3f7a4a1c943128a087c1089012928b250c80182152069250e1098221043a402a4a0c2fb05fe3f9249ec1252a3d174e37185d2927739cc7b381871e2524e67828f6902f6398a498c931031a05dc0c48e46926323a40ba81731ca1249e48a893102e605e472d4915924e24c448a49279cba3bfc0ca8f70916722cc7438de104c63a02407cc2d1832308c613880f177524161bd84449193033ca3647db825a45b48708b9521691d4e36c8904857f04b415f460581aa)) (q (ReplayFast.packedGroup 6 0x229e00286250b0a3b543948134901f000c01b8d251992289c25ac07d024235fa072c625000a161476a8d070c5a1b0c2a887011a8a4a9469880e50baa1804467887925e6346c22440e59a8a16142d085a3090e47c4a87838509fa34cc3628325254a18b436185510b42168c24380030c4a21e41e083cd19520a740b480bb200a36e422680db01ca32d4953891f0a422962072c003006e35fc0d084890eca33143ab852125dd001635b80e51a0e189430e8695000611744f08005062211a448d86b70d5e1c0c2cf81351a6a05344918729156613dc21988a7015212d44074d359a0e001435b86af0e0634d40b443e98b3e0fa46d94d358d861b1415780c504de325407c4a279a4a10c46b844698006167c4f289c508ce289a002cd070c4a187434a87011a8a4ac48f892bb2a1e246c2d085a3090e0e146998c77000611744f080371a6221e41e68469200a05342268b2712623f04690891f000911a6001845d13c200dc0b480a70042045422689311a4232d467884691a3d34c66928d83199235043bc807d035b06b40d042758c4a167c30e85a104ea08bc34a86029a0f162ca884cf59306000c2cf8d06817701f468580bb18dd329e001845d0c3a1694116916898ef01f469080c31a15025e001845d2692366c63e8ca7012e365239fc003006e1cfc6bf874d1a4233c498f8c6e8807000c01b81a11afe1d94698874d18ee35ac2018cf499b705cc66d495b92b60ec44854d339a7a34cc10b8d349a8b167c2d292c3079e3eb26a1cd250e1e3452697c22f0641341e6838d1518de23746974d3d9a663572698c217042234c2687c27724d9335e1b787a6999f335c687811f199d335e08e812519ad34ee55494789a5b1a14a5348a79fc602a21b0c3331f290d6e1b0835a8f7b04243de84b9114d2da67468fa2959b3c0c0bd8e60948713844744a09822a045c01380f124e10fa61f48a4307ee0fa45668adc85d30ba456f47f78c463f4a3f3c66d26ae1a5219cc22114110cbe19c832f1e751de63bc81250fed1de67d481231d8913d683988d7166d00b69e8802d03a64ca2144c68109f5001627a82890fce011402180050ef23c7c758924d1e4d290e5b48acd173d252e01980351d9525062fa894a85f3250476682f91dc1179e5218a8a85fb0bf46f442698c9e09a21f4c5e717c22d8458a83e9173d34ae5848c5b03e62e5a68ec29b05813466289851117dd290e53283f714851906048864099171664332948e890b1bac64542018dee13949818485040134063948d008bf7199c2fd4d178fe64f2a320c641054e09ae11d826a9a1b1bbc2fa85c28bf71b8c2b78f9a83ff1bbc2fd81fe996f0f2465b4acd87e22b325b3cba707c22d9a680c72717fd0f6e1ed83ed16e533f616986d72419339e6738d8699e71ca45d04ce78bc62272670c72917c5337e3948be4959b0fb45664ccd8e563002665c72917dd330e3958bae83c30784a814cc18d9e1b445984cbf8e4e47f265bc47d10b5142628493ce9963437c1ff4caf8da2295a656c86b10d250748714361a7420d82543c2d307291fae37582d91a5917ce24985f30fd613ea4e9c3f1150e274a1ebc3d7059532ae8318f4f0666407a654c625257213c20ffc1ff2605328631086290d1d327e35d870299371ac435c8702993353f4a3c4c759ece062c7894bd997b231d47df4c9798fe3da40cb8efe969f2c940968b4e93870aeca2a40f781ee270a40fc81f128e09fa63cc6c52a2643e220acc79082926464c88ea11e9a061c7be4991932239a40c48e58836b06d41814c95809621f408b4bd998ea2f62648cea31efe061c7a74c8f8bee33ca085c10b09d102d635c86c70169321e3788bc28f5f1acc1ae45498f5e412a0c0c18102ee15220c0cf7f030239aa63acc75135a3c340c28f0498ff062c0c88f1498f331e40bb81731e9531e67bd817d1e1131d60bb81731e9d31ce0ba81731c9d319e0e781ba985b258c7214c0b849a49a2588cea31e9e05ec7df49f1962227c4a0b41d78cae075a19bc4cd066d3026378933497b33dc40c48f1c97a32f445ec4bfd8b6a0764a204bd9a23e02a25e8c3f901512f2e53e83bb1655287e36886cf169910ee378843a9343287c4d04bc38db649725a4c0d100fd1b3636786cd0da22d225e0c1d1064129ae3258a6a95072a0c5dac2c108ce2a021d4c2d307521a925cac2db06e6468c378944a971f2a0c1d98ba2971b1c1c8a641939cfa064c78e4b818ca6459250fc3f3143d2c9e00184bf0972321a58ccf5f27de3e1a4c8c18d03263c2a4a1c94313212c46588817d02f63a82588cf4d030239624a1c94302fa05cc7be49439e1605dc7a6448d92724a444a14327864e1232587c003092212246e64ab397ea302c2338bea956325b42eb8694862b0c547df4aaf8092013c2744201840200b222bc51108ad24de15b82bd00dd152e49b842d0862152a554c6210c521a5223fc6cf0abe0f6423f4aa18bfa359254cc3d5172d2a561be806e92a317d44a84a918e522fd253acc11188e2f8462e8c3527b22d82017cbb1164629d45e08bb9005e2b5253ccbb514f22f446408b26951b0fbc1654a87a18a1e9253dd12907fd29ae32182c094732bd46c38b0e943f0fec56e40138c8e004a4efc1c721c23f6a4d0cbe107de2c524b6c04913bd25867388a391ebe05ec7554953831e39d248ac96d2a4e) (ReplayFast.packedGroup 6 0x2302194c2db06b90c76a1a82bb15b50c461ff8bb8855f312c5cb8c291a56043c7958f29097637aa156cc01180e52cc5f642a9985a216214ccae307ea2dba0f3cc7502f205fc781419197b2079c64b89ad1e0906360c28c9683030a640c08191030a066472e4181853206047b8818d1cf90a6614c82a912a63da2154c1790306398a14cc1811f7d0a2e1b791c485132f6c6c38bc684eb1ca43938bf484df09bc138c7290e4e2faa137d53717d9011e2478046840b124c1444203993213a209cc6c70271079e0bc8c7e836b10c44fb407d823e01f204fc653013d06761df8c0a82bf09c40da41358da62912072c6eb100100662bb801881771bac44640978ad6080a047c14111e101f6109836880d308643ae4047897602f498b89db09f5004620589f08017035c472400987661e5a001c0030b22000c2c38934800b052c3ff4003800a002435b86af00061c0c15689f4800b002435b86af00061c0c11982ad23ba001430e86250d8a16842d18487156246fc49b88cd12b20c8404b891d1099000e00180090462175c22140038e02189430e868f0022000c22e89e100164b4c00286af00121adc2d085a3090e25b4034837b00fa011c4ac407d9306025c387808e80d300440058009000a1adc3578107277203a44ac816c802318bc005814b0d5e002435b862d12da0584008400b800a0024362859f0b4a002c87c8a5502e200242cf85a5000a1b1400590f914aa01a4001845d0c5a187450d40698b161c04312861d0d1e00242cf85a5000a1b1400590f914aa16841b9929318f2095c1bd86af00061adc2d18d3f090e25b409a8097083210a43938ab28017001430e800904621c04001845d0c5a486c05d8069250e2784487819d0bae0a64587800a80d302ec004800511f602ec004921b000a08c43808983019e243c14c8b0f00fa06742eb800b80d236d46a180e50016000c01b85851afe10a452e407d801208c4002921b1306033c05d870102be10441548db51a8601f44878299000600dc498806901c903e6067898c8177162c0f380bb0012486c002861d0e02189434780f9055236d44648cf500fa0dd4380800308ba4b7401b85a10b46121c14c893104de047408b8cb281f3079c38080f90011079e00480052436260c067814f001208c435b86af0afe25b403487fe82bf002430e82310e02189434791388177002420880050e0202ec2c580f98c3a189434782c48177486c30e823100061174362859f130621dc0a780bb1a2a0eac57240bb882210a420e8cfb2a5e0ca466d40098012000c22e80bb09fa278205dc56b0011023e001859f1bb2350446e8c88801302ec35b86af00121c0c312862d0d86341c04785850aa23b5409a872901f20dec1bf93b911bd03e630e86250d22000c2cf8ab310f227f2047c0050176002468386b70d5e1c0c2d085a3090e0a6430e86250d22000c01b859f18ee0c44234891b011e2acc27b82a925f64b446a18931023a33ac67284b901f1023e0018a2701f212e46908d9b084a35aa004c00501761c04952844b03ce18b436185a10b46121c04785850aa221e469280091ae1023e95286250b3e18742d08c770d2a057c30192b12a1e08bc48d838510f2023a0f3c0030c5e1b142cf861d0b4a052c1d18161050a3eb4190884d1a72358c63e825f150502ee10286b70d5e02ec381861d03ce0014316862f0b0a05ac0b88b49050232a411685d6840b162c0f340bb800a000c362859f0e024a942259109258602ea0f3c0052a22189430e869503ce0c440b884690d6e1abc38185a10b46121c14c8205045a26ac65342058b42189430e8695062211a448d800308ba4b7463b862f0b4a0a0446c806d040a4b446a1880f01f212e46cd8d6b198e1094290930083cf189430e8695000a000c362859f0e024aec225910904ea02ee65c8b36811f34946a08d83017624f2008c08f0022079a0afc0030912123c6e440e58242047465940bb885e360a002c0050d6e1abc4b68443000a1adc357896d055d011e4bd84688013000c2d085a3090e372c244804700fa00dc3808d83024a1edc19583671ab2045c1998cea800b341c2d085a3090e000c01b845d0d6e1894317859f0c3a1abc00280e50b0a3b5409a828b161e1c0c4fc829902be0674969876101760a0c968899d0e5235fc08e8ceb18d633bc66a8cd10012334a145c0e50b0a341c30e800502920a2c2d085a3090e000c01b845d0c5a1c0418e92a51a660e740af84d3017621e41e58761199e4b1c4d4836707d2342c68f8cf118de247c684848907150fa69638003006e35fc2448ce302e633fa1cecd251bae05e468240e5896a187431280e50d26000c22e92dd18ee341c4f08005029216842d184870d6e18bc2cf86af0e0627e4188829902be4b4c3b08ab3050613dc15483c1086626749bd83e908062c9c08e839d186112d630e862501ca1a4c683800308ba2784002814905160c44513815f164e03e6a438c1881cb31dc0018005029216842d18487006e189430e8701063a4a9434a8d332a1e0e140af834b199e1cfc4989104800b341c2d1862d0b3e1874002858501ca13c42839407029a03e2137c003006e12d207cc6b70d5e1c0c64a86c30d8a03e413787fe89e3341c2d085a3090e039458786b70d5e1c0c14c8005033a4b4440786250b0a18b43618551114e21e41bf85d709e1))) (q (q (ReplayFast.packedGroup 6 0x159c045857f00c61c74054856b057230fc61c8c47297a42ec2e942b98572315418acc5d186a3e4c42442b9857231246118b0104a20fda15cc50f0aea0ae4188c50f1092174c3fd860f201d0ae658386670ba50ac61ea871a83c32adc65b8b6080c7043404585670ad615fc2ad806305621c9ca84891b03c20fac15c41e18d9e0c440f084fb0c263092188cbd7180e1c6c62542b188122f441588c4718ba078461a42b181522a443678251062a203c60240638ace15ac2ad82b106221c9c498806309f614241f5835a8a13247c2b88c3a89f72ef45e785711d0a1296806884886b71b3c16c861300122a9a031cb6b17122e0c5c88a6f0d9e15c403143118116159c158855b01520c445f08c4718aa2704498431181162f4405481170ace15fc128840f100206347a78151021e41e45e683b116a10ac61e6847d28bd09462b985751891011e0398046836f05443ff408b8116135c2fb857f0b164a0c34b86990ca6533c9ab408b81160c442bf858b0ace0ac428482510cda129427d80c90c4206dc056425185c61bc4128815110060894a18425185c61bc400e8251074a0d6c311862b0c5a1bf4347459f8de21b6c3168b948a1324dc3fe840b0a12129633684a48a131bc4064896d299e21f4359835889eb1bc436d843b8c5a495219ec163115d0ac6378801d0d2e1bf4380862d05620b8c2cf835d1122323a158c6f1003a1a5c37e862d0e0218043fe840b08750abe87987f883730b8c37886db06e60ac4316835c811715fc2c581b901150a6657a8b43185e4dfc54941b98cda129406489dd015a32840dbc025090e5322045c58b0d2e1bf400e86f90c6e159c30081b90ad6527c23b87011552022c188857f0ffa147c3f394c9242238fc20682dd036e131c0c6815112d60a642f388e70e2e06441574299881a13d44a3819111ce422c5da8298832315cca49418d97b206340c8408b862215fc2c58567067a022c650866d299213b424380c91e45022e3fe8407003a1a1437e86f913ba1a2431b808b11d10cf62b383110afe1ff42c5801d0d2e2aa437e86f90c6e101ca648487013a26ec0c841b9867a06e401580270a3a0a4a188c57f0b16233434c85e30dfa1c0437c844b074e11241e9949f1552156c2b5856728c20f041e686cd14d61c4442b90e10ffa007418888dd000d0c463668a6b0e22215c870866d09ce38fc167831114f20e3449143118d9a29ac388885721c245b41888573051204b428443118a2242cc3ed83110885237646e8805005d25ee6038c8517d90e761ce883528162a4c5a18af5185e0ee411d93731f111e963d28ab88887110c6cb8c85177a1e5c5a1495396ae2a3458444f18ca613c24a3c947166a0ee452d494787760edc54243f78dca199c1fb431d879a0c72144c289177924f656783d515bd24d6a458baf076e2cb21edc3db16cd0e762218bed073a3212498cc41172e2ab44f98bd6923f2f1c9c98bc704822a7241acc850c920e741dc8b9d05810e764de88090fc22a2c48f8c0c85330a646d5409f813e479214cc39d0c92125c41a8ccb0cce3a1439d872910de0a64a6f48359712311454e883517ed0e7657f8ac907f20e72491caef160a29246408ac0923f119ca289358873b2bfc57d839d15ed2476a47885e90172f1c5a68c3b0da2202a2e1c6d90bea195c2e1491b8e562de2482c72b15d123c63938bbc91bb2efc57c8a8d168d229e3958bf0911b0f143dc4877875a0edc595480f975a184c5ff480b876242c23cbc12d0d9e0b4c1d887110076215c30b918883c3192424b81e117c2304409683ad00750786661867310121f843da86cf0f2e1caca558b79175e303438f91110dd22a2c0f08c0e90030f2c48247b787ce0fec57047978d9e1cec43088090fc21ed440385110e5652ac59d8b79181a449c8fa86d91516303c32b8d0c8ebb0ff48e143f787ee3e6a217c6eb085d193660d8b4d171230ec36894b305a2144c2b886eb100e448c589919d188a42ac621463f8c7e1cfc55b864d16c11cfe2888497137a201c39d875d0f6e1e5c39f83f516391ede4de873b10c2201c28887b7100219345374801a24e467455386eb090a42ac16047b7937a201c8ce88090fc21ed42888b53163a1baca5590ab16b91e5e4de8809224a1cec40384970a221e5c39fc6d70f6e47d439f823b14dd1ede3268ab48f2f2c745af93e914c11d765638a510c9b0eec642463f8c7e193455b473f8b3219943b84721824e47aa38dc3ad21c91b261a587fe8d8b16641218da48d8704b4405469d825a1a72001c0031a591ade00189468d5f000c64346a980062e32349c00317011a460018bc28d0f000c50246378006492a317c0030e4118b6001924884f3000c13c408180060202263c003098d12de00184b68c4b000c914434580060d12045c0030115187600191428b5f000c2d74603800648ba2d2c0031f2d0c2600183088687000c1a1430b80060c2a2d1c0032645168600186868b3f000c8ef45518006493a283c00324a50a4e001829289f7000c90540878006021a27bc003222d13c60019102896b000c31b446980061b22221c64b0c922a4a217c5990d522282212c72909dd10763938c3e85432fdc1508bc688331cac59d44038e56301a1f4ccad21cd0eae1d889d2873b32c4a59438b8c4618ac347438598ba15c462a436980061c1438d4367825a) (ReplayFast.packedGroup 6 0x203459683a70772108c2148d5f0ec629840cd833f049a1c821cec64f00d617f414d86d90996007455084710836206400f806f0f16435205dc10d01750bce4de88070fe64d6417f8892855b04241cb90ca83e31ff4335858504d102ee2ee84a309960ab45de861317562fb41db82b90a22157c3678c2f0b2e07c405d8857170645b41718543024e2ddc1ce42ad8bba157c15682f3228e217c42e885717561ed43f9916d09ca45dc17b889289cb52cc62842f385a20b3c265801d076e0bcc1ad8b7926b2106c60642ad8bba125c288855f0d9e132c27283a7126a0edc1dd8c01055a2a2c40488070ca609343da87e1278e320c6078c0d0dde4db2272c55f190a451c5d5857109ca3142251c4cb07620b4c25185fb06b64f64309c571057117ee2af901512f5128e2af86ed10ca1ff41e9856d0945177608686cf09960074625940928f630a45ab8c070c920edc388885f10ba1ed43f985dd18b647d49e38b97059e106c62b846718be45da2eec6cf281230a4324871110ba1fcc50e86690dde1d4c62b84670e290a861508c408bb3140434b45d58c921b34388413d821227c41cd813c8a9f283450889d5298a0ffa28dc6e90a9d13ee4e689ed143a149451644cb899651ac30091830a3510f621e84cba8d617f42b58740887b1bc4a3585fd0a0a194400e843d0bb2012c00f801b009a02942b594570e021bf4239891106ba4ebc26582e305b6175426384fb086a0f422ecd46b0c02146a21ec743019a51ac30088d30e02244421e80a50585174e0678d0e8aaf22dc39b454f8cca07cc89f45098dd6265227dd4290a9e05aa1cac2250729139642e87f30a22158c367847b88ce148a1dac3b526fe1764447440196ee453c41243e987960dec36d8819119a25a21f2c81507d10806272804f04010c7651883a085730f9420082b908f62ecc18e83b1075a0ecc59f8be529822a3a18ec47b17660c7460e8573025a2014878855f18250c7666f81a708f62ecc15c87130e0e4da418e8c13183e2a3c27d8b3f05a6277ca2244fb8796167a23dccdf0572110e0d391cc88371bc4157829a8573337c3938c23136623343938c230a022bb43938c230d2e178c3938c2316fa0fe44d988b7057217dc2c98c210ada2ea2200c72718450f960868c2487ab05b40b592e925f604221a0c2430dce07cc1a04251922a0f9412843958f6220fa0dac1b5072a105c20d8f98872b06d47d2842d1f390a1649b8653049a0f1c9c18285045e26aa1c2c10d15590d9e1b3890516290d9e393833d8e522b9a17ac72715bd0946525893d12290786a6a8bae83730f2c14541638cda13b2045c1e100c6022c2bf856b0ace058c12881b90bba156c19e872b19821c9ca8c9509055a25ec6008b3b180e2e7423d88070776125c606845d1516115c4a882f5280a303a19ec5dd06790d6e0c88c070aea2fe219ec72b0e4e064460342518bba0d6c0dc85dd0452094419e83b70e522d8219ec72918ba321461a425195ce2ffc5f58c0518221b8ca1f422984a20e120dcc2e30e121bc436d8373113a0f140dc862d06ba468c0a58229078614a4920416383c2018c045857f0ad6159c0b1810d0ab60cf431e8727126a0d9a19ec55b14ea1ca413a8cbf04e22eb459c86490f2d058e19e81630696468c92a83950e0a102a19ec89d06e60b6c378888b23ce220c1e783950e0a102c92a833d0a5228221cac37305b61b6c37884f50c5a102c1ae866f1da90d9ea8486cf0e22215c8b6872b05590c5637e8e3e83731c241b982e30de21b6c44e81b9111618b42948bfc83c3022c031857f0802156c2b58567239a0c540f08c41183630ec1b38571101507862ad808b0afe018c20083750ad6159c8e6831503c22f3c5de8bd706ce15c46428443074e0f520f0c55b0116018c2bf84010ad6159c8e6831503c218f42b3856b0afe10042ad836712a60e543cb8ac6872b04b4367863d07de0b2c9e28b4286cf1bc42bf86db05b652fc440896d02961b220f0cbe11342311c61a8c5d0c9204b43cb855703c10c5639389a1062a30fc5e28c3906ce2bf218ac315179a2f5456e85fb17750c5612883151892308c580812d0c92125ca1f869f21d90c5636786e3062a47ec434915121861ce48e58875051e2d5465b8aaa862b143c3678b0715e604b41ca94d9120e09045ac8531059e1fbc5868a4f074e4f2c56240638ace022c15c810d0afe045c03183150ad61c9c666810f080615c44248f1d0ff65464a84915127cd0c56393891a80c7022c2b382b900c6162c2bf84fb0a1215ac08b83c1021a156c2e983150c9a310218ac1170c7a04343678315189630945a98b03092e184c342847d0c7e2a9c0c583bb00751a162258701130205fc45146138cc218f4086861308fa2a9c1dd91270476336448e461388961c041734315a8f61bac08783150ae2212467687fb22a236dc4de8b42862b043c375947b18522d5c58482d1085e1d1462d831518ad174e1e0837b05ba216c99e8321029608ac49287fe8a1313ec2b382b90c7a0434031855b17122e445cb86cf0ae215ac1e08b83092e11ec5ce845708ba2e6c07d86d9267a1cfc23e8921253113ee39382b887ab11f422543158dde1b642e185f527463fdc4d382e68573022c15c8567015215ac086835b062a31241ea8c5486b709d46234315862a0d6c65f43d59a020d6e2ba83108573)) (q (ReplayFast.packedGroup 6 0x18cc5f883f10b9d18ce31986058aae0a8c34c8bf1284a173e5c283cb0c09155e34f84b38d120a8c5df83f1170a18141bd865c876b163404542a38d322fc4332869917e20a8ca2c841c85472a5c2e78685168e0ed41518bf0876b2a5c3428b470cde0eec36884cb182a192c57c823b076a09f40d3875d18822e142ab866705a20d8c1bf84b30f7e013c3f68c3c854719bc1dd86d10c962be411d82a30e52099c620878d04e61e8490b8b848d0b0ed4342869f97e21a663948689821a3102342c37b0aad19be0de81c700d630f22e7cc3f0b9e1c9c332d4e9188119762ab841c876b0f045f883b50c671ca462043b595f20f041e283c717e22d1c54b85cf04e62e141688365076a07c461e43f195f20fc43338633168e1f348cb887129be30da319c3e9083918165a38bbf0762043462086e515f2532c4e945cf914e30fa011c3af13a5006600c802284a7006412945578032155a0d1c0190345025e00c809687d300641f4428580320a12031c01900c5027e00c809e81170064045400b8032002a2dec0190c0900b600c802c8b03006454a454f803224da09cc0190271147e00c895889f700644b944df803222da26cc019110d12d600c851e8963006445244ad80321af20dfc019037d01e600c807889030064258447d8032244a237c0191211115600c8698888b006423744378032214a217c01909590f9e00c88fe875700642de4329803223d2152c01911d9075600c81d484b7006447241c38032237a0b2c01925f9023600c808c827b006423e406f803221f2033c01911a5019600c8842809f0064467404d80322332025c01900dd012600c88c4803f05fc73a401b9936059200cc0190e4e006c027804d09fa140400f801911ee27141fd85611181006e027804d09fa140400d81a7003201240258127124e160439381090ac22712027c0190e4e013427e85010036069c024804b138a285c2b3857712c2158c4f2401f8032013428087271405006e00d87290031006e00c8713009a25d428089a28033043402684fd009a013c15289ed003e11c4503850f139a19242b185810ada13cc032801b0092012c03389f10212049c280857709be136400c8665147e287409e8709055a166432e85cf225e12d479e8a2d04b6195c465404f940e27b4152804d0092012c0278a1d0ace258427e85631399013e194804d009e012427e8901146a15c44e68a3f003e11c400d85390a3a27b436789bd0386202416787b50fc252ac51686d90526435a194c50100990a9602681a712ea140451f41c38a2627347428807278e19920b7c169086e05ba026c1c30d1201344ba89a30e5228fa026c6890386013451f82a513ca2abc50186e30aee285c2b6804f0092120400d801f0a3a0ca449486af0622253a194c55f07ca253c1fe88f7075625da152c04d0386069c4f28aaf0aee285c2af866e809b1a240e18727034e0194024804b00ce23f4362804d08aa200433e8683125e0a9416383cd088a470c1b1895505a244d4332404d809e01242748329081e0f044aa88fd13da1b3c032804f009a012c33285770c6607cc50e947b140e157c217810f059e0b4479683a3125e052c99e4329834e18f44f683fd06520f9c2bb8a1c8653157c1fe86f1065225fc3cb892e87cf0194024804b00ce164c50a87fe83871a142a78885009e0124a3c86350d3e13ec1fd83f907ce070c468469f8d3e25fc1fd88d48a9f1a14442854f09f701240279479094e460c557856d0406178c336826909f5153e3368aaf0ada09a4394804f0ab21aa40249479094e080c2f1854e87cf0fec1f388da8d8b1a7c02588fd12fe0fd460489548d3f0fcc1f788fc8d3b158434e4329809a012c19445cf88ce013c026855f0a4a42542e790228d0b1a14024804f0406178c2fe9479094e1a248c184fb0d0a012402782030bc617f43369479094e1a242ac83d30e521aa42a7c69f0a9d1aa6024804f28f212548c1866d137e26142cc866307fe4e5443488e1217222b234fc6490d3e263c4fd939507fe23ac45a886d0476322a34fce850dc61cec437871907fe199c47946898af62aba342c04f009215b4274466f8092012c2bf89f08ccb013c0268a370ce2455a194c373065119360b693c302e10b8606880a68047008c1708a95178118fe36b94008af3199ca6f45098c9a18fc32683b70af21cac284464d8c9a043449a464d87d60ec44ad87270cca2eb231fc72912690fae426890b07d62cd4326863e8ccb2134326c6a90496221a2bcc57917a6289441145b78b6e11a231fc5090e4e18e60868b3a87d72c7c42693790eb2158459886730e7621bc599857107d62c5ca72948b0dc61e92284c877167107be16c86e503dd0fae096851305b20fac284870d1131167e0928533817e14ca22ac989139218e2129d389078a1c242cf8373078a479c38486af01da468c37886db05c6414431182530c5a1b741ae845512820f0a1f2c6d70a221b9416883e48c3b3d1c0b98fb48bf70ef416e89668bbb199436244e58c922862251c3172521025e30e83c7049a20f441c822b0c52025a20dc2eb02662dda0cdc563228d02ee26585dd0abe02ec0cd86f1073a04345a18b5316ba125c2b894b3106a32144048653074e24d412693b487bf142c95f419b81761774265810d0abe2d0c5a98b3b163a15c4a5983df05621bac0878c85100e) (q (ReplayFast.packedGroup 6 0x14dc23c93f282071bac61240e1801e2ef428880ff00ee1b542cb80e10fde1fcc42e86430e220edc5f693390541038628886d50a4500d624c849b0e5d003e0ce80770daa14e400785ab006a215c0708c1b28120ec438840e1806a215c03b85a7050d00d60ce800f0b5a01dc0e085ab006a03fc12b85a722da038424b810313d606bc2b083b1050e32bc5fd885f025e04c428a8242835f040c4f58077033a03fc00780e121c216b40e085ab006a0b4c12b86d50b4e165c0fd81af0ee6145428b853f0a76125c16983b1050e0e4c42f824904871f8439984c1098a1d3c05e8092835f27ac24b916d0d421584143854710be04bc09887e10982131424980bd035e4b820fdc10313d601dc0ce80ff001e038424b916d0b5a07042d5803505a6095c36a85a70b2e144c3b98561050e14bc2a3885f089e04bc09887e10e661304262874f017a4b820d7c74f0f961ccc22785cb0905040e03b819d001e03848b6867281c3306c2d58258801f040c1218af504aa45b408182470492185c305807705a61b542d381af13d6279c2b083b1050e217c42e87b50f4216cc182830108be048c00780e101be151a007c00f25d506be28884670aba1972081c0770b4e06bc28885cf0206215c1434103835e14442e78645092e279c4f585170a2a01dc169819d0daa165c87091590ac20ec444f87110726217409887a1112a0c14110812302061d543bf872f0e8e1724196829503f506be03b82d30daa165c12a81af0ee5095603b85a710ae0954143c5610762175212acc1b03630b4c1d88fda835f01dc0d786df033a165c24b864522b2171c3228597092e456432d807722da0b4c0ce85e30daa169c2b083b10baa151c27f885f10ba04bc09887b50f4245dc2d98305060227ac622845f0246040c2df875503da06c439741af8a72306c32194090f2d03fe0ce80770daa169c2cb8255000e14440d789cb138e2a4c5de8647038e0b4c1d7823d056e100463894c704da087c1798287012a03fc3a783050d961e0c3d1879f025e1ed487087730b66496c23087330e8e0cec146847a88030ebc16981c70c8e1b543c685950faa1e8442f85b3060a148489342f3847a0ebc16981c70c8e144436a91c10e6a1d3c3bf82f301fa1004136878d0f121f543d0887b21c20c041c9925b02620cc4514873d08f616cc3a484610e5d11ee2e681fa88030a1c04a42f3847a0ebc16981c70c8e1b54365877b0262025215bc5110922157c32e4287875e01d424d8664835f169c12a80070aba191403b86d51b2e06ba12ac28704aa0f0403b86d5034e0adc54e840105e6118e2b88aa688031574322871109ca217c42e81270fc21fcc09a42b780ee0eec03b81c7050e09540d383c10b4e158427f8c8118da27ac231808b05333fc47d9894903d640ec2cf9058850f01dc60d8a93050e2fb40d3855f07820a6409391f301160f5214cc3bb0c261c8a143ca9300ee306c2d3855f224e217c2ca829884ab01dc12a8a9d17ee1584893885f0b2a4dfc57f425580ee09546408a8a84ab01dc0e4c55d0c8a1b541db81af8e2221743f981c8833b06bc60d8511033a18ec03b86d504aa204c3f788570b62157c38882ff0a4d09560d78077033a09545de8c1b0a221b542cb828705432e0c93e8c24850f19d414393392a310a1e2d38a93077624ca12ad0e105a6095212cc55f0f2d09568d48af4835f06bc0ce8077187619d4a8485610a2618eca5986d5100e1cec242886117121c4422183b1178d067603b86d504b2311c2e786450ac2086c0ce8bf7076e1c4442f87b5271e06f42e7856117ee0edc3888857188e095454e4281878e4e0a12acbf70ca6173c2b0853905421c2412683c727060a1c15b834515fe10041f18127029e050452b93f703063a620cec56104362a7414083b1178e1d440ce9339037a02445c4938f1026206c40887e309862bfc2798255272a19a462242818ac2086c54e83cd0576194c32286d50e22217c42b87b521c24e3c0de875105022f1c11c918c84b306bc61a80770abe086c549853928b202ea10dd4dd224d06be2ae85110ef901de5a18b4d0aba14443be8b43169a14442d388f90aba119c03b87f50a4501de5a686450aba119c24b87b50fc245dc26091ef043602f4249847b00ee096491281ae88f72d3423386450fc247bc24b855d098202f43da91770b4e23e433c84f90fca1d340e487ef0fe645b442e939d0e22098c97041c98a22157423d41af835e09640e446658a2208f416986cb07261f0c3e287b50e7642fc290854687cb15cc1f242f5a852180c0b542078cca2b5417a8add09962b5c569850f0ac614045d58455040e2b6217ac10d05e91996568810d0e522b7a0fec1fd18cd176e33885da8cbb1b4c9eb85228a8b45ec2a284970b9d18169de816c869f0b6c36d834b0c5a0d3c884437186e2076c3d345c38dde170a2e7c6050e4e09f632e8be31832173c60b8c130cca2ec413e844318362dec331881d10da464c5758c190cba2f8c2e78c1704aa155e2f185568ccb181460c8c130cba2f8c2e78c1707e615d41ff8869218619945bd8aeb23960fa459e46658b9e305c609857507e60ffc4358d5f05b22284575465d821a29c2319c3c508dd173e60c85cf0c0b043460d45cf8bee33842abc50108a910763c5825b28a9077e2ff81df26b50fc6344841d0aae0a8c5df86051882) (ReplayFast.packedGroup 6 0x368a02bc7c90fa600cc66c804300a216642cb890f041a018405b80c3194a35844ee80571b4d016e0198cd90b32123c24884891b32369c6c980d5121a16f49868d4b1aee083c69b405582ae3672022c5911a2500ce08b8c65069600cc0228d4b069a35dc8e2805b0442086410e86b101e6369c69b8d61223606cc13c85b512821e62022c0330426085402a8d76806701c4195859d0b3201746a581f90efe1e04022834b197a00cc2cd900519f2037c398807518f640146898cbd0066014408a802902d613246c7858b1b320304247873480e30cac2ce859900ba352c0fc8781008a0d2c65e80330b36401467c80df0e6201c403d9245194901761958051069a0d4c6bb8d8900ba344c20b80db1ac2161c2c88da31b320dac38b86830f7620bc39640db844a019a02ec3531b1205dc8028cf880b7319410982210432352c6d38d3706a20d542db40558e02369a029c211042a35842568da680a316742cc805b00a2344c0908125023a32f46bb8cd900a60cac1a687611a961dd4073405380a2344c08e8cd902424bec65e405181b6014408c8cd9023604fc65e405181b601446bb8123023e32f497d8cd880a333e402a8cbd0236336406f805300a2016c2ce859b01c631ec066805d10521dfc397807b194a04c409a8d4a80bb1c046d3805d00b616642cb85ee81c733e402a8cbd0e02369c06f805300a2017402d859d0b3616642cb80750e6220ac2f7405581b6015402980510b3a166c0ab81531b3a31ec03a92fb19b2038c397874b012a12f42c88d9881cf16742cb82ef062e039a06dc32b00a6014402d859d0b36166406d8cd9023632f40d18d4b03f21e0409f819c8347036c66c811f1aee046c65e83471b1204fc0c48cf8833b33e4071873100ea03be0a98c7a81cf073469b40db8656014c028805b0b3a166c2cc819d194a045406d80ef01ce33e465e807b02461cc46bb8781069a07e46a5419d818e545209ac59d0b3207e4195834882630d3492394f8825f41e47a081951d2903fe4af8ec281fb324407e818f0316394207ece63032a3c12072c2b3269a3682049c5d1238d018e2d78691081100e6381822f034604f422540178b4e003c00b86510a0a15ac24e9363215e4a5c9749478802f018c20880170071018e01c8093001e018c04b8be080c7025c661403981ca00e407f83bb0126018c07e82e917c103f6031829f01fa03fc01c81c7001e169c2b581a70782112c0f58ff080c703f407f8039038e191c04980630b4e23e41dd912710be21742ca87a118e2099411c86170476024401d8207024e461456782d1060a03ec1e081a702cd03f62af806281cb003c2b580ff0072018c28882c5083e157c0e385a711f23f7c88d81e903d64984804802b004e06ac2469031209e11cc08390471dba00dc23080fd05f60bc40e38597224e3f6c42f87730b2a1734638823b047e07da01ccab7012603fc031855f00721cac54585a711f2003c2cb844314de0b442b581a709fa164c2b680e5154d040e0d3864c80732b7c53f8d970071005e049800f0b4e14e432c8097014a2ebc1e6856b034e005c3024039a24e4dc401c40ff81262cb4031800f0a2215ac07083c1034e157c8e684fd163a0f542c981270ada22c45a9409380c6024c07f8b610c760e0c2d388f91b2e157c388885721c2478c56340ff81fe024c03185110b4e23e42cb82d302062adc2f48a3d0c8e0ebc11e855f0e22086c6368897001206c442f885d08ca08843b985950f420cc4a638a290609040e31d825900c503fe04980630706169c47c86430abe365c388885f0b2a1cac5b08ab70bd20b4c11e88970012104c13340e188322d82031c0630b4e001c049d379001d01de67b86831a05018e00784cb169a018c54e83bb188e01dc62385eb001e2d34031809317122a741dd81c70c86279c4f585a72a1219dc33f83c10ad6069c14c8aff05a2071c36a823b05220fd43ca87bf0f1a1e2429e879316260cd414b4093887a110ca844077a8922bfa031c097001f024c2e7800f178e01dc07f806326722fdc1db94db0206215a031c0930b9e003c5e380ff033a178c03b80e100c6311c33689c280c7024c07f800f178e01dc0ce85cf01c204bc1df867d0836130c04881a700c6041c0b8412f8fba040e8b694b3187503865c482d10ac2191424b86d517ee0edc1b294db10be21743f087a106024aa40de84c52a12024412686531a21024e03b86d501c215742888467033a03fc0818523078e09342ae84670c8a125c28882570daa165c3fa87ef0f6a1f849da916d22ee47bc26086532766071403a80bd024e024c5bb874f059e0b8c3ec8773025e17943748b9e825f191424b855d08ce130424994ab0be1040e07f80e108ce1914007807703922ebc1e681030fea1ed43f0917723de06f404894ab10962f82081c0e100ee14442ae80ff001e04bc9d9812703922ebc1e684670daa169c29581310fbe1f843ea885f020645da098c55d034e04d2097c4670daa169c40488070e761ed43f9886122ee14ac081c2ff0ba9038600780ff033a01dc5de855f01c216b42d4841b0abe093438485e30daa040c5f683b70e2221743d0921717060b8c5bb8127026e00ec24a82010d2630cc2f28c348207093438485e30daa165c99c8b8305a2040c61985e5186a0aeca3286928207040c9cb87fb0a2219c46128613021e))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe378896d0f5e0146064899a807f014435686270d6a00fc1a6932d0052045201fc03f02264eac013842080a31bfc028400f801e30ba030c5750571006e2ad80ff00c2132c2e7856107e2006c26b81310a024a0c32994cf270904c607f85f70bb1006e2fb804d0186006a08dc40b250103fe2ad80610996173c2b083f10aee205c28c848680c3018406184df009a112c224810d005e346a06dc5970b3230aa061c37f0e0204c2030c0610186164427d86010d2d030e030801d01b6140434b86fd0e021be42fb860108fa03fc0da9471023605341cb80c282371c040da86fd0df218b42ad854b018a05a426384f7078a0c34234851d00564ab420240ff899603fa00dc69728ca006a06dc4b500c2132c2ad80db12d603fea38887881b7007426587010d2e142c08d88d880c3132c03080db021a048a030c0ff0a9e156c26594a5026a11bc030840b013a23ec1a5870f1e6d036e265855b02ad01862c38591006e12b406d806500c20f9c1c581ba81ff156c26580ff02af21e49c28135a6a64f6a07fc4cb0ab603fc9a9810d27b6048a07fc0ff0a9e0f4408684cb292a048a07fcbab099611dc00e810d078a102c04e84f5022e03fc2c3814301f903fe47481350292148407f414f8dca17e487341359e923a740bd8fb88263013c22a41238e52502208dc6fb0b021bfc26341118b46122a079c34f022d039e62580e70e4e08a2073c56d0a0203bc07384df17f103be045859281cf1ca462540e383ba13ea06fc0df0ae615d454f40df88c62ab204ad4c7012a09b206ec34b200a059a02dcb73021e2fe2017c44306ea0434026936907d2016c06f83d3005e137c26580dd08960e9c0718ac715862af455f8abb0aea29ec0cd40e389960f4c00e86f101ce465c07780e3071a07b4167835d0a0e045434b8027009e07a411b40ef96422c945918b2d033644a42bc40e790c621c40738579168a066c15c40e7969a066c5a140e3871a160c8f186a70d46039c071947116ad039ea388b4e81c715e42ba886b10a246740c3853481bf01341ba84df089100be2ab844300b601341ba84df08960e9c01780dd8bee0e7c027869680b7043402d402f87d24da422184df021a00bc10384cb0116037406f80e307fe21b443487b52186511412282c081bf2bec5788a4d19022c2a017ca6b021a00bc165855b0996037406f80e38ada5282017cbb9021a132c04580dd005e038c1ff8ed314ee2f2464082b881c721b443487b50e72066c53991cf176d037e3e689d30f861b8437187b5189a473c55140dd94d60a240038a3905a60b2c8e5856328061f0206cc66d010d035e02683bd10b5030e3018db901b1030632484970d3902fe1e08bde816f1acc64f40198056006204cc3f50681023613a9508810b00ac2ed407b849607f203ac1a7059901ce24e8336805b0eac01640718b5e18ba033c133081d018635986bb095a1c0a02bc32f00ad017e17c88d680bb4bec98e811280b70f3415d84df089625c4a1a4057a03a0cbc7a6833320c101560328f45070e3c947ad8f611e6609fc9a7868126aa2d6c17f81531d6d014e1778313062e3d142ef8f2480a31c0437d8637069a189422c932c808b0de4a3e8320808708bc2dc9230806f08ac03340338066015c022403380a6344c0198cd902fe368c01b857f1b3900de02a804300a6344c0198cd926a6358401b8d8f02fe368c887805b18f6366402884bd00ba32f40748107022236640298d13018231943b287690e9a1fa404c82051a6e369c37c86b680bb014c6898c7b1b3212f406080371b1e00cc66c80510862454c3b287690e9a1d5c3f4875f0132040410282571a6e0bbc48c8da680b7010c02a8085018a02b202ac0531a2600cc0388cd88087014c689803300863362029c05319f2161c0198cd90316368a029c587006633646d181950d16329201bc0371b32011401b80571b3100de2cd859700a6123c23584bb18f600dc65e846d0a42367402a815b1a2501562cd859700a6123c23584bb18f600dc65e846d0a4236740198cd9029e010e0b98cf8806f014c01b859b0b2e016c6d3849108d60154689805d1aee017c0198cd9008601442cc85970016358410f80bf00c220c433f85ec80bb0154689859b0b2e014c02d8da7092211ac01b803319b21664110807b1ac201746cc80d70962266c1158d4b1a6e083c2f788310f0d01562cb859b00a6016c6d3849108d6054c63d84bf00a9016e01b805b00e636640468d6100ea35dc022807b8066336402180510a6501d60398d990b36165c029805b08d612042c580d11b3a12fc63d40738b2e166c029805b00ba11aa02fcd9900bb12ec25c8c7b02c2367202dc59d0b2e017c24784891b32364c0468d6100ae344c02d80d50f024c343bb8d370396097c0774057806633640bd817f194a13846d1405380a6344c02b848f0912366402e8d9280e305ec652405d806633640bd84dd1949015e0298d130f9200dc0198cd9008601440b9817b02fa33e46528d8926a6358405f8061043a084410f82171aee352c6d38d3703660d1c85340538fa61e1402d87d10e9e1f243e780370066336402180510b3a166c2c88d9900ae02bc06980c7019a01846b08ca518f6014c10e821725fe01cc6a58d771a6e095c39784a301ba32f202bc5911b321f4c3c2805b0f9e1f5c01b803319b2015c6c993330b0e) (ReplayFast.packedGroup 6 0x6c616d86f106ea48d411b835c80d71b64265801d053601ac2fe8703073a43cc18441a3877a2f7a0c4c8c703120b9a075c3c5000502ae0558bbb01d62d940868bbd005e33ca075c10d177a1c9c5dd832b021a03ac5d0804d0a02137c34b8701081e04c2075c10d0e522ef2055c10d11e1021e9d3844480c70804603807117ae0eb40318b97042e006c1f890e51895018e0318b5705b6080436d86f1113a007423485e30bfa006c265850d18ae0fc43be8c2880e30804038806316ae0f1436d8003103213ea038c20100c62d5c16e91e503ce0f1428087f70006076c0d282c280c7080417780bb07e1015e7ad88bb1ead00560d281530096055400a86b10d7e1b1c35c84c70b0207b464d4015869605540d3813f009616342c38553002a1acc36086bb01d606fc34384c7061624342ff830f00e21abc03185af103e027411080df1956088a00ac13f002a043400d858d0b0e154c0d38591040202342ae826f09aa25bc91e92390b4a3c5a00ac58d0b0e04fc2a9834b02aa069c02585910486005405581a3027e090c0568021010e041c205858103d207b444e8057135e02a20d1c1b1163100562c385910b1a012c09f81a702aa090c256825b03b6041c01081a3002a3b520d1c34b048a068c211835b015a2c62122d087210a420c33e8228848711f40e587fd0716153c0ed83a3109a102c04e9076832b0dec5ef40d181a2012200fc195003d079e206917081bb079c30e8f7881631c1ca0780b1062603742a68168847f0e0498881ba83f707ec0c6834b02cd07ee9748180824707ec09142398dee47141a5840b222508de904834b238901ee172807a802b0b140698014819b033451542358962164a058c16d02e203dc058422f855a27c2113cf830d363e02111c2270446006c5364223821a088a113c10d14de089c3938a6c844f043453782270e522992113c10d14de2904333946914d20fec26f8501021a29bc533889b025a013453183c128e5088e3938a6e844308841118e1504ba3802111c26304c23f72110cfeb206e097c713421f921a326a10dc01716b9086655b801318c1085e1ed8bd71532301a042c6ef0109071e0e39438842b0b4c1f9838e838f071c32386d5047a0ebc16987c30f821ed42ca87a1217e31c4a63888f060a124410e8a288423005c606420f85fa381a104ca331c4a41a20f5c1eb24c2326a073c5750ae6039a074d00501d1080610082058e4e100a100ccbf18b9021e3848201081a0b8c1d186230c5618d404384ec84030e8488a862b0c6a13b20fdc727198507e61f981f5825a2a1a0f8c1a718d1063e13b84ae81eb1b1c17280f5085d062e2bd94e5144100568b0801482bf062c0c78e58823b0d2c145811681d30d2c0b440dd8db60c1c23440d7899a4c62058c0e90615029606b8b99014a02c2060c3ad0181035e39380b1821a2e6a052cb8b0dc615d42658b7f003602945c9851317f61cec43791fb15950296394946916e9014e87580a513b1000e28080030fee0b741d186970db61c24a4f80530f5a1be438082930c060c847d6813b00561472029c00301ae14043fb82dd074619ac34b8601293e1c041908285200a07d2001c2dd0a02000c1d1862b071609a4058400383f6013416e814701ba000c02985fd050a2e5420687250163057c380832080a7000c0268501071622740fc400383f6051c06e813b029603a416e81db0a0219d436d87090e26132c33582731daa22140f8847726a60da41cd80b10a3a116c379802b000613c410483031936006c10082ad08521cb4439882f0eee1db43ce811d1be2014c79642018c323f247e78f9110fe17ca0fdc04d03f507f611d851a83f70b7487c850101de15fc2e9817083f3103439241f7827e209c116910883eb2e540f2840d251d07b611a8d2e83d3089c111832083b708c43c841cd8456294a0e5c47d0d2d07262bb84a70aca195485784fd09a24ba499741c5899e163c26941c1a376294c96a8653068906d662e801718c106ce73481951e1506be32c849e830f0abc23b4165a1220654750416187c60fec608412393162f82081ca890e522ada066d50b1fd20bfc82c4055849a061c1d1810327121aec0a982eb05c610dc0d381131072056c0b293810502195c066931125424d3c2c885e108ee015411488c703160b9a02ac257024624fc02a8fff210a3bf40fa9026824702340918878819b05949a78281030e09341d182eb0206056c41c82e30226054c21b81a7019a1aec2f080b7121a06cc0b081af085a108c81e416190f20d6c7ff8f871dfa058403441b3836621e41ad906e836706bc819842720b50596126818707460b8c9c481a702060e040b241ab8abe15842e741a3a0de52747bb416582ca02da0c3c14102050596117816482c33d7c813833320dd040e0b081870346040c2c6927904fe06ac0d981b5063600e20dac24d0e120e8c23486030a3a00e401592aa83671bfc22541ab8df6112a081c161030e040a0b0c161034704ec21b416182c20934a198a0b24f206cc0d585910b1a068a0d5c27f0356164c0e181db0c9906ae2c581aa83670934a19816103630d6c0d7c72b045106ae2c680ee834709bc23b89b8833b1cac3938b3a830f216c99e813f271105fe0308613185105dea77822882c31bb425585e082af21644b18e3b02fe0aa209ac5610ac612ca098c04d0891)) (q (ReplayFast.packedGroup 6 0xc8588c35082215ac1e2809701be1c8c27e81272242414490091e7136e03b4507408f800611fa042cc11008a01fc62e822916c201cc5f08085267247cc55b812707761c8a042c07f18ba2d840398be10782069c1da855f0452315428786cf01521bac08782d122c6185440a9127156e025c20d8c3502260f54324849719d2049c9cf407fa92a2f8403f804518220f640428c6300fe2f84608808f0152026636d87070165023e0018c5501322c52042c07f0db61c1c62a80851822000c04780df079e1bbc31680b70152102493540b786e608e2047c085182201fc36d8be10e0e315428786cf0dde18b404780b388160352047c0a908123372042c04500ff2f8462a850f16c202144d0807f186a02cc6318b1523961f04047887b03923182059c3b10a1e16643738cfd1629023e60881a7147a1bac05483750a52001463083cd038e2ada042cb610d9e31542878be1010a02a41ec807f186a1bc45ee81c926f21ac410c408587b247b437583a90f5101fe2b1864905962c5203ec3cb06de0012039c12d04b20ec4169860b0c120e4c8d0939c800b112c0028bde80cf0ec48d940598db217d49ad82ab0c364fca02bc6e305a6510a023c6f51b5d011645f802d1151010e974816c805b0134002c005005a04f408684350872103c08e8cd7036201645ca4005805a10d421c81a707fa1ee416e92fb008a2494021857f0009010e0d3813d087210d401682dd008a12c416380af124a1ee41fe92fb072a1c2417784110c661e6c023804300ae0a4c03989b500fa265c33e806680fb06843b3917f11c60db419c82130e1e40a2039c0730cfa3edc3878fce80e73f243878fb080cf3a3c79c817b1f4d015e01683fd034e10e409e8435021a1ee416e804509622494319879b008e010c2fd80fd00e60b1c05792fb072a0bbc1e9829f1936283c2f1872700ae2e0c57a8a9303fa30ca02bc411026a082430c8057024a06843b3917f00fa384481284bb2045011e37780850a3a16ba021c3fd015204f421c8435034e00b416e8045096217ec07e8925046a04343dc863300e605b4093856d058e02bc97d83950e120bbc1e98411049e01fc09a8153145e06843b3876b22fe20ec39680470cbe24b4149804310da21a42868209232645442a1836d109e3162023c0a900fe04d43dc80fb25f60bbc023845d2632019c32d892d10d621a43f9915105ae151415140478822082430c813511c63ab471c909f008e428a033c4eb08a6019c03fcc3504fa309c18882b880cf10441048619026a049405988e3042640a2020c07f14b900b60208435034e019c0b39005008210d40d3806702ce4d4c0b8802d0afe2972033c041005a10d40d38761278603742bf816c80b314a41e14041805a0104067810d0872012c1198225056a02dc033840f0ad61bc4081835c80834ba4067804d086a10e40d3841107fa03f4025820d0466089408b804116d2059452e81470b0a113402c836d0f661d5c047882d02023c4a047c1b312c901664a5808f139e266402c407f9c7a0bec0ab402d827a00b2033c10d086a10e40d3840f0de21934067851f13361acc1ae8761200a05aa016c04d021a10d421c81a70e1e05646cb83fd005a022c1ea864d278603f4066402d87fa01340868435034e022c15283d516ae019c09b864d0436033c257807f0db208cc01641598e1a1c3c1e9872702b2297c04583b317960ff415283d5158a2d54093866711362d420acc3bb076229f41fe808b054a088c1ea8aab05a2049c481913a825f19d42574103a0863eaa07ec22b031d038603180170176310a06ac6f10875031e08c88ab295101965a58b550e3e2caa02ac0d500ad014e0d3805501fa043406385870b1a16440d2806509f608b442092b706be014c0a0806f192a1554204809d01c1015607e80c70b0e019402a40fd818e0f1c2c8870100ca1a5c08680c70b0e16340d284fb02b2050c0378c95013a102411681dd13b206bc2aa80e1811a09bc100855d1475031e063822d09f5031e07088b9018e03861bb84fa818f038422094e70b0e16342c88117020628ec07e80c727b6072c100855f0119040e34590050206050c387812e81c31104a7385870b22038408b81610d16050c0a088b30332239a0b0d4e70e021a5c1b3818902c103862f380e1044507a600181e081ab170425f84b91bdd034e06a80d283cf000c1d98a88838b006c2c685872109034e06980c70fcd06f61e082a4833f067c04541a386f6068a0d9c12512ba454a0b2c93b18e62b32081c1651e9901ae378806a81c30f741f08a5081bf000c20880df01c21cac394810309962a9c5498a9d033621743f9871508ba119c68e40df8822043406f872900c5037e0868729153a000c06f8c851526132c208872b0205062e09d912081c315f40c54071857a2ca2001c10d03ce06cc1db83b9074e1044387872b0e521c340e2800301c202ec5a64003812e01c40019389071230d40938c61011a42ec9d9883708ce201c0de87f31c46349a0e2ca6100062ada0a9cfa906c23c6a001c00305ba06940a9912103ee012a0a9c7090d5e0dcc8f3879b027e054c82882530c4618d450781c483cf06cc1d382a4836706cc0c583ad082212d409141bf8cd21bbc2fb841d0e0506ce0c583b9075a1ca453f418b8822062a0afcb1902be06ca01cc6f106ea1b6c1e480390f55) (ReplayFast.packedGroup 6 0x11c5ca4005815200120e2c1c50009034e069800480d701ac00240e181c20012026c04d000903ae075800480e301c400241bf837e001200dc01b00090866a3180048187030c0024131826200120e5c1cb0009036606c8004805f00bc00242178716001210ac4cb000902ee05d8004840734ec002420187be00120fec67506cd058e0b18004813f027c002408d8cea02320fcc7e7000907de3fb800483eb50cc00241ef8cea09c20f3c26900090766101800483af328400241d5894200120e6c54f0009072633a924280eb19d403a41c78cea23220e0d49f000906f65238004836b2eac00241b1896a00120d7d465000906ae4198004833f19d41914197aa0e00120c7c675083d06262ac800482ef0b24002416ba8d600120b3d2b700090036006800482cb3f1c002404f809e00120b0d36f000905663fe800482af4be400241538b4200120a7d2830009048e2dd8004823b0a6c0024113910a0012081c4d70009007600e8004820317dc00240fd8cda001207dc653000903d6328800481db193c00240e78c020012072c5010009037e285800481bb1a5400240d58d1e0012063c697000903061d382a50a1102de2288f2308e902ce9e1944d020d02a602681f080af127427e852d099a4ba427686711cee4eba002c10d0009008e0968056800b008c002409787b2030201cc42b0071007e0cb801e803301b400c406b805e01aa043c0f50271021638980e680ff00b40e0407d805a0732033c02d22a901961fd8578800b00146234057a1e20e4430593cc80730494072400580ca001401c802308862f1402b83f3169607d461c4005815200e40118005178a0afc61c400580ca019c0d380231696022c1e0800506fe01f454d83bb00fe09f402580a30c9901fe0118b4b0da200e45ac8c3880fb01941e080a9034e008c04580390ae6025c0d5827d15fa0f5424b88c322d5019e0228064808f19540ec8086806700cc5ef40398072011c0de8023021a023201cc039129a011a01cc067008e00e4195802300fa043c2bb8bc5188e031c2ba8ced034e022c8638f5f0a1a1c2c885407d804630e2033c023011900e601c804780460fc201cc03900462e1c0328023008e311a032c02304e900e601c80a880af069c03e40398046110c61c8bc52322311c1f98afd0af221a486187cd008a2d2a019c02d0895008e086807f004608a401c8057015200cc1888cbe806700e402b80a9021e043403f83f90dc6143c01182290d9e01942af81a7008a2d54168806717aa0f04002870f06c600cca4040678dc602ca032c10d00fe015c05480390dc6008c0338085008a0192042c057015200e40868023045201fc1888b5506f60ef40d3800480cf00e402b80a9021e043403f802307ca019c5ea8085034e0f0404581171e890216086807f00ae02a41f280230072019c5ea810f0a1e08a41dd8aab034e106c0458113160e33a4333814e80af021402b810d00fe00e40118229034e02dc2af8375000a0e9c06a83f30d850356086807f004608a401c8057010a02dc0d386e306ea00141d383cd0886157c53e8f8910ae42cc8fd8206816f1b8c5aa844317aa02ce1d889d3160d0216011810d00fe32fc086805700fe00e4371872909de2ce41dd81f9016e2eb404b8ae7287e09c202bc039021a008c114807f008a32fc371850f0d9e157c39484ef074e479c07d834b08ae149c92a860f0fde0f4c45e4039821a008c114807f1892157c3948bff00ae02a42218bcd07e601cc1208b5100722a9202bc10d00fe008c624872917fe157c1f280848047008c0de80dc8047008c103810d00fe035428780b300461b3c06e81a7008a0dd400283a7079a2b1402b8a4e81bb008c573810d0e5201fa06ac023160102ce086802300fe0cf40868bd10166008c10340b3834e02a4086807f0d9e011405987c1232e218c43880d50a1e537c30687ea81ab42a406e40b3815201140d38567021a01fc05987a910d203545a883b127ba085206ac2d90dca043ca6f833f0c220d8c89983a7000902ce054804505b2069c2b3810d00fe1b94367873901aa037428780b30d4a046497d917c81bb2d4415c83b1033503560548567021a01fc37280230d562c04059c2d90d9e143c08786a5108a1c3c6744023821a01fc1fd80b3004615e443490c301aa03742b3857727fe4de409391ab016d0376a3a80d5821a01fc059802307f615e443490c30ace472c2ba84a70aee13645ee93ff0a321ac4238812703de46ac2c180a901aa079c0228a5e81ab075c06a837303a903565a094b716b5008e059810d00fe0fec06a80230ada159c0d393ff024e42a415c85310109008e05980d508222804086807f07f60374552804516a21f3401186e50dc202a40e38c5306ea14a462740dd816603540d3810d00fe0f34022800516a20dd41d889d30dca02a206ac10d1a0201fa059c10d00fe02cc68080b3037a2f32059c577016502de06f8a88816753c4086807f07f615e443487390cce159ca4a80b3177642a427e81410d1648e494a40b3821a05dc03f8563033602cc1d38123034e0dd400240b3824e02a408c810f219a067c7af4085808a2d4203fcc5500fe08a462e86cf010a000c8588c35016606d432a8b61011e2f84208855f0ad6025c06f864b224e217c9b18595162a107c048826a816701fc62e8085011e2f8462a82290d9e))) (q (q (ReplayFast.packedGroup 6 0x24393810d175d0026004856b00ae002408693790e4e2a2c27e856b0ada2fdc2af8031167600ec9b89126806304346008009006244845bc8127094a4b0201dc10d0012084459d865507764d1c3208ae8801f0e0c0049379021a003c39381e0801f00240869379025a1c9c0468a8b03221c8a004c10d0e4e2fdc00080050d9e158c39382050a22003c5bc800900b200ec167804705ba067410881dd0b86303c27d859923ea1ba404588070ee64ecc3f793f0808f00041028727000a2ebc02394b11819011e3938001040a003c004803b059e011c5d78b79000a125c31e85c32282303c2f185dd15d1011e5bc85110d9e001449a82110336170c42e9123181d00ee02c8009000208140028047007501660048727001e2de400082050a2200141d383cf03360674108885d2292170c607403b8e4e2ebc0968511092e158c367863d295e00ec2a38c0d126a345c403404780121c9c0078b79000208142888005092e158c3678b77024e52bc2a38c0d100e170c1c48c0f23ea0672004c00500021c9c102800f00122a2c02383a70776067416e93a500b205140454059800a000410287271516003c00480470ac6144424b83bb033a0e9c16e93a5024e151c40487e100d6201c3f981170d9e016403a93d311f501ae3418261098501665bc8f33021e3002023c7271516125c2b1863d0336215c0fe8987031e198411d83b527bd00265458b790ac61b3c5d782d904a20022007c0050002081424b87270ac61b3c31e800f175e011c54581e1051e08f442f88570cf24cec2ca8c0d181e01644c981fc808f000410285110e4e00142b18047113a0dcc16d85e31a521df460640478e4e003c5d78001040a01cc0ce400f800208142888005092e1c9c2b186cf05c607f403c867d03222fec4bd8525100e1cec1d38c0d0fe6011c9e5800f034a028403540798002081431e8005092e07f428887270ac606446008bfb12f644bc049873b074e024422e8467181a011c58d80e300d7022c32640478cc218f44c38a8b031e08ec1da8d6f0ee100c62b583c50e1203cc5ca80a9008d003e0ee804a800b0004018800508221cac00780bb0b9d003e002872b001e01ac0558003078a03ac0bf81c480d70e0c0078005082200c415c872b0036173c04782b118522e0c04c806b168630bc32183d715e9003e110872b000b0014007810d006201e40228b4280f302ac0188001185201cc2e7400f8062003a002c031000a003e0868bec800b069c1e08005001e03b2030c0e5018d003ea748031005a01840078a93054e0ed41e082a529d200c40228b4300f20eec81d400fa9d200c41e082a51852110c5c18087008a2d0c01986d105a20d8c2e7800f0a22170c9db8c3280c300c457a94e915c100c6394803102322b84098811915021c9c04a871300360ae403288690e72449c5978253224100c604a8137026604643db81310e4e006c030924525d202b4065935301d6022c07e80af0b26086406d80dd020e1934271877927ee25140188397211a02240d64061812a1c9c0308139026a02543938139003604c408c80eb0116036c80290ca8273006c1d381510286401411741358e4e04c408c809500a600540e2888d01b504c639381b082331c9c04a83c1034e03b6061803281b7000c076409581b60254393802e81b70254055871308161ca4570872701b6007415c84f50dc6064c4e98b2e81b71ca4000811917cd02563948727012a053c05587130002006c15c801916da2f9c1f6819300c21a3200cc1a7081e006204ac045012a04c402280ab07da0b6437286db0b9e1b3c394801b0572219c2878a81037e075406d8be9108a198c43487190ade00045f340958e522db201ac609006a1d2c04a4131808a07ba08dc06b172904662b782b881db269459740dd81ba031c076926081eb03d426840d781ca058a05fc3cd006502ce14980c6808703ec0a98282800b07c409e83c1032a010c0d380050166071c50940b3834e0f0405f80b302e102fe02184430afe04641e081a703e22f7c00f80c904b5010e021857f034e02fa021c11b01ae0f040d380428237110c97d810b8782222206bc1a711d102fe1e081fa816b02d40c040878782021c1e980bf222a06a422340bf834e07ec05ad005003d021e1e980bf034e15fc1e981a3078207c403dc6ff0df6147c3264079a81204d42e74019818604c2000c08709fa140c5ee86c709b2159ca7894950002070c06b807900f600642c08149064901ee06b86c72786086c125807b037608fc10f4079810e140c5ee86b10d7201e40e194f10002401426c9495021a012422480b5081d035e0e781d303a207aa043d467000304342538577292a53c42b38bdd034a069c0a1813f0282401436380870b22102404e80530216442406b850920ea41dc8398e2700023ba2043c10d0aee525404380530235021e043814502710406080818909b6031a110c57b02b1064e00183b107d5053e05582d31255007e00f8192814b02942338b6c80cf0404081814f018e03ec03341ad9de20c647fc81ad20bd086e1e888d8837b05a413d8faa830b39dc27381bd2611036607d80d883070b8c08b401f830a007c72881831e2901d60ed80748327064c58841df927246dc4eb41938ad2064a0ccc957018d061600f81850332391a054c65503be0ca2023c373078a22343d3879b0696) (ReplayFast.packedGroup 6 0x134161822b004e0d2c0664027800e0094026805e804b010c008c00b0021007e4f8857f003d004e00c80c68023001c03b80070032018400380e5000e00cc00993530192009c00c82170022075c97480d901ea533c00281ab06ae01fc01f807d015a083407e815700e6009405b848704120154193884713c6047c01b81550c32484c4f74037800e00644eb8075041d009e0038019002601842bf93530b1a001c013818c8027013c01b857f0026010201bc007009e00dc02682ef13e201ec04183d1109a432a041c10902760032027c04f010501ee003804d006200fa027c007006e16242c7804f0026057c115807a8107001c00c81d70b0e035a03ac0bd03bd01063ff814b008100de003801900c100ce0038019006601d4003803700be002c1da801b05de0f4412b81cd008e01a48208fbd0072418202fc00700320bbc0b08001039a00341e84037800e006400583b50076020c0b08015006e011c033805e8107001c1da803b00360bbc3268047022e4ba44f84057800e015a03dc13f019901de00c8033809a0182017c5130a8100661778019000e000407e801d01ce01dc27d804b001a080437e86f907a2131c17a40198032001c0174019800e069c3808019006501e6003821480ef13ec045407580020032014c0070051011602280098012006a039c10d063901c608681e880df04340c54063821a018a036c10d12f501ae086835a80d304341284067821a027202cc10d28f5014e0868c0e80a304345bc4049821a2ba2023c10d081100fe086840a807b04345ed4035821a3032016c10d17ed00860868bc6802f043461d4013802606dc4b04013828605740af400780021c9c00481a7021a001c045800b00660f045eb83cb16ae0b4c62580bf070a0fc41d380210026049c4dd814d0f8e1f048cb863f10c6316c0cd8529000a11cca794013801200cc1e08bd7047a0f2c5ab82d30c7a005c1e9802d24b6227c3e094090c7e13f462d878f0dde14a437e801318ad005e004803307822f5c05f8449007e23a4584841501fe067c4ee83ef0cfa27a45cb40078a721c9c0868009034e002c05f8033074e0f041e5803d0c7a005c50f8007179e2cb45e3897d12f22f6c2b892052162157c29487230e222ee4095812910be217442b85950fe650148b6852705aa42dc17b86170069001e096800716a62d342b88722800f04b450f82d30f8e01cc3e08007187614a490293c7188900f63938a6114fe01cc54e40278016009c014c033005e006608683c10031009e0868001001a102a010d005022a0d2c0148027004200f4004801d0aa205ac03080470fe24464081848703b216442c581bc808f00f40048115003a154403080f1022e1bc40058359044a13ec021c115007a002400e855102d600841a59005076a06f201ec11501e2045c378834b200a002c0d380bf005e00f42248359044a014409788ef030100f60d3800b017e010c08b802f005a00f44c085070eb6348a021c115004213f42c582e101d100f608b81a70016045401486f1007a15ac07492e90146012c0ff89d1090e11cc33d403d80160d2c08b802f005a010c1a981a7037202fc20881150042009c014832b200a0014238803d00da07fc05680a7090e13a42bf816e80870484092899f1976141a01ec04b015e078c0d087650eae00f4283861f0c4e4a340e4807702f205d402180c509c632346e884bb1b89010e6518c9300d2327201ec03d118e06640bc8083114614842bf89ae807f290c0c640118c3e189c06a400b876a011c02987010016065c0d780c70df61bfc00e804f01be161410a822101860ddc1be822d000218dc263800d0436059c0218407029a0632005c011008e007437f86fb0092002c118804d00a62494077801b016203a408489f1205615341a14011808e0134086870104620034492801b0016013402981d9007e0042024c0470e02012402bc0fb02450126067804d1d8d011e1da8009008e015c004837b008e014c1e0864d0146012202bc37b06fe0dd437f86fb00a61c0402483290b26028c326896f09aa0f34088816901ee180c17640478012014c1bf837b008e175c068864d0b0a10cc05a4047808e00241bd837f06ea1bfc37d8005021a1c044d7804900b200f423b8471005200ac08380670c3e015c9ad84bd03c6028405c4067a1e600240c389b103e2245c08540598e02014c4c084bf097202e406289ff00ae18dc0bd82e680af375433f8d6c808f00241bd8053087e01ea01eca230cfe19f4822403b88de0036004800d022600c401e80530b2200544468215076a06d42c380e1000a015c23b803a807b00340048047200a085400d83b501ca06d400289f108ee4ba402a861902fa00f2023c00d0e1200240238183022a0e942a886230245011e00d83b51285003600480e5001a011c077405781fa484425481f8808f002407e81e7001a03ac018821500360ed40028477008e03a430c80550c9a05cc1cb8226808f03f40f384770e124844023813707323eac0808203018e1be418a4047800a1c243de8183022a0d2c4108021037a02ca006c58700a60054446800901fa16440f380310e12056400680d3000a019c14e8185076a038401dc085137100c600480310442027a018c009049a0f1c038806f05c61bc420d804b022a05941ae400fa0fe15fc84040098e5600040868205001e)) (q (ReplayFast.packedGroup 4 0x1c0728007003e026c0e5401f800e01e400980a7034a03ac01f8079014e069400992110032007c0828147022a23a200fc013001e0e9c8f340198026011401280190046011c9748117003d009600c80230c62003c1d380130db605040ad8047008a4ba44c884b700b9008e00386290c62188403c8013006203ac0d280808033004c00c806f0019006600c8007002601e4002800f074e1b6c038802d00a207540df8477006a014c45c80690416012423381f32035006600c8067000e006c023811701ca0004974816300b615fc7a64019800e01e400280130036003c24b801900462e3c5f781d50ade00bc5f98ae30c0e2022011c007001e0ecc03c8005092e192400d80910026008c5b882230ade00bc0ea8809014a4eb2011c0071a32006c42a401980f200145b18ba5174615bc1fb8206801f001c007856b02ed003e000800f005a01ac036400f800e004c00d8005000201ac00c800f00462fe41f881b52366300c6738b72801f001c002800100d6006c0da8477001e0fc45f785c517e5003e0098425174e300c1e28467001d0066003801d00260f4ca0a83f909ea10945b94013800e085400880130c7200145998b3103361ce443480651571004e00880c1001a0faa008c0070036001c07280070026001c00c8011004a002c2c68057034a) (q (ReplayFast.packedGroup 3 0x1c0078003033621743f986cf00b2018c006852308ba119c08e808f0079003e1da800701ca001c008801d0026003c1d38079003e008c00c801b0076002c00a816d200a046c0348047072a40748308fbd211e084c0d94023863e13ec47d401f800e073400ec00701ca0ed400783a70032004c00e82df00f2001c00881f703ea031c002801b0e02039c0e0847709f608240f2876f0c32087401c81b30a910076003800f074e00640fb81f5018e004c0f6801d0e02070427d879b0642079414980ef076a00ac28e854d02d9006600783a70026006400f83710142012a00fc013001e0e9c00c82db00f2007c0ed80f8803f) (ReplayFast.packedGroup 1 0x16000c01480008007069c000c001001e01e4002872900c6000c00b800d004215c404b4003801e1ca403c80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31389 : (runProg 6 (evenMask 217) (s31389,get4 s31389 0) p31389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h87 h103 h108 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,Z7562,(R u1 Z4 1)⟩,⟨Z958,(R Z4607 u107 107),Z958,Z958⟩,⟨Z1586,(R Z5624 u107 107),Z1586,Z1586⟩,⟨(R u124 Z2710 124),Z6797,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3922,Z7745,(R u65 Z207 65)⟩,⟨Z1124,Z5115,Z1124,Z1124⟩,⟨(R Z1788 u39 39),Z5998,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2878,Z6947,Z2878,Z2878⟩⟩,⟨⟨(R Z461 u14 14),Z4257,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1310,(R (R Z5281 u87 87) u107 107),Z1310,Z1310⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6270,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7176,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u15 Z713 15),Z4421,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1441 u76 76),Z5450,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨(R u112 Z2482 112),Z6502,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3500,Z7373,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7603,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1618,(R Z5675 u107 107),Z1618,Z1618⟩,⟨(R u117 Z2740 117),Z6831,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4136,Z7837,(R u78 Z268 78)⟩,⟨Z1183,(R Z5159 u107 107),Z1183,Z1183⟩,⟨(R u117 Z1905 117),Z6054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2921 57),Z7005,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4293,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,Z5328,Z1336,Z1336⟩,⟨Z2154,Z6326,Z2154,Z2154⟩,⟨(R Z3260 u128 128),Z7205,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4454,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1497,Z5509,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6556,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,Z7432,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,Z7656,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5058 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1649,(R Z5767 u106 106),Z1649,Z1649⟩,⟨(R u53 Z2757 53),Z6892,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1228,(R Z5200 u87 87),Z1228,Z1228⟩,⟨Z1945,Z6138,Z1945,Z1945⟩,⟨(R u121 Z2941 121),Z7072,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4337,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1367,Z5359,Z1367,Z1367⟩,⟨(R Z2316 u61 61),Z6386,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,Z7248,Z3352,Z3352⟩⟩,⟨⟨Z873,Z4497,Z873,Z873⟩,⟨(R u78 Z1529 78),(R Z5545 u106 106),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2610,Z6614,Z2610,Z2610⟩,⟨Z3593,Z7461,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,Z7701,(R u4 Z158 4)⟩,⟨Z1090,Z5087,Z1090,Z1090⟩,⟨Z1720,Z5859,Z1720,Z1720⟩,⟨(R u53 Z2810 53),Z6922,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4208 u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5235 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2012 103),Z6202,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z3010 57),Z7119,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4381 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1393,Z5414,Z1393,Z1393⟩,⟨(R u62 Z2356 62),Z6453,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3465,Z7288,Z3465,Z3465⟩⟩,⟨⟨Z908,(R Z4573 u106 106),Z908,Z908⟩,⟨Z1560,Z5583,Z1560,Z1560⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,⟨Z3675,Z7509,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,Z7574,(R u1 Z14 1)⟩,⟨(R Z968 u87 87),Z4625,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1602 u79 79),Z5638,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u53 Z2724 53),Z6803,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3942,Z7772,(R u65 Z214 65)⟩,⟨Z1128,Z5123,Z1128,Z1128⟩,⟨(R u4 Z1822 4),Z6014,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2898,Z6973,Z2898,Z2898⟩⟩,⟨⟨Z493,Z4262,Z493,Z493⟩,⟨Z1316,(R Z5291 u87 87),Z1316,Z1316⟩,⟨Z2072,Z6298,Z2072,Z2072⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7182,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4430 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1459,(R Z5472 u106 106),Z1459,Z1459⟩,⟨(R u112 Z2489 112),Z6533,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3527,Z7398,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7628,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4689,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 Z1622 64),Z5686,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u117 Z2744 117),Z6842,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,Z4141,Z281,Z281⟩,⟨Z1191,Z5166,Z1191,Z1191⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6066,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7025,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u15 Z612 15),Z4300,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1340,Z5334,Z1340,Z1340⟩,⟨(R Z2160 u44 44),Z6337,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7219,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u112 Z804 112),Z4467,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1501,Z5515,Z1501,Z1501⟩,⟨Z2572,Z6562,Z2572,Z2572⟩,⟨Z3574,Z7440,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,Z7665,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5065 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1657 u128 128),(R Z5792 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6904,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u68 Z366 68),Z4186,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u87 87),(R (R Z5212 u87 87) u106 106),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z1968,Z6154,Z1968,Z1968⟩,⟨(R u121 Z2945 121),Z7082,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4353,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1373,(R Z5376 u106 106),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6406,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z7257,Z3359,Z3359⟩⟩,⟨⟨Z885,Z4510,Z885,Z885⟩,⟨Z1537,(R Z5553 u107 107),Z1537,Z1537⟩,⟨Z2620,Z6630,Z2620,Z2620⟩,⟨Z3613,Z7475,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,Z7708,(R u68 Z164 68)⟩,⟨Z1099,Z5094,Z1099,Z1099⟩,⟨Z1734,Z5958,Z1734,Z1734⟩,⟨(R u117 Z2833 117),Z6928,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4218 u87 87) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5246 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2025 103),Z6217,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z3014 57),Z7128,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4389,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1418 u60 60),Z5427,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2383 78),Z6462,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨Z915,(R Z4586 u106 106),Z915,Z915⟩,⟨Z1564,Z5593,Z1564,Z1564⟩,⟨Z2670,Z6744,Z2670,Z2670⟩,⟨Z3692,Z7518,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z7584,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4632,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1606,Z5649,Z1606,Z1606⟩,⟨(R u53 Z2729 53),Z6814,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3970,Z7791,Z228⟩,⟨Z1138,Z5132,Z1138,Z1138⟩,⟨(R u4 Z1834 4),Z6030,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2907 u128 128),Z6989,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z517,(R Z4273 u106 106),Z517,Z517⟩,⟨Z1325,(R Z5303 u87 87),Z1325,Z1325⟩,⟨(R u57 Z2089 57),Z6308,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7191,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u15 Z721 15),Z4437,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1471 u61 61),(R Z5480 u107 107),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6538,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3534,Z7409,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3800,Z7639,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4694,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 Z1626 64),Z5698,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u117 Z2749 117),Z6860,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4150 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1207,Z5179,Z1207,Z1207⟩,⟨Z1925,Z6086,Z1925,Z1925⟩,⟨(R u121 Z2933 121),Z7040,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z4314,Z619,Z619⟩,⟨Z1348,(R Z5342 u106 106),Z1348,Z1348⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩,⟨⟨Z833,(R Z4478 u107 107),Z833,Z833⟩,⟨(R u62 Z1507 62),(R Z5522 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2582,Z6578,Z2582,Z2582⟩,⟨Z3581,Z7447,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,Z7685,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z5072 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u65 Z1689 65),(R Z5806 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2782 117),Z6908,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4196 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R Z5222 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1974,Z6178,Z1974,Z1974⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7091,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u78 Z688 78),Z4365,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1381,(R Z5386 u107 107),Z1381,Z1381⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨Z3376,Z7263,Z3376,Z3376⟩⟩,⟨⟨Z892,(R Z4557 u106 106),Z892,Z892⟩,⟨(R Z1548 u126 126),Z5560,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2634,Z6664,Z2634,Z2634⟩,⟨Z3635,Z7489,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z175,Z3886,Z7728,Z175⟩,⟨Z1103,Z5102,Z1103,Z1103⟩,⟨(R (R Z1760 u100 100) u106 106),Z5972,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6935,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4234 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1291,(R Z5253 u87 87),Z1291,Z1291⟩,⟨(R u103 Z2029 103),Z6234,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7139,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z704 78),Z4404,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1422,(R Z5434 u107 107),Z1422,Z1422⟩,⟨(R u15 Z2414 15),Z6478,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3481,Z7304,Z3481,Z3481⟩⟩,⟨⟨Z930,(R Z4597 u107 107),Z930,Z930⟩,⟨Z1568,(R Z5609 u106 106),Z1568,Z1568⟩,⟨(R Z2691 u60 60),Z6760,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3708,Z7527,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,Z7595,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4645,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1614,(R Z5668 u106 106),Z1614,Z1614⟩,⟨(R (R u53 Z2736 53) u61 61),Z6823,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z254 u14 14),Z4128,Z7805,(R Z254 u14 14)⟩,⟨Z1153,(R Z5151 u106 106),Z1153,Z1153⟩,⟨(R u53 Z1888 53),Z6042,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2911 u128 128),Z6997,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4281,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1329,Z5315,Z1329,Z1329⟩,⟨(R u121 Z2126 121),Z6314,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3237 u61 61),Z7196,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z725 15),Z4448,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1485,Z5495,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6545,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,Z7423,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,Z7644,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4717,Z1023,Z1023⟩,⟨Z1637,(R (R Z5757 u106 106) u107 107),Z1637,Z1637⟩,⟨Z2753,Z6879,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z4158,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1222,(R Z5195 u87 87),Z1222,Z1222⟩,⟨Z1935,Z6126,Z1935,Z1935⟩,⟨(R u121 Z2937 121),Z7050,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4322,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1358,Z5348,Z1358,Z1358⟩,⟨Z2295,Z6362,Z2295,Z2295⟩,⟨Z3331,Z7242,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z851 65),Z4490,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u62 Z1515 62),Z5527,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2602,Z6592,Z2602,Z2602⟩,⟨Z3586,Z7453,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,Z7693,(R u4 Z154 4)⟩,⟨Z1082,(R Z5078 u106 106),Z1082,Z1082⟩,⟨(R u65 Z1700 65),Z5828,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2789 117),Z6913,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z384,(R Z4202 u87 87),Z384,Z384⟩,⟨(R u57 Z1248 57),(R Z5229 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2005 103),Z6193,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7107,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4370,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1389,Z5403,Z1389,Z1389⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,⟨Z3417,Z7274,Z3417,Z3417⟩⟩,⟨⟨Z899,(R Z4566 u106 106),Z899,Z899⟩,⟨(R u15 Z1556 15),Z5572,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2658,Z6694,Z2658,Z2658⟩,⟨Z3645,Z7493,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3902,Z7738,(R u1 Z182 1)⟩,⟨Z1115,Z5107,Z1115,Z1115⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨Z2865,Z6940,Z2865,Z2865⟩⟩,⟨⟨Z436,(R Z4249 u87 87),Z436,Z436⟩,⟨Z1299,(R (R Z5269 u87 87) u106 106),Z1299,Z1299⟩,⟨(R (R Z2055 u39 39) u48 48),Z6253,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7159,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u15 Z709 15),Z4417,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1431,Z5442,Z1431,Z1431⟩,⟨(R u112 Z2430 112),Z6494,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩,⟨⟨Z941,(R Z4602 u107 107),Z941,Z941⟩,⟨(R u15 Z1572 15),(R Z5617 u107 107),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2699,Z6787,Z2699,Z2699⟩,⟨Z3716,Z7533,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,Z7567,(R u1 Z9 1)⟩,⟨(R Z964 u87 87),(R Z4608 u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1592,Z5626,Z1592,Z1592⟩,⟨(R Z2715 u100 100),Z6798,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u65 Z208 65),Z3923,Z7755,(R u65 Z208 65)⟩,⟨Z1125,(R Z5117 u106 106),Z1125,Z1125⟩,⟨(R Z1790 u39 39),Z6000,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u64 Z2879 64),Z6949,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z462 u14 14),Z4258,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1311,(R (R Z5284 u87 87) u107 107),Z1311,Z1311⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6272,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7178,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4422,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1447,Z5453,Z1447,Z1447⟩,⟨(R u112 Z2484 112),Z6518,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,Z7384,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,Z7608,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4677,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 Z1619 64),(R Z5676 u107 107),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u117 Z2741 117),Z6833,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4137,Z7838,(R u78 Z269 78)⟩,⟨Z1184,(R Z5160 u107 107),Z1184,Z1184⟩,⟨(R u117 Z1907 117),Z6060,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2922 57),Z7006,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R Z5330 u106 106),Z1337,Z1337⟩,⟨(R Z2157 u44 44),Z6328,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3261 u128 128),Z7206,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z798 78),Z4456,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1498,(R Z5511 u106 106),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6557,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3568,Z7434,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,Z7657,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5060 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1654 u128 128),(R Z5778 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6898,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z353 4),Z4173,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u87 87),(R Z5203 u87 87),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1948,Z6140,Z1948,Z1948⟩,⟨(R u121 Z2942 121),Z7073,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4345,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1368,Z5362,Z1368,Z1368⟩,⟨(R Z2318 u61 61),Z6390,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,Z7251,Z3353,Z3353⟩⟩,⟨⟨Z877,Z4498,Z877,Z877⟩,⟨Z1531,(R Z5546 u106 106),Z1531,Z1531⟩,⟨Z2611,Z6618,Z2611,Z2611⟩,⟨Z3594,Z7462,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3879,Z7702,(R u68 Z159 68)⟩,⟨Z1093,Z5088,Z1093,Z1093⟩,⟨Z1724,Z5865,Z1724,Z1724⟩,⟨(R u53 Z2817 53),Z6923,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4213 u87 87) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5237 u87 87) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2021 103),Z6206,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z3011 57),Z7122,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4382 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1394,Z5418,Z1394,Z1394⟩,⟨(R u62 Z2365 62),Z6454,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3467,Z7295,Z3467,Z3467⟩⟩,⟨⟨Z911,(R Z4574 u106 106),Z911,Z911⟩,⟨(R u15 Z1561 15),(R Z5588 u106 106),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2666,Z6721,Z2666,Z2666⟩,⟨Z3677,Z7512,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7576,(R u1 Z15 1)⟩,⟨(R Z969 u87 87),Z4626,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1603 u79 79) u87 87),Z5639,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u53 Z2725 53),Z6808,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3954,Z7773,(R u65 Z218 65)⟩,⟨Z1130,Z5126,Z1130,Z1130⟩,⟨(R u4 Z1825 4),Z6018,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2901,Z6976,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z500 15),Z4264,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1317,(R Z5298 u87 87),Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z6302,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7184,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4432 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1461,(R Z5475 u107 107),Z1461,Z1461⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6534,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3528,Z7400,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3794,Z7633,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1623,Z5693,Z1623,Z1623⟩,⟨(R u117 Z2745 117),Z6845,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4142,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1197,Z5168,Z1197,Z1197⟩,⟨(R u117 Z1914 117),Z6070,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2930 121),Z7031,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4309,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1341,Z5336,Z1341,Z1341⟩,⟨Z2161,Z6338,Z2161,Z2161⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7221,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z811,Z4468,Z811,Z811⟩,⟨Z1502,Z5516,Z1502,Z1502⟩,⟨Z2573,Z6564,Z2573,Z2573⟩,⟨Z3575,Z7441,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,Z7674,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5067 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1658 u128 128),(R Z5795 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6905,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u68 Z367 68),Z4188,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u87 87),(R Z5216 u87 87),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z1971,Z6162,Z1971,Z1971⟩,⟨Z2946,Z7085,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z685 78),Z4354,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1374,(R Z5378 u106 106),Z1374,Z1374⟩,⟨Z2325,Z6409,Z2325,Z2325⟩,⟨Z3372,Z7259,Z3372,Z3372⟩⟩,⟨⟨Z887,Z4511,Z887,Z887⟩,⟨(R u78 Z1538 78),(R Z5554 u107 107),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2621,Z6638,Z2621,Z2621⟩,⟨Z3620,Z7477,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,Z7719,(R u68 Z166 68)⟩,⟨Z1100,Z5096,Z1100,Z1100⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨(R u117 Z2834 117),Z6929,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4220 u87 87) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5248 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2026 103),Z6218,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z3015 57),Z7131,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4398,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1419 u60 60),Z5430,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6470,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3473,Z7299,Z3473,Z3473⟩⟩,⟨⟨Z916,(R Z4587 u106 106),Z916,Z916⟩,⟨(R u15 Z1565 15),Z5594,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2678,Z6751,Z2678,Z2678⟩,⟨Z3694,Z7522,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z7586,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4633,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1611,(R (R Z5663 u106 106) u107 107),Z1611,Z1611⟩,⟨(R u53 Z2731 53),Z6819,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3971,Z7797,(R Z249 u14 14)⟩,⟨Z1146,Z5137,Z1146,Z1146⟩,⟨(R u4 Z1837 4),Z6032,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2908,Z6990,Z2908,Z2908⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4274 u106 106),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1326,(R Z5306 u87 87),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z6309,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7192,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z722 15),Z4438,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1472 u61 61),Z5482,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6541,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3536,Z7412,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,Z7640,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4705,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1633,Z5701,Z1633,Z1633⟩,⟨(R u117 Z2750 117),Z6871,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4154 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1208,Z5182,Z1208,Z1208⟩,⟨Z1929,Z6102,Z1929,Z1929⟩,⟨(R u121 Z2934 121),Z7042,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4317,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,(R Z5343 u107 107),Z1349,Z1349⟩,⟨(R Z2210 u44 44),Z6354,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,Z7234,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R Z4480 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u62 Z1509 62),(R Z5523 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2585,Z6586,Z2585,Z2585⟩,⟨Z3582,Z7449,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,Z7688,(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z5074,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u65 Z1692 65),(R Z5807 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2783 117),Z6909,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4198 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R Z5223 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u57 Z2954 57),Z7096,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4366,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1384,(R Z5389 u107 107),Z1384,Z1384⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,⟨Z3380,Z7265,Z3380,Z3380⟩⟩,⟨⟨Z894,(R Z4558 u106 106),Z894,Z894⟩,⟨Z1553,Z5561,Z1553,Z1553⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,⟨Z3639,Z7490,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3888,Z7733,(R u1 Z176 1)⟩,⟨Z1104,Z5103,Z1104,Z1104⟩,⟨(R (R Z1762 u100 100) u106 106),Z5974,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6936,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4236 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1293,(R Z5254 u87 87),Z1293,Z1293⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u121 Z3036 121),Z7145,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4405,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u124 Z1424 124),Z5435,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u15 Z2417 15),Z6482,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3483,Z7337,Z3483,Z3483⟩⟩,⟨⟨Z935,(R Z4598 u107 107),Z935,Z935⟩,⟨(R u15 Z1569 15),(R Z5611 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2692 u60 60),Z6775,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3710,Z7528,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,Z7597,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4646,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 Z1615 64),(R Z5671 u106 106),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u117 Z2737 117),Z6825,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4130,Z7806,(R u78 Z256 78)⟩,⟨Z1154,(R Z5153 u106 106),Z1154,Z1154⟩,⟨(R u53 Z1891 53),Z6046,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2917 57),Z6998,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,Z5323,Z1330,Z1330⟩,⟨(R u121 Z2128 121),Z6316,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z7198,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z728 15),Z4449,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1487,Z5498,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6546,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3548,Z7424,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,Z7648,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4718,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1638,(R (R Z5760 u106 106) u107 107),Z1638,Z1638⟩,⟨(R u53 Z2754 53),Z6884,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4166,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1223,(R Z5196 u87 87),Z1223,Z1223⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u121 Z2938 121),Z7068,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4329 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1359,Z5351,Z1359,Z1359⟩,⟨Z2296,Z6366,Z2296,Z2296⟩,⟨Z3337,Z7244,Z3337,Z3337⟩⟩,⟨⟨Z859,Z4493,Z859,Z859⟩,⟨(R u62 Z1518 62),Z5528,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2607,Z6594,Z2607,Z2607⟩,⟨Z3587,Z7455,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3875,Z7694,(R u4 Z155 4)⟩,⟨Z1084,Z5080,Z1084,Z1084⟩,⟨(R u65 Z1703 65),Z5831,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2806,Z6914,Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4204 u87 87),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5230 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u103 Z2008 103),Z6194,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7112,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4372,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1390,Z5404,Z1390,Z1390⟩,⟨Z2348,Z6442,Z2348,Z2348⟩,⟨Z3418,Z7279,Z3418,Z3418⟩⟩,⟨⟨Z901,(R Z4568 u106 106),Z901,Z901⟩,⟨Z1557,Z5576,Z1557,Z1557⟩,⟨Z2660,Z6716,Z2660,Z2660⟩,⟨Z3651,Z7502,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3910,Z7739,(R u1 Z186 1)⟩,⟨Z1116,Z5109,Z1116,Z1116⟩,⟨Z1773,Z5989,Z1773,Z1773⟩,⟨(R u64 Z2868 64),Z6942,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z440,(R Z4250 u87 87),Z440,Z440⟩,⟨Z1300,(R (R Z5272 u87 87) u106 106),Z1300,Z1300⟩,⟨(R Z2056 u48 48),Z6254,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7161,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u15 Z710 15),Z4418,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u124 Z1433 124),(R Z5444 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6496,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3493,Z7364,Z3493,Z3493⟩⟩,⟨⟨Z942,(R Z4604 u107 107),Z942,Z942⟩,⟨(R u15 Z1573 15),(R Z5619 u107 107),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u124 Z2701 124),Z6789,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3718,Z7542,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3735,Z7569,(R u1 Z10 1)⟩,⟨(R Z966 u87 87),(R Z4617 u107 107),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5628,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u53 Z2721 53),Z6800,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3927,Z7763,(R u65 Z212 65)⟩,⟨Z1126,Z5119,Z1126,Z1126⟩,⟨(R u103 Z1803 103),Z6002,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2892,Z6950,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z472 78),Z4260,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1313,(R Z5286 u87 87),Z1313,Z1313⟩,⟨(R u112 Z2070 112),Z6278,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7179,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4424,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1450,(R Z5465 u106 106),Z1450,Z1450⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6520,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3505,Z7386,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z7619,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4678,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1620,(R Z5679 u107 107),Z1620,Z1620⟩,⟨(R u117 Z2742 117),Z6835,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4138,Z7840,(R u78 Z274 78)⟩,⟨Z1185,(R Z5161 u107 107),Z1185,Z1185⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6061,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2927 57),Z7009,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4297,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R Z5331 u107 107),Z1338,Z1338⟩,⟨(R Z2158 u44 44),Z6334,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3263,Z7211,Z3263,Z3263⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4465,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1499,(R Z5512 u107 107),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6560,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3569,Z7435,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,Z7661,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1039 53),(R Z5061 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1655 u128 128),(R Z5782 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u53 Z2759 53),Z6901,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4174,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u87 87),(R Z5204 u87 87),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z1949,Z6142,Z1949,Z1949⟩,⟨(R u121 Z2943 121),Z7078,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4346,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1370,(R (R Z5373 u106 106) u107 107),Z1370,Z1370⟩,⟨(R Z2319 u61 61),Z6394,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3355,Z7253,Z3355,Z3355⟩⟩,⟨⟨Z879,Z4500,Z879,Z879⟩,⟨(R u78 Z1532 78),(R Z5547 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,⟨Z3595,Z7464,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,Z7703,(R u68 Z160 68)⟩,⟨Z1097,Z5089,Z1097,Z1097⟩,⟨Z1726,Z5914,Z1726,Z1726⟩,⟨(R u53 Z2819 53),Z6924,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4214 u87 87) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R Z5241 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2023 103),Z6210,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z3012 57),Z7124,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4385 u107 107),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1395,Z5419,Z1395,Z1395⟩,⟨(R u112 Z2376 112),Z6456,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3470,Z7296,Z3470,Z3470⟩⟩,⟨⟨Z913,(R Z4576 u106 106),Z913,Z913⟩,⟨Z1562,(R Z5589 u107 107),Z1562,Z1562⟩,⟨Z2667,Z6725,Z2667,Z2667⟩,⟨Z3690,Z7513,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z7579,(R u1 Z16 1)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨(R (R Z1604 u79 79) u87 87),Z5642,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u53 Z2726 53),Z6809,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3958,Z7778,(R u65 Z219 65)⟩,⟨Z1134,(R Z5128 u106 106),Z1134,Z1134⟩,⟨(R u4 Z1828 4),Z6020,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2904,Z6982,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z506 15),Z4265,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1320,(R Z5299 u87 87),Z1320,Z1320⟩,⟨Z2083,Z6304,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7185,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4433 u107 107),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1469 u61 61),(R Z5476 u107 107),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6536,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3530,Z7401,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,Z7634,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 Z1624 64),Z5694,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u117 Z2747 117),Z6848,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4144,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1203,Z5171,Z1203,Z1203⟩,⟨(R u117 Z1917 117),Z6078,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2931 121),Z7032,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4310,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1346,Z5339,Z1346,Z1346⟩,⟨(R Z2162 u44 44),Z6340,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 (R (R Z3289 u48 48) u60 60) 64),Z7223,(R u64 (R (R Z3289 u48 48) u60 60) 64),(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4473 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 Z1504 62),Z5517,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2576,Z6570,Z2576,Z2576⟩,⟨Z3577,Z7444,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,Z7675,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5068 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u1 Z1663 1),(R Z5802 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2763 53),Z6906,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4190 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1234,(R Z5218 u87 87),Z1234,Z1234⟩,⟨Z1972,Z6170,Z1972,Z1972⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7086,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u78 Z686 78),Z4355,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1375,(R Z5381 u106 106),Z1375,Z1375⟩,⟨Z2334,Z6410,Z2334,Z2334⟩,⟨Z3373,Z7261,Z3373,Z3373⟩⟩,⟨⟨Z888,Z4512,Z888,Z888⟩,⟨(R u78 Z1540 78),(R Z5555 u107 107),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2622,Z6646,Z2622,Z2622⟩,⟨Z3621,Z7483,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3884,Z7720,(R u68 Z169 68)⟩,⟨Z1101,Z5098,Z1101,Z1101⟩,⟨Z1736,Z5966,Z1736,Z1736⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6932,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4230 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R (R Z5249 u87 87) u107 107),Z1282,Z1282⟩,⟨(R u103 Z2027 103),Z6221,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7133,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4400,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1420 u60 60),Z5431,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨Z3475,Z7301,Z3475,Z3475⟩⟩,⟨⟨Z917,(R Z4588 u106 106),Z917,Z917⟩,⟨Z1566,Z5597,Z1566,Z1566⟩,⟨Z2689,Z6756,Z2689,Z2689⟩,⟨Z3696,Z7523,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z7588,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4634,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1612,(R Z5664 u106 106),Z1612,Z1612⟩,⟨(R u53 Z2732 53),Z6820,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4122 u87 87),Z7799,(R Z250 u14 14)⟩,⟨Z1147,(R (R Z5148 u106 106) u107 107),Z1147,Z1147⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R Z2909 u128 128),Z6992,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4276 u106 106),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1327,(R Z5309 u87 87),Z1327,Z1327⟩,⟨(R u57 Z2100 57),Z6310,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z3216 64),Z7193,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u15 Z723 15),Z4445,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1473 u61 61),Z5484,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2507,Z6542,Z2507,Z2507⟩,⟨Z3538,Z7419,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7641,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4706,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1634,Z5704,Z1634,Z1634⟩,⟨(R u117 Z2751 117),Z6872,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4156 u107 107),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1219,Z5186,Z1219,Z1219⟩,⟨Z1931,Z6110,Z1931,Z1931⟩,⟨(R u121 Z2935 121),Z7044,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4318,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1350,Z5344,Z1350,Z1350⟩,⟨(R Z2212 u44 44),Z6358,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7236,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z843 65),Z4481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1511,Z5524,Z1511,Z1511⟩,⟨Z2599,Z6588,Z2599,Z2599⟩,⟨Z3583,Z7450,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,Z7689,(R u4 Z152 4)⟩,⟨(R Z1070 u87 87),Z5075,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u65 Z1694 65),(R Z5813 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4200 u87 87),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1244 57),(R (R Z5225 u87 87) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1976,Z6186,Z1976,Z1976⟩,⟨(R u57 Z2955 57),Z7098,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4368,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1387,Z5393,Z1387,Z1387⟩,⟨Z2345,Z6422,Z2345,Z2345⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩,⟨⟨Z895,(R Z4560 u106 106),Z895,Z895⟩,⟨Z1554,Z5562,Z1554,Z1554⟩,⟨Z2639,Z6668,Z2639,Z2639⟩,⟨Z3641,Z7491,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3891,Z7735,(R u1 Z180 1)⟩,⟨Z1113,(R Z5105 u106 106),Z1113,Z1113⟩,⟨(R Z1763 u106 106),Z5978,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4238 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1294,(R Z5257 u87 87),Z1294,Z1294⟩,⟨(R (R Z2052 u39 39) u48 48),Z6246,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z3038 121),Z7148,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4406,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u124 Z1427 124),Z5437,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u15 Z2420 15),Z6486,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩,⟨⟨Z938,(R Z4600 u107 107),Z938,Z938⟩,⟨(R u15 Z1570 15),(R Z5613 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u124 Z2694 124),Z6779,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3712,Z7529,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,Z7601,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4648,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u64 Z1616 64),(R Z5672 u107 107),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u117 Z2738 117),Z6826,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4133,Z7812,(R u78 Z262 78)⟩,⟨Z1155,(R Z5156 u106 106),Z1155,Z1155⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6048,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2918 57),Z7001,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,Z5326,Z1331,Z1331⟩,⟨(R (R Z2131 u106 106) u107 107),Z6318,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R Z3258 u128 128),Z7199,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z731 15),Z4450,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1495,Z5499,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6553,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3550,Z7425,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,Z7649,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4719,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1640,(R Z5762 u106 106),Z1640,Z1640⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6886,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z347 4),Z4168,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z5198 u87 87) u106 106),Z1224,Z1224⟩,⟨Z1939,Z6129,Z1939,Z1939⟩,⟨(R u121 Z2939 121),Z7069,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4330 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1363,(R Z5353 u106 106),Z1363,Z1363⟩,⟨Z2300,Z6370,Z2300,Z2300⟩,⟨Z3341,Z7245,Z3341,Z3341⟩⟩,⟨⟨Z864,Z4494,Z864,Z864⟩,⟨Z1527,Z5531,Z1527,Z1527⟩,⟨Z2608,Z6602,Z2608,Z2608⟩,⟨Z3589,Z7457,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,Z7695,(R u4 Z156 4)⟩,⟨Z1087,Z5082,Z1087,Z1087⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u53 Z2807 53),Z6917,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4205 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z5231 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2010 103),Z6197,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2981 121),Z7114,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4373,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨Z2353,Z6450,Z2353,Z2353⟩,⟨Z3420,Z7281,Z3420,Z3420⟩⟩,⟨⟨Z903,(R Z4569 u106 106),Z903,Z903⟩,⟨Z1558,Z5577,Z1558,Z1558⟩,⟨Z2661,Z6717,Z2661,Z2661⟩,⟨Z3671,Z7503,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3915,Z7741,(R u65 Z202 65)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨Z1779,Z5990,Z1779,Z1779⟩,⟨(R u64 Z2876 64),Z6943,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z450,(R Z4252 u87 87),Z450,Z450⟩,⟨Z1302,(R (R Z5273 u87 87) u106 106),Z1302,Z1302⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6262,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7167,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u15 Z711 15),Z4419,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u124 Z1435 124),(R Z5445 u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u103 Z2441 103),Z6498,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3496,Z7366,Z3496,Z3496⟩⟩,⟨⟨Z945,(R Z4605 u107 107),Z945,Z945⟩,⟨Z1580,(R Z5620 u107 107),Z1580,Z1580⟩,⟨(R u124 Z2703 124),Z6793,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3719,Z7553,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7570,(R u1 Z12 1)⟩,⟨Z967,(R Z4620 u107 107),Z967,Z967⟩,⟨(R Z1601 u87 87),Z5631,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u53 Z2722 53),Z6802,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3934 u106 106),Z7764,(R u65 Z213 65)⟩,⟨Z1127,Z5121,Z1127,Z1127⟩,⟨(R (R Z1815 u100 100) u107 107),Z6006,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2895,Z6972,Z2895,Z2895⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4261,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1315,(R Z5288 u87 87),Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z6294,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7180,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4429 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1455,(R Z5469 u106 106),Z1455,Z1455⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6526,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3506,Z7392,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,Z7627,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4680,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 Z1621 64),Z5683,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u117 Z2743 117),Z6839,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z277,Z4140,Z7849,Z277⟩,⟨Z1186,(R Z5164 u107 107),Z1186,Z1186⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6062,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2928 57),Z7023,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,Z4298,Z599,Z599⟩,⟨Z1339,Z5332,Z1339,Z1339⟩,⟨(R Z2159 u44 44),Z6336,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7216,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z4466,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1500,Z5513,Z1500,Z1500⟩,⟨Z2560,Z6561,Z2560,Z2560⟩,⟨Z3570,Z7438,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,Z7663,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5063 u87 87) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1656 u128 128),(R Z5785 u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4185,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1231 u87 87),(R Z5207 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1950,Z6146,Z1950,Z1950⟩,⟨(R u121 Z2944 121),Z7079,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4350,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1372,(R Z5374 u106 106),Z1372,Z1372⟩,⟨(R Z2320 u61 61),Z6402,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3357,Z7254,Z3357,Z3357⟩⟩,⟨⟨Z882,Z4509,Z882,Z882⟩,⟨(R u78 Z1534 78),(R Z5550 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2618,Z6622,Z2618,Z2618⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,Z7706,(R u68 Z162 68)⟩,⟨Z1098,(R Z5093 u107 107),Z1098,Z1098⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨(R u53 Z2821 53),Z6926,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4217 u87 87) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5243 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2024 103),Z6212,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3013 57),Z7126,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4386 u107 107),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1415,Z5423,Z1415,Z1415⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6458,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3471,Z7297,Z3471,Z3471⟩⟩,⟨⟨Z914,(R Z4585 u106 106),Z914,Z914⟩,⟨(R u15 Z1563 15),Z5590,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2669,Z6734,Z2669,Z2669⟩,⟨Z3691,Z7516,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7580,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4629,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5646,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u53 Z2728 53),Z6810,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3959,Z7783,Z225⟩,⟨Z1135,(R Z5129 u107 107),Z1135,Z1135⟩,⟨(R u4 Z1831 4),Z6022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2906 u128 128),Z6986,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4266,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1322,(R Z5302 u87 87),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z6306,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7190,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4436 u107 107),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1470 u61 61),(R Z5477 u107 107),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2495 112),Z6537,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3531,Z7407,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7637,Z35⟩,⟨(R u68 Z1012 68),Z4693,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 Z1625 64),Z5697,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u117 Z2748 117),Z6852,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z4149 u106 106),Z334,Z334⟩,⟨Z1205,Z5178,Z1205,Z1205⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u121 Z2932 121),Z7038,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨Z1347,Z5340,Z1347,Z1347⟩,⟨Z2206,Z6342,Z2206,Z2206⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),(R Z4474 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1505,Z5520,Z1505,Z1505⟩,⟨Z2581,Z6572,Z2581,Z2581⟩,⟨Z3579,Z7445,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,Z7683,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5069 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1680,(R Z5803 u107 107),Z1680,Z1680⟩,⟨(R u117 Z2780 117),Z6907,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4194 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R Z5221 u87 87),Z1235,Z1235⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7089,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z687 78),Z4356,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1377,(R Z5382 u107 107),Z1377,Z1377⟩,⟨Z2336,Z6412,Z2336,Z2336⟩,⟨Z3375,Z7262,Z3375,Z3375⟩⟩,⟨⟨Z891,(R (R Z4553 u106 106) u107 107),Z891,Z891⟩,⟨(R u78 Z1543 78),(R Z5558 u107 107),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2623,Z6662,Z2623,Z2623⟩,⟨Z3632,Z7484,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),Z3885,Z7727,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1102,Z5101,Z1102,Z1102⟩,⟨Z1744,Z5970,Z1744,Z1744⟩,⟨(R u117 Z2843 117),Z6934,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4232 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5250 u87 87),Z1288,Z1288⟩,⟨(R u103 Z2028 103),Z6226,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7135,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4402,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1421,(R Z5433 u106 106),Z1421,Z1421⟩,⟨Z2413,Z6477,Z2413,Z2413⟩,⟨Z3477,Z7303,Z3477,Z3477⟩⟩,⟨⟨Z924,(R Z4589 u107 107),Z924,Z924⟩,⟨(R u15 Z1567 15),(R (R Z5608 u106 106) u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2690 u60 60),Z6758,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3707,Z7525,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,Z7589,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4636,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 Z1613 64),(R Z5667 u106 106),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u53 Z2735 53),Z6821,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z4126,Z7801,Z251⟩,⟨Z1151,(R Z5149 u106 106),Z1151,Z1151⟩,⟨(R u53 Z1879 53),Z6038,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2910 u128 128),Z6995,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4277 u107 107),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1328,Z5314,Z1328,Z1328⟩,⟨(R u57 Z2102 57),Z6312,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3221 64),Z7194,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4446,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1476,Z5487,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6544,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,Z7421,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3805,Z7643,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z4708,Z1018,Z1018⟩,⟨Z1635,(R (R Z5753 u106 106) u107 107),Z1635,Z1635⟩,⟨(R u117 Z2752 117),Z6878,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4157,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1221,Z5189,Z1221,Z1221⟩,⟨Z1933,Z6114,Z1933,Z1933⟩,⟨(R u121 Z2936 121),Z7049,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4321,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1353,Z5346,Z1353,Z1353⟩,⟨Z2215,Z6361,Z2215,Z2215⟩,⟨Z3325,Z7238,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),Z4482,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u62 Z1513 62),Z5526,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2601,Z6590,Z2601,Z2601⟩,⟨Z3585,Z7451,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,Z7691,(R u4 Z153 4)⟩,⟨Z1076,Z5076,Z1076,Z1076⟩,⟨(R u65 Z1698 65),Z5827,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2786 117),Z6911,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4201 u87 87),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1245 57),(R (R Z5226 u87 87) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u103 Z2004 103),Z6190,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2956 57),Z7099,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4369,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨Z2346,Z6426,Z2346,Z2346⟩,⟨Z3413,Z7268,Z3413,Z3413⟩⟩,⟨⟨Z897,(R Z4565 u106 106),Z897,Z897⟩,⟨Z1555,Z5565,Z1555,Z1555⟩,⟨Z2646,Z6690,Z2646,Z2646⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3892,Z7737,(R u1 Z181 1)⟩,⟨Z1114,(R Z5106 u107 107),Z1114,Z1114⟩,⟨(R (R Z1764 u100 100) u106 106),Z5982,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u64 Z2864 64),Z6938,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4240 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R (R (R Z5268 u87 87) u106 106) u107 107),Z1296,Z1296⟩,⟨(R (R Z2054 u39 39) u48 48),Z6248,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u121 Z3040 121),Z7150,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4408,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u124 Z1429 124),Z5439,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6493,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3489,Z7349,Z3489,Z3489⟩⟩,⟨⟨Z940,(R Z4601 u107 107),Z940,Z940⟩,⟨Z1571,(R Z5616 u106 106),Z1571,Z1571⟩,⟨(R u124 Z2697 124),Z6785,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3713,Z7531,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,Z7602,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4673,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1617,(R Z5674 u107 107),Z1617,Z1617⟩,⟨(R u117 Z2739 117),Z6827,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4134,Z7813,(R u78 Z263 78)⟩,⟨Z1182,(R Z5157 u107 107),Z1182,Z1182⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),Z7003,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4292,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,Z5327,Z1335,Z1335⟩,⟨Z2141,Z6322,Z2141,Z2141⟩,⟨(R Z3259 u128 128),Z7202,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨Z1496,Z5505,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6554,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3563,Z7428,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,Z7654,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1033 53),Z4720,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1643,(R Z5764 u106 106),Z1643,Z1643⟩,⟨(R u53 Z2756 53),Z6888,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4169,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1226,(R (R Z5199 u87 87) u107 107),Z1226,Z1226⟩,⟨Z1942,Z6130,Z1942,Z1942⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4334 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1364,(R Z5354 u107 107),Z1364,Z1364⟩,⟨Z2308,Z6372,Z2308,Z2308⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩,⟨⟨Z869,Z4496,Z869,Z869⟩,⟨Z1528,(R Z5543 u106 106),Z1528,Z1528⟩,⟨Z2609,Z6606,Z2609,Z2609⟩,⟨Z3591,Z7458,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7699,(R u4 Z157 4)⟩,⟨Z1088,Z5084,Z1088,Z1088⟩,⟨Z1718,Z5856,Z1718,Z1718⟩,⟨(R u53 Z2808 53),Z6920,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4206 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5234 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2011 103),Z6198,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2999,Z7116,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z695 78),Z4374,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1392,Z5411,Z1392,Z1392⟩,⟨(R u62 Z2354 62),Z6452,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z7287,Z3424,Z3424⟩⟩,⟨⟨Z905,(R Z4570 u106 106),Z905,Z905⟩,⟨(R u15 Z1559 15),Z5580,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2663,Z6718,Z2663,Z2663⟩,⟨Z3674,Z7508,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3919,Z7744,(R u65 Z206 65)⟩,⟨Z1123,Z5114,Z1123,Z1123⟩,⟨(R Z1787 u39 39),Z5994,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2877 64),Z6946,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z456,Z4254,Z456,Z456⟩,⟨Z1305,(R (R Z5276 u87 87) u106 106),Z1305,Z1305⟩,⟨(R u103 Z2059 103),Z6266,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7173,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u15 Z712 15),Z4420,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u124 Z1438 124),Z5448,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6500,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3498,Z7367,Z3498,Z3498⟩⟩,⟨⟨Z952,(R Z4606 u107 107),Z952,Z952⟩,⟨Z1583,(R Z5621 u107 107),Z1583,Z1583⟩,⟨(R u124 Z2707 124),Z6796,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3721,Z7561,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31389 ok31389)
