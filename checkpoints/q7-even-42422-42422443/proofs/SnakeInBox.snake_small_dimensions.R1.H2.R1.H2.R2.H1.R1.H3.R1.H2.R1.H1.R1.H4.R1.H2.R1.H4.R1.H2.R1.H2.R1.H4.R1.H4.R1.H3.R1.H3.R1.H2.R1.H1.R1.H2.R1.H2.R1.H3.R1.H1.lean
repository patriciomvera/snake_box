import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 8560181050895361425440) (lf 90117)) (node (lf 6715398561535624495238) (lf 138547525812324) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015844192430) (lf 1135019264605716556) (lf 105015844192430) (lf 105015844192430)) (node (lf 614443) (lf 6789122472035066576908) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 3252619) (lf 1153025970023153712) (lf 1646745)) (node (lf 130304812884109) (lf 11543429164) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 1022420478901846028) (lf 13758980235) (lf 13758980235)) (node (lf 132507057660081) (lf 738668410388643854) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 12080701492) (lf 1153035867104346182) (lf 1204243)) (node (lf 12148170915) (lf 12080627764) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1022407286104293408) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 101161244229652) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364831690892) (lf 16912449541) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279136297) (lf 1035930176930496570) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564335777) (lf 891816086956720188) (lf 14564335777) (lf 14564335777)) (node (lf 3211543) (lf 891795195766030358) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3424599) (lf 8560081973902582349860) (lf 1597575)) (node (lf 11342766245) (lf 11677319198) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 1035944470581657684) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023323630321834) (lf 8560081960708442816524) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 3383707) (lf 1153024871048380472) (lf 13624270987)) (node (lf 105015240155307) (lf 1035922479141126188) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082885) (lf 1022420479036063758) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 1153024868229808142) (lf 974931) (lf 974931))) (node (node (lf 10182981059645083369476) (lf 12214255623) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 98964503035956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1022408385884373028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68726792364093) (lf 1044949469739221012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1318945) (lf 1080976069681348684) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (node (lf 107598678058756990325784612) (lf 1044959920871243838) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227941) (lf 7010555466210603302938) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8560226089090658467876) (lf 1105927)) (node (lf 12550774955) (lf 737310) (lf 12550774955) (lf 12550774955)) (node (lf 12027736550504451858438) (lf 138546787582038) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16980484269) (lf 7969930265536739541004) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 9060679710) (lf 140749837140024) (lf 1171471)) (node (lf 8781505959783715618958) (lf 116559910174766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027382927) (lf 124806918242324) (lf 14027382927) (lf 14027382927)) (node (lf 2056403) (lf 972859988789870612) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1135009369000722439) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796951) (lf 12214845494) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 7231844335302459260950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013838499) (lf 116557293224020) (lf 12013838499) (lf 12013838499)) (node (lf 9224227823600260169882) (lf 16912449626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 1153035864151556122) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335897) (lf 3342697) (lf 855775194840023078) (lf 335897)) (node (lf 90673421238059478307651620) (lf 138546787336222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 9298240003512342544486) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 6493947546356924235790) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 936853182272372798) (lf 3288473613)) (node (lf 132503030833297) (lf 95665968070702) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 1022420479572934678) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852433461) (lf 936838887815544852) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 737287) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 12482986042) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191309338) (lf 1130506872911527992) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326217) (lf 7010591492808599076886) (lf 3326217) (lf 3326217))) (node (node (lf 810740302977712260) (lf 9060728918) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139100905971885) (lf 16912466044) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506789404841) (lf 738667307118788620) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 6936804522011184791584) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 1153035864554209312) (lf 548871)) (node (lf 8486322024707295297670) (lf 1080990363466727526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819284142) (lf 1080976068808933452) (lf 12819284142) (lf 12819284142)) (node (lf 2056429) (lf 8560009903114404757516) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3449251) (lf 7674737344151785357360) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 131952938975276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 1022435872064864268) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419117745) (lf 747675609643401230) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570207763) (lf 98964972716084) (lf 1153040265822011472) (lf 5570207763)) (node (lf 12282388627) (lf 954862083089530932) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1022418281220735008) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164280) (lf 103360267517972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022454287) (lf 1032197) (lf 18144022454287) (lf 18144022454287)) (node (lf 11511025036863824265240) (lf 116561923440716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859683) (lf 972880880249536572) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 972859989058846742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7231952429390097743908) (lf 1335443)) (node (lf 11879653541) (lf 95664222879774) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289283) (lf 6711623766) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584194637) (lf 7231952416195958210572) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3506559) (lf 8560145035292481929272) (lf 1155085)) (node (lf 131403519221927) (lf 1135001672419835948) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 1022435872199081998) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1153030365788028942) (lf 679987) (lf 679987))) (node (node (lf 30238650327059) (lf 100064484425782) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 1080962875072053300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098997070630109380) (lf 1022424878559035428) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14020088513050138345532) (lf 127550328897556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 158331889238032) (lf 1135019265209892940) (lf 158331889238032) (lf 158331889238032)) (node (lf 94905178124558541550665770) (lf 14228111444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 1022435875822960708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 6936804518712649908250) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3424613) (lf 1153049058962374692) (lf 581639)) (node (lf 11745452171) (lf 983070) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 138546787418202) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1153049057351761932) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961376916589078724614) (lf 11543085061) (lf 882808887232200764) (lf 9961376916589078724614)) (node (lf 62125695688721) (lf 126455514972206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1663119) (lf 124807857881108) (lf 1663119) (lf 1663119)) (node (lf 1728691) (lf 936833390257324052) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 13690830855) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680279) (lf 100064014549046) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 846773493613166640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 720658409925640214) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 6040502279) (lf 1351717) (lf 1351717)) (node (lf 68723570860077) (lf 983140) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 140752723837016) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 1153049058291286042) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3285391) (lf 1153035864956862502) (lf 1187975)) (node (lf 97318390292645) (lf 783720899202629676) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1135033558391292006) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 7674539167076483022862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 954858787574546478) (lf 140750239793214) (lf 5436219409)) (node (lf 1080961229026295952) (lf 100067638165556) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1974481) (lf 1022431474689376278) (lf 1974481) (lf 1974481)) (node (lf 138554908508340) (lf 936839987327189012) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 50031738707987) (lf 819207) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 12483231802) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605909) (lf 1022431476971077688) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 8560117995003019984918) (lf 3326221) (lf 3326221))) (node (node (lf 56628540203047) (lf 131950455947354) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 8855392030659290234956) (lf 1564735) (lf 1564735)) (node (lf 128108541313192) (lf 972854491231715340) (lf 128108541313192) (lf 128108541313192)) (node (lf 3277117) (lf 828750298540867616) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286739) (lf 3260753) (lf 1044923081460252704) (lf 286739)) (node (lf 3825541159) (lf 138547391594616) (lf 3825541159) (lf 3825541159)) (node (lf 13624713411) (lf 116556688965716) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431))) (node (node (lf 2885804043) (lf 3375485) (lf 1153035865627951152) (lf 2885804043)) (node (lf 26941189349415) (lf 7822338316140471222316) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 124804099375118) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818464107209818288) (lf 1153018271159943182) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013723795) (lf 1080962875676033076) (lf 1044953867785830488) (lf 12013723795)) (node (lf 33538930286643) (lf 9298113875234985246772) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076883) (lf 1022424878290599968) (lf 51133264076883) (lf 51133264076883)) (node (lf 1024123) (lf 104459779162132) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121423) (lf 954875276826345479) (lf 34636831121423) (lf 34636831121423)) (node (lf 101717107974313) (lf 126457528238156) (lf 101717107974313) (lf 101717107974313)) (node (lf 811043) (lf 1044959920737026108) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 1153049058022850582) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3391835) (lf 7010609514903689986084) (lf 1089541)) (node (lf 15637815465) (lf 12214255646) (lf 15637815465) (lf 15637815465)) (node (lf 954873085387358340) (lf 8053882966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693613) (lf 8560117989505461846028) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 116557158711303) (lf 8560172056890246201400) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027697804) (lf 140752723230734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 8560262105793049591822) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571364) (lf 112162400469046) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134154714497220) (lf 124805576359972) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445872513900345131196) (lf 7231817313704694988822) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 116557158760532) (lf 1319057) (lf 1319057)) (node (lf 94905178124557991190806554) (lf 16107044950) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135805324288199) (lf 1022431477910601798) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326247) (lf 8560117997202043240474) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1153018272770555942) (lf 1630343)) (node (lf 1417261) (lf 112156226453534) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 138546921832538) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 140747017977870) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 918828890909671468) (lf 1153035866433257532) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 11677974574) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 16845078548) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 936836688792256532) (lf 8121131109) (lf 8121131109))) (node (node (lf 5973155865) (lf 14227767303) (lf 5973155865) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 9298239977124063477814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900403601495359512) (lf 1022431476434206768) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 9060515926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1423205656064065580) (lf 15436021862) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 66527500738601) (lf 17181728860) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211577) (lf 6789149504627947126816) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187973) (lf 3457393) (lf 7231952435987167510576) (lf 1187973)) (node (lf 103915460059277) (lf 7527082324569524437036) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 138001326563388) (lf 15638143177) (lf 15638143177)) (node (lf 13577312604388730732592) (lf 6789122473134578204686) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026940559) (lf 1080959577141149742) (lf 1153030369411907652) (lf 14026940559)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 1022405086678351898) (lf 16174948557) (lf 16174948557)) (node (lf 8121147479) (lf 891809487940616212) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 9076653869361651925158) (lf 8855392020763685584954) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287667276) (lf 101163324899384) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3260687) (lf 8560136009401529499670) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120685952419553286) (lf 9060728922) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 34638576082975) (lf 1035940071327055948) (lf 34638576082975) (lf 34638576082975)) (node (lf 893027) (lf 6493929530858903093260) (lf 893027) (lf 893027)) (node (lf 3547567) (lf 846764697050382368) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1153012775078117412) (lf 1335429)) (node (lf 7046766629) (lf 138547391611004) (lf 7046766629) (lf 7046766629)) (node (lf 8338874188302428700867) (lf 1080980466318475348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859755) (lf 7231916387398939181068) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3473789) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 34637904994319) (lf 1080958476085805100) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 1022408384407977998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958563) (lf 8560117990604973473806) (lf 958563) (lf 958563))) (node (node (lf 945853788618670227) (lf 98964973010996) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33538930286613) (lf 98964502954036) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 124805307924512) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072827) (lf 936857579513495572) (lf 2072827) (lf 2072827))) (node (node (lf 34636696838159) (lf 112159246467148) (lf 34636696838159) (lf 34636696838159)) (node (lf 101717040857240) (lf 13691240524) (lf 101717040857240) (lf 101717040857240)) (node (lf 59930430971941) (lf 140754334220348) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293473) (lf 7674566195271317061658) (lf 3293473) (lf 3293473)))) (node (node (node (lf 565253) (lf 3539291) (lf 1153025969217847332) (lf 565253)) (node (lf 3959791659) (lf 1135009369000722462) (lf 3959791659) (lf 3959791659)) (node (lf 56630687883331) (lf 126452293746774) (lf 56630687883331) (lf 56630687883331)) (node (lf 16980517101) (lf 855760901188861964) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611021453) (lf 1105950) (lf 8560226100085774745656) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 837765196256067630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712331) (lf 124805307432980) (lf 1712331) (lf 1712331)) (node (lf 2023651) (lf 1153049057485979662) (lf 2023651) (lf 2023651))) (node (node (lf 100065759912070) (lf 102263507681338) (lf 100065759912070) (lf 100065759912070)) (node (lf 1098981675319574692) (lf 12214632502) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104419557713788998) (lf 846767996055027750) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 1153006177068728342) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3422855203) (lf 1035944471588290644) (lf 3422855203) (lf 3422855203)) (node (lf 9224227824150620029098) (lf 819290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 855768597770256410) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204805) (lf 3211625) (lf 8560118003799113007142) (lf 204805)) (node (lf 26941055082509) (lf 1135023662652096542) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1135039055815114852) (lf 5973352521) (lf 5973352521)) (node (lf 16175194287) (lf 7674521152677973508110) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731791) (lf 1080958476085460999) (lf 140750105575484) (lf 2214731791)) (node (lf 132503030849709) (lf 1135002771931185198) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513254010118275088) (lf 1022407285433204758) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8389566549) (lf 140748226035732) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458905) (lf 704519) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 1135007170112225334) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311240331416) (lf 140752723509296) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211529) (lf 7969786155846221561878) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499043) (lf 8926462038) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685107373) (lf 138554572243056) (lf 12685107373) (lf 12685107373)) (node (lf 108807751456828358694338600) (lf 6789041407241773760524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326265) (lf 7674638256163890004000) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1253521) (lf 3424627) (lf 7674692308155511570480) (lf 1253521)) (node (lf 103915728511117) (lf 819749698637578284) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521091) (lf 1022399588180606988) (lf 6107521091) (lf 6107521091)) (node (lf 132507191877809) (lf 7969714093854136991758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 837768495663366196) (lf 8560262135479863541828) (lf 11879587985)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 1022431474957811738) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 140749299908628) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894349) (lf 983045) (lf 12684894349) (lf 12684894349)) (node (lf 9076653868811560468630) (lf 102261293006906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105553) (lf 140754334187576) (lf 2105553) (lf 2105553)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360931) (lf 131950455947364) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 1135019264605634636) (lf 69823216672815) (lf 69823216672815)) (node (lf 909387) (lf 675616916093714444) (lf 909387) (lf 909387)) (node (lf 3293509) (lf 1153025968949411872) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 7969930276531855818784) (lf 90119)) (node (lf 8486285992611741450374) (lf 8926511204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015844192430) (lf 8855473095452583051340) (lf 105015844192430) (lf 105015844192430)) (node (lf 109412288176133264657432618) (lf 7674566187574735667212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3375481) (lf 7674728336952530599984) (lf 1646761)) (node (lf 6936768500368374268044) (lf 11543461932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663171) (lf 1022424876948422668) (lf 1663171) (lf 1663171)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 918833288956182580) (lf 140750776664134) (lf 1543675923)) (node (lf 12148170899) (lf 918833286741590068) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1022408385615937568) (lf 5839151123) (lf 5839151123)) (node (lf 66528306077753) (lf 1044936275599491092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12617728140) (lf 16912523388) (lf 12617728140) (lf 12617728140)) (node (lf 66524279136281) (lf 1080966173204283450) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248755873) (lf 1022425979681292348) (lf 17248755873) (lf 17248755873)) (node (lf 3227927) (lf 7969930271034297679894) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3178841) (lf 1153018272636338212) (lf 1204363)) (node (lf 11879653543) (lf 918829986595848222) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 9298194957620464107604) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 1153018271025725452) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3408255) (lf 7674701319752812838968) (lf 11476885643)) (node (lf 97318524510351) (lf 1080958476085919788) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1022424877082640398) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 855762000700489742) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 12214919222) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593337364) (lf 8855473082258443518004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1022418281489170468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675347548) (lf 140751447654420) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1297054836638023696) (lf 1080976069815566412) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638710399027) (lf 131955623329876) (lf 34638710399027) (lf 34638710399027)) (node (lf 107598678076771388835266596) (lf 140754334236734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 7674638252865355120666) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3514795) (lf 1153035864822644772) (lf 122887)) (node (lf 11611234443) (lf 819230) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 8456699990) (lf 15503794375) (lf 15503794375)) (node (lf 15906480301) (lf 1153035863212032012) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603766799) (lf 138547525812254) (lf 1153049060304551992) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 11677646894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712271) (lf 103360737280020) (lf 1712271) (lf 1712271)) (node (lf 2056371) (lf 82469546278932) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 1135009369739460666) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 918834387595395126) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 124805710577702) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249050865) (lf 7305631311597431685142) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476983971) (lf 116557159055444) (lf 11476983971) (lf 11476983971)) (node (lf 1548349) (lf 1032282) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 140752723771472) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 972862188082102298) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3359083) (lf 8560145025396877279270) (lf 598041)) (node (lf 90673421238059478307651596) (lf 1135039055815114782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1080990362862747750) (lf 14564270279) (lf 14564270279)) (node (lf 62129856913489) (lf 6789095451536813932558) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 11678031918) (lf 1153035866567475262) (lf 5435957261)) (node (lf 797232803100295312) (lf 95665968152622) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712333) (lf 1022421579084578838) (lf 1712333) (lf 1712333)) (node (lf 16980549845) (lf 90166127788052) (lf 16980549845) (lf 16980549845))) (node (node (lf 50029859659795) (lf 1106010) (lf 50029859659795) (lf 50029859659795)) (node (lf 135802102669463) (lf 12483067962) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 882806688678707256) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7674674279463350894614) (lf 3195149) (lf 3195149))) (node (node (lf 810742502000967812) (lf 126452763508826) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091061) (lf 954875276960628812) (lf 16980091061) (lf 16980091061)) (node (lf 131957033582792) (lf 792710503452540940) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506491) (lf 7010591498306157215776) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 972865486616985632) (lf 155659)) (node (lf 1384489) (lf 126452897874022) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 1135019264740130892) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 1153009474932572172) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3473785) (lf 1153030368069730352) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 11543707692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 124803965747212) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107210014928) (lf 1153012773601722382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812127763) (lf 98964972798004) (lf 1044949469739319376) (lf 1812127763)) (node (lf 12550824099) (lf 954862083760619572) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 846764697520144416) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466033208) (lf 1044938474622779412) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636831121435) (lf 1089662) (lf 34636831121435) (lf 34636831121435)) (node (lf 94300641405253634983526424) (lf 13690912844) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 827491) (lf 1022435875286089788) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 1153040261929697302) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3293529) (lf 828752497564123172) (lf 1597587)) (node (lf 12416524453) (lf 1135002771930857502) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 138546787336278) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584194605) (lf 7674674273965792755724) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 1153025970560024632) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 94566456688684) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697860) (lf 124804099964942) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 111830139851395718072385586) (lf 936826793993306126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47830836371475) (lf 1080963975053443126) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447589) (lf 1135006070466347060) (lf 103916265447589) (lf 103916265447589)) (node (lf 118761551708356) (lf 1022425978070679588) (lf 118761551708356) (lf 118761551708356)) (node (lf 114852565098911132447113276) (lf 17180622868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297054836638023696) (lf 112159112544332) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 94905178124558541550665754) (lf 737366) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798918) (lf 124807723843652) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 7010591495007622332442) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3457381) (lf 6789194543922755797030) (lf 1171591)) (node (lf 12550758563) (lf 16912449566) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 126451891093594) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 792711602964168718) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 11543814188) (lf 1153029269363392572) (lf 9961448974183116652550)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630351) (lf 124808529051668) (lf 1630351) (lf 1630351)) (node (lf 9224480056518695862450) (lf 84668569567252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 13691314252) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 100063611928630) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1022420481317765168) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 9060434006) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 16912449636) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 140754334449752) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 738678305993293856) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3375473) (lf 140748629180454) (lf 1253511)) (node (lf 97318390292621) (lf 9297942734051098345516) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 1135039055815180400) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 693632414114856974) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 95666437832750) (lf 1153049060707205182) (lf 9731956877)) (node (lf 1080961228892078224) (lf 102266661453876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712273) (lf 124804636835862) (lf 1712273) (lf 1712273)) (node (lf 2023543) (lf 91265639432212) (lf 2023543) (lf 2023543))) (node (node (lf 10404224882845061103626) (lf 1106020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135802505322647) (lf 138550948364346) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725718605901) (lf 972878681226281016) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 8926462042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 954875279242330188) (lf 34638576148527) (lf 34638576148527)) (node (lf 1080992019110232232) (lf 76971988123660) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309885) (lf 8560118000500578123808) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 140748226527264) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 138547525812344) (lf 7046766631) (lf 7046766631)) (node (lf 14161584323) (lf 116554944168020) (lf 14161584323) (lf 14161584323)) (node (lf 1958091) (lf 738667310877016076) (lf 1958091) (lf 1958091))) (node (node (lf 5033385995) (lf 3391869) (lf 1153040263674527792) (lf 5033385995)) (node (lf 34637904994343) (lf 8855392013067104190508) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 1022399588314824718) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464106941382832) (lf 6936804512115580141582) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161207443) (lf 98964972961844) (lf 140751984623704) (lf 14161207443)) (node (lf 31339638579237) (lf 954862085505450036) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 1022425977802244128) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040507) (lf 1044939574134423572) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 112159112216652) (lf 17044242358287) (lf 17044242358287)) (node (lf 101717107974297) (lf 131955086458956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892579) (lf 140750105632828) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3440987) (lf 846766896073637924) (lf 106501)) (node (lf 15637881001) (lf 100061598367774) (lf 15637881001) (lf 15637881001)) (node (lf 954875284410613892) (lf 138546787418198) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389501005) (lf 1153022669072302092) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731940491) (lf 8926183431) (lf 1153029269094957112) (lf 9731940491)) (node (lf 105015105904783) (lf 102266258800686) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062962225558880396) (lf 140754333843470) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 1153040261392826382) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 12483354682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 116560447045686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154915848388) (lf 1044959919126413348) (lf 134154915848388) (lf 134154915848388)) (node (lf 1153060609606975676) (lf 7305604289999667413014) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1335331) (lf 116557158842452) (lf 1335331) (lf 1335331)) (node (lf 105016045559979) (lf 983126) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108608413863) (lf 1022435875957178438) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375405) (lf 1153022670011826202) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3408231) (lf 6936804525309719674918) (lf 139271)) (node (lf 26941055131661) (lf 1135019264605519902) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 1080990361923141732) (lf 5436416069) (lf 5436416069)) (node (lf 8523735087) (lf 6789077437138304417806) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 94566926286892) (lf 972880879779774524) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 9298077843139431333934) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 127558583386132) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131093) (lf 972865486348091412) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 14228185172) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407757334) (lf 1080963974583681078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601361141784) (lf 1022435874480783408) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 126452897726550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 138553901154406) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642313) (lf 140753059471464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227961) (lf 8560036935707285307424) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253509) (lf 3482023) (lf 828759094633889840) (lf 1253509)) (node (lf 103915728511141) (lf 7822230229749414133804) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 124807724097604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 141303419363561) (lf 7231844330904412749838) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805715085) (lf 95665565057031) (lf 7969930296323065118788) (lf 10805715085)) (node (lf 3557187619) (lf 12080300084) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1022413882771505178) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 936845484885409812) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797005) (lf 16107217008) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 1080966172667199546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777873) (lf 1044959920468590648) (lf 1777873) (lf 1777873)) (node (lf 3178773) (lf 1153024868766679062) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120685952352403462) (lf 126452763508836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705583) (lf 1135019264605601868) (lf 69823216705583) (lf 69823216705583)) (node (lf 893003) (lf 6789077436038792790028) (lf 893003) (lf 893003)) (node (lf 3195205) (lf 1153024869437767712) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 6789194542823244169252) (lf 1138823)) (node (lf 3825606697) (lf 138546921832455) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 116556286427220) (lf 1613893) (lf 1613893)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3506557) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 34637770711055) (lf 1135001672419557420) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 1022413881966198798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958547) (lf 1153022669206519822) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 98964502642695) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1035926877187637300) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 137999447457824) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1044943972181000212) (lf 2056379) (lf 2056379))) (node (node (lf 10551816850933027127318) (lf 112159112331340) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 833265998702641304) (lf 14227783764) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 57731139018789) (lf 1022424880303865918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 720660608948895770) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3195229) (lf 1153030367264423972) (lf 1155205)) (node (lf 3959808043) (lf 13690830878) (lf 3959808043) (lf 3959808043)) (node (lf 12027664485213765386246) (lf 131949449314390) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175177933) (lf 7969876222341210996748) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758505101) (lf 112159246352414) (lf 1153035866164822072) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 9297996778346138517550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415695) (lf 124805575901204) (lf 14027415695) (lf 14027415695)) (node (lf 2023635) (lf 720658405899026452) (lf 2023635) (lf 2023635))) (node (node (lf 100065692762246) (lf 1080966174076698682) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098981675520925860) (lf 131953610063926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104419557713788950) (lf 1022420480646676518) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 6125039690877872898070) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422871587) (lf 1080980467862077524) (lf 3422871587) (lf 3422871587)) (node (lf 9224227824150620029082) (lf 15435874394) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 1022435876628267088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 1153025968546758682) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3228009) (lf 1153022670817132582) (lf 204817)) (node (lf 33538393350157) (lf 8053768222) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 138546787582052) (lf 7047094345) (lf 7047094345)) (node (lf 1958119) (lf 675618015605342222) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 1080958477629521964) (lf 1153049060572987452) (lf 3288473615)) (node (lf 132503030849705) (lf 95665968037934) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226405969936) (lf 1022408384944848918) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566517) (lf 792723697592205332) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563942553) (lf 1106006) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 112162668904506) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 140754334122032) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 792716003963699222) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 9060679766) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021037) (lf 16107159664) (lf 139100906021037) (lf 139100906021037)) (node (lf 108807751488355205487591464) (lf 7674485122781442850828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 792721501521838112) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384593) (lf 3473779) (lf 846773493143404592) (lf 1384593)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107521035) (lf 1022405085738827788) (lf 6107521035) (lf 6107521035)) (node (lf 141303419347177) (lf 720654011879129102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14027071633) (lf 12080021509) (lf 1153040265016705092) (lf 14027071633)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5839167571) (lf 124804905271322) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 855785088431357972) (lf 7986798679) (lf 7986798679))) (node (node (lf 103364831690892) (lf 1089656) (lf 103364831690892) (lf 103364831690892)) (node (lf 1515577) (lf 102262635266106) (lf 1515577) (lf 1515577)) (node (lf 1712289) (lf 855787289937690684) (lf 1712289) (lf 1712289)) (node (lf 3293461) (lf 7674728322658879438870) (lf 3293461) (lf 3293461))) (node (node (lf 127005338427555) (lf 8926462052) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672799) (lf 112158642487372) (lf 69823216672799) (lf 69823216672799)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 882793494069411872) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3375437) (lf 936836689597956128) (lf 155655)) (node (lf 8486322021408760414342) (lf 9060728932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819316918) (lf 1035940072535146572) (lf 12819316918) (lf 12819316918)) (node (lf 1958125) (lf 7969714092754625363980) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 882802290162434096) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 11543543852) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1022425976460066828) (lf 1663115) (lf 1663115)) (node (lf 141303419314353) (lf 6936723447322287325198) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 1153049061244076102) (lf 1812111379)) (node (lf 12550856883) (lf 9298077846437966217268) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1022413883174158368) (lf 6107586627) (lf 6107586627)) (node (lf 66527500640313) (lf 140749836845076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12617777292) (lf 16912449543) (lf 12617777292) (lf 12617777292)) (node (lf 66524279119913) (lf 9298239979323086733370) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248690337) (lf 936852083230507068) (lf 17248690337) (lf 17248690337)) (node (lf 3277079) (lf 936831192039817238) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3211609) (lf 6936804524210208047140) (lf 1335435)) (node (lf 12416524455) (lf 95663283355678) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 1080980466855444564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194661) (lf 6936804511016068513804) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3441023) (lf 7969849224932702535736) (lf 13624369291)) (node (lf 105015240155303) (lf 8855473077860397006892) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 1022425976594284558) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 1153025967741452302) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 918834388467810358) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 1035926878395613236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 846766896543399972) (lf 119311307530437) (lf 119311307530437)) (node (lf 14020088513050675347516) (lf 1044953867785797652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297054836638023696) (lf 112159112495180) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638710399003) (lf 14228062292) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892455) (lf 1022425980218163268) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 792718202986954778) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3375461) (lf 1044925280483508260) (lf 188423)) (node (lf 11745452195) (lf 15435874334) (lf 11745452195) (lf 11745452195)) (node (lf 15503777987) (lf 126450683117658) (lf 15503777987) (lf 15503777987)) (node (lf 1135039063399170220) (lf 1153040261258608652) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 25840603750411) (lf 8926511134) (lf 855787289467928636) (lf 25840603750411)) (node (lf 1450033) (lf 11677679662) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 124807186710548) (lf 16040730767) (lf 16040730767)) (node (lf 1859795) (lf 1044917583901540372) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 13690830853) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 9298077847537477845046) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 1044959919260631078) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249042672) (lf 7674566193072293806102) (lf 17249042672) (lf 17249042672))) (node (node (lf 12013854883) (lf 116556688949255) (lf 12013854883) (lf 12013854883)) (node (lf 33539064504365) (lf 15435874404) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243941) (lf 124809066020952) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162419) (lf 1044919782925369370) (lf 3162419) (lf 3162419)))) (node (node (node (lf 598057) (lf 3391851) (lf 1153025969352065062) (lf 598057)) (node (lf 90673421238057828838834188) (lf 138546787581982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1135033558257041510) (lf 15638012103) (lf 15638012103)) (node (lf 62129722695729) (lf 7231817309306648477710) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604689) (lf 11678048302) (lf 1153040264614051902) (lf 3288604689)) (node (lf 1080961229026328744) (lf 9298239972726016966702) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16174948557) (lf 1022424877619511318) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 1044925280483049492) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859659787) (lf 819205) (lf 50029859659787) (lf 50029859659787)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 1022424879901212728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 7969822184643240591382) (lf 3244301) (lf 3244301))) (node (node (lf 810742502202318980) (lf 126452897726554) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091053) (lf 954875277900152908) (lf 16980091053) (lf 16980091053)) (node (lf 131957033582760) (lf 828739301008375820) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522875) (lf 7674674284960909033504) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3211601) (lf 8560262115688654241824) (lf 286731)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 5033730115) (lf 116554944135252) (lf 5033730115) (lf 5033730115)) (node (lf 1941675) (lf 6493992581253686394892) (lf 1941675) (lf 1941675))) (node (node (lf 2885787659) (lf 3187075) (lf 7969930285327948841008) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107210014896) (lf 7674638246268285353998) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422773267) (lf 98962757812231) (lf 140751447752784) (lf 3422773267)) (node (lf 12550824083) (lf 8486457135990288580660) (lf 12550824083) (lf 12550824083)) (node (lf 116562394103954) (lf 1022420480244023328) (lf 116562394103954) (lf 116562394103954)) (node (lf 13872496543862660726840) (lf 140750105313300) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18144022421519) (lf 1032199) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289750265880) (lf 13690945612) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843875) (lf 103360737542204) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 1044917583902113814) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597603) (lf 3342681) (lf 8560118002699601379364) (lf 1597603)) (node (lf 15637749925) (lf 95665967710238) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 8456454230) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389501029) (lf 7969822179145682452492) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797105876965343236) (lf 100064484048903) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 98967723868206) (lf 131404458762415) (lf 131404458762415)) (node (lf 936861435992506508) (lf 137998239498254) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 1153035863346249742) (lf 2023669) (lf 2023669))) (node (node (lf 47832447049751) (lf 12482723845) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859493557) (lf 1135006070600597556) (lf 134702859493557) (lf 134702859493557)) (node (lf 134154915848402) (lf 1022431475628900388) (lf 134154915848402) (lf 134154915848402)) (node (lf 141304224653501) (lf 140753058463764) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 158331889188880) (lf 112159246762060) (lf 158331889188880) (lf 158331889188880)) (node (lf 94905178124558541550600218) (lf 819286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 7674674281662374150170) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3506533) (lf 792724800056721446) (lf 1237127)) (node (lf 12550758539) (lf 1032222) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 1135033558256894042) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 78071499751438) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961448981879765196806) (lf 11543085063) (lf 1153030368875036732) (lf 9961448981879765196806)) (node (lf 62125695672337) (lf 11677925422) (lf 62125695672337) (lf 62125695672337)) (node (lf 1958031) (lf 124809065988116) (lf 1958031) (lf 1958031)) (node (lf 2007157) (lf 1044919782924828692) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 14227767301) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 1135007169977729078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 1022424879364341808) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 1153009475603660822) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 8926298198) (lf 55528894341157) (lf 55528894341157)) (node (lf 1423171021246464044) (lf 1032292) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454227529) (lf 127558583386204) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473719) (lf 8560027928508030550048) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3408241) (lf 1153049059096592422) (lf 1384583)) (node (lf 103915460059301) (lf 783720901618548780) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564335817) (lf 1135039055949430896) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 1153006176531857422) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 1035923580867362862) (lf 7674737355146901635140) (lf 10805715087)) (node (lf 1466419) (lf 7822257255745224917044) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1044959918186889238) (lf 14027432137) (lf 14027432137)) (node (lf 8523817079) (lf 1044926379994693652) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 15435874309) (lf 12550627475) (lf 12550627475)) (node (lf 135801968320663) (lf 12483280954) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556749) (lf 101161714286648) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211535) (lf 7674692293861860409366) (lf 3211535) (lf 3211535))) (node (node (lf 88859811084653856798556166) (lf 9060679770) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 9298113888429124780108) (lf 34638576148511) (lf 34638576148511)) (node (lf 131957033337000) (lf 1044912086343385100) (lf 131957033337000) (lf 131957033337000)) (node (lf 3326269) (lf 1153022670414479392) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1153049058693939232) (lf 1138821)) (node (lf 3288670245) (lf 8456699911) (lf 3288670245) (lf 3288670245)) (node (lf 14161600707) (lf 1080980466318393428) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 1153011673955860492) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3416479) (lf 140749300269104) (lf 9597722763)) (node (lf 26941189316623) (lf 9298113870836938735660) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140365) (lf 1022405085873045518) (lf 51132727140365) (lf 51132727140365)) (node (lf 9445818463007429755056) (lf 7010591488410552565774) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013756563) (lf 98964099989511) (lf 1153049062452035672) (lf 12013756563)) (node (lf 29140480991253) (lf 1080962874132316212) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 1022431475360464928) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 140750239547412) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870935) (lf 112159246434380) (lf 34636696870935) (lf 34636696870935)) (node (lf 833265998702641304) (lf 13691191372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859779) (lf 140752723607612) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 7231844337501482516506) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3473755) (lf 1153024869706203172) (lf 172037)) (node (lf 1400875) (lf 1135007169977434142) (lf 1400875) (lf 1400875)) (node (lf 954875284611965060) (lf 8456536150) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389500973) (lf 846753701934104588) (lf 8389500973) (lf 8389500973))) (node (node (lf 11610988683) (lf 8926461959) (lf 1153030368606601272) (lf 11610988683)) (node (lf 105015105872015) (lf 837765194913890350) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027648652) (lf 124804636262420) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007219) (lf 1044913185855602702) (lf 2007219) (lf 2007219))) (node (node (lf 819738705199775878) (lf 918836587625283642) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098981675520925874) (lf 12214517814) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106587159) (lf 140752723410980) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606910140) (lf 7674539171474529533974) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2617548835) (lf 116554944118791) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559963) (lf 16912449622) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143297191) (lf 124807858061382) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 846761398515499034) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204807) (lf 3424615) (lf 7010591501604692099110) (lf 204807)) (node (lf 24741897609229) (lf 116554273030174) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 126451891093604) (lf 5973286981) (lf 5973286981)) (node (lf 16175194343) (lf 7231799294908138962958) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 1035922481221517356) (lf 1153040264479834172) (lf 1187857)) (node (lf 11216124826914795094032) (lf 95663552118830) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418129) (lf 138004279394324) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131061) (lf 87967104499732) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393367) (lf 704517) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 1135007169977974838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368585) (lf 124806381666352) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 1153012774138593302) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 131950321729622) (lf 95119098552483) (lf 95119098552483)) (node (lf 12685107381) (lf 15436071014) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642281) (lf 5903597691702104670220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277113) (lf 1153012774809681952) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3359091) (lf 8560118009296671146032) (lf 1384581)) (node (lf 97318390243469) (lf 810742496966901804) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1022395190134030348) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 7305631307199385174030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456909) (lf 1135002772669693998) (lf 8560226106682844512324) (lf 11879456909)) (node (lf 3959873587) (lf 12080332852) (lf 3959873587) (lf 3959873587)) (node (lf 16174948553) (lf 846761398985261082) (lf 16174948553) (lf 16174948553)) (node (lf 8523800679) (lf 972874282441244692) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 16107044871) (lf 12684894363) (lf 12684894363)) (node (lf 9076626847213796245654) (lf 1135009369000951866) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2105561) (lf 140749837197368) (lf 2105561) (lf 2105561)) (node (lf 3195157) (lf 855766398747000854) (lf 3195157) (lf 3195157))) (node (node (lf 96218610196643) (lf 126452897726564) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216705567) (lf 112158642454604) (lf 69823216705567) (lf 69823216705567)) (node (lf 892971) (lf 7231799293808627335180) (lf 892971) (lf 892971)) (node (lf 3227973) (lf 855771896305139744) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7231916400593078714404) (lf 1204359)) (node (lf 7046832169) (lf 783720896249823262) (lf 7046832169) (lf 7046832169)) (node (lf 55531042021443) (lf 1135023662652227668) (lf 55531042021443) (lf 55531042021443)) (node (lf 2056363) (lf 7969786150348663422988) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3539325) (lf 846777891189915704) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 94566456410156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 7674692289463813898254) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 837769595174993974) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 1080962874132430900) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 1044959918857977888) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 972891874627551252) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850933027127310) (lf 1035940073407561804) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 101717040758936) (lf 14227816532) (lf 101717040758936) (lf 101717040758936)) (node (lf 107598678076773038304280644) (lf 1022431477373730878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 8560009910810986151962) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3244381) (lf 7969930278730879074340) (lf 1351813)) (node (lf 11745468587) (lf 14227767326) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 1135039055815114838) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175177901) (lf 8560172032700990390284) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758734477) (lf 9060433950) (lf 972878680756518968) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 837765196658720814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712327) (lf 124805710135316) (lf 1712327) (lf 1712327)) (node (lf 2023603) (lf 792716001010696212) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 102263507845178) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 12214796342) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 1022424878693253158) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884832141374) (lf 6493974572352735019030) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11208532131) (lf 116557159006292) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150619963546) (lf 16107044954) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8781695141208057757862) (lf 124808529150032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211569) (lf 891797394789285914) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3260777) (lf 846767995585265702) (lf 335889)) (node (lf 33538124849165) (lf 138546787303454) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 8456700004) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 8559964868217642598414) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 94566926450732) (lf 1153029269497610302) (lf 5435957263)) (node (lf 132503030849681) (lf 95665565417518) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513271052884082704) (lf 1022413882503069718) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7852564565) (lf 855774093314916372) (lf 7852564565) (lf 7852564565))) (node (node (lf 14564139161) (lf 737285) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191374922) (lf 846777891659677752) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 138547525812310) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091067) (lf 16912449656) (lf 16980091067) (lf 16980091067)) (node (lf 108807751488355205353373736) (lf 639588119074684940) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391803) (lf 8560081971703559094304) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646737) (lf 3506547) (lf 1153024870511509552) (lf 1646737)) (node (lf 130304812884133) (lf 112161729380396) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 1022408384273760268) (lf 1679563) (lf 1679563)) (node (lf 132507057856689) (lf 8560009904213916385294) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 12080685108) (lf 140750642446404) (lf 14027202705)) (node (lf 12282405043) (lf 12080578612) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 137999044804634) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 936849882931986452) (lf 7986798647) (lf 7986798647))) (node (node (lf 10738679948) (lf 983047) (lf 10738679948) (lf 10738679948)) (node (lf 31339772813353) (lf 1135009369001066554) (lf 31339772813353) (lf 31339772813353)) (node (lf 2105505) (lf 882808887701962812) (lf 2105505) (lf 2105505)) (node (lf 3326229) (lf 882787996511272982) (lf 3326229) (lf 3326229))) (node (node (lf 127005875298467) (lf 8053882887) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216607263) (lf 1035940071327170636) (lf 69823216607263) (lf 69823216607263)) (node (lf 811083) (lf 6789095450437302304780) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 1153029267484344352) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286727) (lf 3457357) (lf 8560226086891635212320) (lf 286727)) (node (lf 8486322024707362447494) (lf 1080990361923141639) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819316910) (lf 9298194953222417596492) (lf 12819316910) (lf 12819316910)) (node (lf 1941731) (lf 720652912367501324) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3424633) (lf 1153029268558086192) (lf 1138699)) (node (lf 8707655931444491223180) (lf 126455380754476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 7305658328797149446158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 954862086109429812) (lf 8560262142076933308496) (lf 3422724115)) (node (lf 12282388643) (lf 918833288486420532) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 828750299010629664) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164312) (lf 855787287454646292) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18144022454295) (lf 16912539772) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279119897) (lf 1135009369001230394) (lf 66524279119897) (lf 66524279119897)) (node (lf 140751985574048) (lf 1022431477239513148) (lf 140751985574048) (lf 140751985574048)) (node (lf 3293463) (lf 1153035863883120662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3227993) (lf 7010591500505180471332) (lf 1597579)) (node (lf 15637749927) (lf 95663551791134) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 1135023662652391508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389533805) (lf 7010591487311040937996) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 855785090444673080) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1080958477025542188) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1153029266276384782) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 100064484311094) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 1080962874669400116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771141) (lf 1022420480512458788) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675216444) (lf 140751984590868) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 158331889238040) (lf 112159246712908) (lf 158331889238040) (lf 158331889238040)) (node (lf 34638576115739) (lf 138552693194836) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616103) (lf 1022431477776384068) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326245) (lf 1153018271965249562) (lf 3326245) (lf 3326245)))) (node (node (node (lf 319495) (lf 3391845) (lf 140748494962724) (lf 319495)) (node (lf 12550791339) (lf 16107044894) (lf 12550791339) (lf 12550791339)) (node (lf 1035937878814244998) (lf 8053882970) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 140746884349964) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 9060728862) (lf 1153025970828460092) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 11677761582) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663175) (lf 124807723646996) (lf 1663175) (lf 1663175)) (node (lf 1859763) (lf 140747554865172) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 13691297868) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 100063611895862) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882073) (lf 1022418282294476848) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 7969714098252183502870) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 116557293273172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 16107044964) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375413) (lf 140747823874074) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 1153029267886997542) (lf 79791760605869320014184452)) (node (lf 90673421238059478307602444) (lf 95669054717996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 126452293894246) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 7305604285601620901902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 954858787440328750) (lf 1044939574134669374) (lf 5436088337)) (node (lf 1080961229026328720) (lf 1135002772065714222) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1712329) (lf 1022425977131155478) (lf 1712329) (lf 1712329)) (node (lf 16443416757) (lf 846767993437601812) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738740763) (lf 1089636) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 131953878499386) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 936849884207251512) (lf 51133398294605) (lf 51133398294605)) (node (lf 3260685) (lf 828744800982728726) (lf 3260685) (lf 3260685))) (node (node (lf 1368103) (lf 131950321729626) (lf 1368103) (lf 1368103)) (node (lf 1135011022429913260) (lf 8486457149184428113996) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1080992019110232232) (lf 936825693675880460) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244349) (lf 7969822190140798730272) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 548875) (lf 3244369) (lf 1153040262600785952) (lf 548875)) (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 13356277955) (lf 1135023662652112980) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 6789140486433576091660) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 3219847) (lf 936845485690978352) (lf 1812062219)) (node (lf 1433647) (lf 11543756844) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 140752723214348) (lf 51132727140421) (lf 51132727140421)) (node (lf 8892402629997261095088) (lf 792711605917188110) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 1035926879268028468) (lf 1153049061915164752) (lf 10403111059)) (node (lf 1482805) (lf 954862085102796852) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1022421579755667488) (lf 1744981) (lf 1744981)) (node (lf 13872496542763149099064) (lf 936853181466918932) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 34636831121431) (lf 1106046) (lf 34636831121431) (lf 34636831121431)) (node (lf 11511308765289616048152) (lf 13691027532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811075) (lf 1044938474623098940) (lf 811075) (lf 811075)) (node (lf 3522847) (lf 140747555438614) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 12080021534) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 126450683117654) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693645) (lf 828739303424589836) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270128132100) (lf 112159246352389) (lf 882806688208945208) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 9297969756748374245422) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1044959917650018318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 972855591012335630) (lf 2056437) (lf 2056437))) (node (node (lf 84022336846697872777953286) (lf 12483338298) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 102266795671606) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 1022435873675477028) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606975724) (lf 6789095455934860443670) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319065) (lf 116557292945492) (lf 1319065) (lf 1319065)) (node (lf 94905178115550791936065562) (lf 15435874390) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 131407277777063) (lf 140752723673156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309863) (lf 828747000005984282) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3539301) (lf 8560081975002093977638) (lf 1368199)) (node (lf 6862972516324592599178) (lf 954875276826345502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286983) (lf 138546787582042) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 1044913185855012878) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745239183) (lf 11543830572) (lf 936852082760745020) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 138550143057966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074081079438) (lf 15234465812) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8389599349) (lf 828750296124751892) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972959257) (lf 14228168788) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1080963973644058678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048106303450790821912) (lf 1022425978875985968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326211) (lf 738672808435154966) (lf 3326211) (lf 3326211))) (node (node (lf 88253503491431971867082756) (lf 6711590919) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423205656064114740) (lf 131956831289446) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 66527500738633) (lf 17180680284) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178809) (lf 1153011675298037792) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3441009) (lf 7010591507102250238000) (lf 1646727)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 138546921832568) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488242360368) (lf 6493974567954688507918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879456911) (lf 1080959577006932014) (lf 8560181070686570725444) (lf 11879456911)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 140752723296278) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147495) (lf 140748628738068) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 15436128358) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 9298077849736501100602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846287716428) (lf 124806918537272) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3244303) (lf 846759199492243478) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120682653817520134) (lf 138547525812314) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 954875279644983372) (lf 69823216705591) (lf 69823216705591)) (node (lf 909421) (lf 140746883760140) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 7674692299359418548256) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 8560036937906308562980) (lf 1204357)) (node (lf 3825541157) (lf 9060728952) (lf 3825541157) (lf 3825541157)) (node (lf 14161633475) (lf 1035944469373681748) (lf 14161633475) (lf 14161633475)) (node (lf 1859787) (lf 6789194529629104635916) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3441021) (lf 1153049059767681072) (lf 10403029131)) (node (lf 61026184060967) (lf 94564040491052) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 1022407284896333838) (lf 51132458639373) (lf 51132458639373)) (node (lf 974965) (lf 828740402936217614) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 98964502642693) (lf 140753058463836) (lf 14161240211)) (node (lf 33538930286629) (lf 98964502921268) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1022435873407041568) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007675) (lf 140750642249748) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 112159112249420) (lf 34636696870927) (lf 34636696870927)) (node (lf 101717040857256) (lf 138552156323916) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859747) (lf 140750105829436) (lf 1859747) (lf 1859747)) (node (lf 3277089) (lf 7305631313796454940698) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3490139) (lf 855774095328395300) (lf 303109)) (node (lf 3154485291) (lf 12482723870) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 126451891093590) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 1153024868095590412) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 1089566) (lf 936849883737489464) (lf 13758472331)) (node (lf 131404458745999) (lf 8855274920576303972398) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415751) (lf 124804904730644) (lf 14027415751) (lf 14027415751)) (node (lf 2056439) (lf 140747018567694) (lf 2056439) (lf 2056439))) (node (node (lf 83573018345606) (lf 102263507599418) (lf 83573018345606) (lf 83573018345606)) (node (lf 1098979476296319140) (lf 12214550582) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 1022413883576811558) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548161054703804) (lf 693636812161368086) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2885984291) (lf 116557293060180) (lf 2885984291) (lf 2885984291)) (node (lf 105015911211163) (lf 1032278) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 1153024869035114522) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335879) (lf 3457383) (lf 828753597075750950) (lf 335879)) (node (lf 33538393350181) (lf 1080980466318344222) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 1135033558256894052) (lf 7047028805) (lf 7047028805)) (node (lf 1974511) (lf 7305586271203111387150) (lf 1974511) (lf 1974511))) (node (node (lf 1140973581) (lf 1080958477495304236) (lf 1044938474623041596) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 95665565384750) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1513271052884082760) (lf 1022405086409916438) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 8389566565) (lf 1044923081459761172) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 1089622) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091763) (lf 100064014827574) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368537) (lf 1044959919931719728) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 7674638250666331865110) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063587) (lf 131950455947350) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 16107110512) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807456308923179341512744) (lf 6493893502061884063756) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309881) (lf 6789194540624220913696) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3391859) (lf 1153022671488221232) (lf 1646725)) (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 124803965157388) (lf 6107537483) (lf 6107537483)) (node (lf 141303419363505) (lf 7674566188674247294990) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940557) (lf 819754097153851444) (lf 1153035866970128452) (lf 14026940557)) (node (lf 3959840803) (lf 12080414772) (lf 3959840803) (lf 3959840803)) (node (lf 16174948497) (lf 1022424877887946778) (lf 16174948497) (lf 16174948497)) (node (lf 8523800663) (lf 96763197653012) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684845197) (lf 16107233392) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651826838) (lf 102263037804602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777825) (lf 140752723574840) (lf 1777825) (lf 1777825)) (node (lf 3227925) (lf 8560145016600784257046) (lf 3227925) (lf 3227925))) (node (node (lf 127005875314855) (lf 131948912345095) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638307647519) (lf 112156897656908) (lf 34638307647519) (lf 34638307647519)) (node (lf 909411) (lf 7674521151578461880332) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 8560145022098342395936) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 792723700545093668) (lf 1335431)) (node (lf 7046897705) (lf 11543085086) (lf 7046897705) (lf 7046897705)) (node (lf 55530505183301) (lf 8855473099850629562452) (lf 55530505183301) (lf 55530505183301)) (node (lf 1663147) (lf 792710506405560332) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 3359103) (lf 8560136028093227171896) (lf 11476787339)) (node (lf 97318524510375) (lf 94564711612460) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 846754801915494414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974947) (lf 846754801445732366) (lf 974947) (lf 974947))) (node (node (lf 83418980840614172431630340) (lf 12214902838) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 98964100382772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 140752723378208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329235005) (lf 114355383959572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10551816850382935736334) (lf 1035940073541779532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101716906541208) (lf 14227898452) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 138001460723774) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 1153009475872096282) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3342685) (lf 936838888621211684) (lf 1613957)) (node (lf 11611234467) (lf 704542) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 131949851967574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 1153029266142167052) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 131950455947294) (lf 1044936275599786040) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 112161863598126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730823) (lf 124806381305876) (lf 16040730823) (lf 16040730823)) (node (lf 2056419) (lf 936831191234035732) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1135009369000722437) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 138550679928886) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 1022431475763118118) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832075838) (lf 6789122477532624715798) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476967587) (lf 116556286296071) (lf 11476967587) (lf 11476967587)) (node (lf 9224218816401005428890) (lf 983130) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076843046387410583718) (lf 138002668683344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244337) (lf 936833391063072794) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3309929) (lf 1153024869840420902) (lf 598033)) (node (lf 90671650296583557193433100) (lf 8456421406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512069) (lf 138546921832548) (lf 13490512069) (lf 13490512069)) (node (lf 1958063) (lf 1153003977508569102) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 819750798618968110) (lf 1153030369009254462) (lf 2214731789)) (node (lf 132503030833321) (lf 1135002771931217966) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271052884049936) (lf 846759199962005526) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7852564533) (lf 882795691481792532) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878685320454294) (lf 1089626) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 135802505339063) (lf 12482953274) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191374874) (lf 1022420481854636088) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449))) (node (node (lf 774711505958748292) (lf 8456421383) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12685058221) (lf 1032312) (lf 12685058221) (lf 12685058221)) (node (lf 132506789404873) (lf 1152999579327774732) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 1153018272367902752) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384601) (lf 3539315) (lf 855780692398161968) (lf 1384601)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980291) (lf 846753702403866636) (lf 13758980291) (lf 13758980291)) (node (lf 141303419347121) (lf 1153009475066789902) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7674638256168252850316) (lf 12080021511) (lf 1153049061109858372) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 138550545711156) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1044959918455324698) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 972878680487821332) (lf 7986667575) (lf 7986667575))) (node (node (lf 12617777306) (lf 1106040) (lf 12617777306) (lf 12617777306)) (node (lf 66524279136309) (lf 102263037919290) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248755921) (lf 1022424880169648188) (lf 17248755921) (lf 17248755921)) (node (lf 3162391) (lf 1153029266813255702) (lf 3162391) (lf 3162391))) (node (node (lf 127005875364007) (lf 9060679780) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309487) (lf 1080976068271964236) (lf 105015911309487) (lf 105015911309487)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 7674737335355692335136) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p36127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497692e8066a5070a8c15583c0a503019c92e80b0a4ff195c274868aa4fb196412383ff058549de1209276a4f701c403a82e2a4f319542dd527787b20a2a425c87310951dae021888d0ed6032293ac71b0556101a939ca3724e30fec597526f8c9e16aa3adc8810eb6019a936c815034a1fbc3cd526b89be48be9178066a4d328841f98a36a46b019c91a81cea4cf1b5c316858b066e0cd40e483c30b3e1c94932c8491112225a931c1550109498615282028eff22343bf524182b2490243bc89510ee1aaa924d24914f60f1c537524987920f2c575475d8eba019a3c1c1a524921e0a92fc8250eeb223c3ba525da48a1d6292dc795035949660818130a303055c09a4763a3021d8a92bc4f7010949565f0925387e62b3a3e5c8890f95494636f924f911221e643c86aa904f2204413524d8f22492e446876aa49322043ca5247901a49164478762a487056c920c0f9010948fe025923d80a2133a91dc0fb010948e605c8288a46f1f0c0d688410f3148d63cf87588ebb1d7408e88690ef148ce2a9918b80ce462c414522fa45e1d6a918c827245f2204407522d85c202123d0c8810f4148ae0788084983b159c60e522982ba0212913c6351509489611c83c90759488e32c82bea443050c0a8853aa243448436c85f30e45446e38c911aa43f0eb490c85648a670de41b8810f02aa04da295c52b0d6614ca893c3d9224d48760ba8ff4a4370c3418591bca4331f943f88838a42f1c5c1f791d4a3331c648cc48219112208290ac64b0dee4702909c7f10fc91f363e6885790e6215a8cdc71707de466a908c71705ea0fb41d4489f913e1f6c39dc7130e761a8c1d4520fa2862242906c4ff0ab9482e38b81670ac148263638620a40f1bd43278738a40b07fc15e51b38d3646ca901c429005d4806117839ea3ff139426751fd88fa12aa8fdc46b010947e62e1868aa3ef08d4131513f8e361ccc39a86b5227d1e264468788a3eb1e5c8f9d18b00cd47c63ca87d391021f4a8f7c82b0faf21043eb51ed89fe14ea8f5c5b30bd147a631d868aa3cf192c41748678c961ce2301c8670c05224e32c82ba8ea31d4444951a58e2a11dc31991a48eab1d544488724a3cb091c31051e38e3a1d12417c7150d3620bc8d951c9a39220828f0c6b50d9214b28edc64323b5477e2a0852ca3bb09041ec91db817a0a22417c82f0e721d5434b88910e454766450882ea3671c542b0855f0bf246ca39fc7130e7d475e3718732a3ab1be439e469b8e22227c45187550ea2224441885610abe17cc34d8722a3a7043c09d51d18dc614b28e7c5090a1600ba173c23105c50b96173807b05c9473632987130df20fe439d51cb8cae18828e4c8891149120e2428483005d471e3898723233e471638986f50c9e1cea8d4c47d2351470e2c98597040547061cc873890c71d544318602a2e7180c44888a110c520de31e9173050a0b6410147538ea620da8dfc895106146f6240847f005d46ee39c9141a28220c28dcc3db0c820a128dbc5c50b5946d642a88a4a3671a8439c51b18b2a165c017480790e6201a8d7c63f0e6946b63358893112a21b28d5d11d10d546a6321916aa34f13f42b3855ca34b228c3a88831113e1d54448856b0e461a6c2ae51a38c964686389873aa33f464c44f4855911221528c8c237058e0a723a0c74123220a728cec0bd0515466e17a83a88e731c4c39c51998dc61cba8cbc55d093a20bc4508804a32b20bc8c9c8a111211eee43987baa3231eec43988a6a31f013c100865d22a5463603387d5231721a43ae518986121b2c08983728553013c2d782a90405461e01e8221037a078219dc35d07290cc619886b5067546160278223054a08028c1c7752303223c3c9517f85fe0ee28bec2fd06e5446638091189cf305340a88e78a2f715f42bd8690a2f345e4806845b200545e622e8459200d45de2d9846522bd16d62c985b50c4145d60de81de8fbb0f243ee51738446088414251719a26113468a516f8386093a8b6c4c722da111c25e840f095545b622f8461095545ae38d82410c4145a60ae847122c9003e32d847d0c41000600780010a3a10928b3c20f043a3f4a8afc04f22bd459602782250109458e10d8388a2c301f403d806922bf08140168446a2bb01442328084a2b740548acc6672011455e13c82eaa2ab05e419c468388de1a0c2f5479f911e1e7a8a9c221009e06f410251518442089c816514fa29a3ea40b98e24a29b05e40ba8dfc8ffb22343fe44ed89da02128a5c7110fb61f8c3aa8753112220dc2af85610d3617cc39551498e261be41fd8740a28f11bc042514590f222243ef514391421f6a8a0c751114544b62c586df0c6244b289fc60d077144f617f8338a2770b14131513982ce0ec289bc12d033544c636d863507961c92895c713226d1f7638991310eaa224489587dd0ea2228c89bc73d0e7e1a5c2f78724a2570eac34e912aa26b228c899c8950fb944c638987db113e0eac351873ca25f0bc41d4512d839a168a895c3ad0bea1c92894c713105e20c43aa87511122228c39185ef0e71449e12083bca24b0c1420448658e26194c11b873b0733180c451889510c90e5e1cc807f072d448e36786330e49448638a84fd0ad2157288fc71502ce0eb288ec8a1113d446e3718736a233164c32e81ff0b81179603c807f05d5178e2f180830bc9) (ReplayFast.packedGroup 6 0x4bd6368859ca5e73d0426752f190ee228a977c37b0665487e211921ea5db027406952eb8ea22212974c6d10b8e1c22973c241077d4b9611985eaa5c70f541df52e18eb21ebc0f552df84261d6a96ec24707714b6e9668560a5b30fd43f283aca5af1d643e182d4a5ab171c8eac62f23a9487e2b3921f10b94b4e45191bf10b94b467bc853721c94b3e3f98424a59b465439552c78c6a1caa961c42321f944868df875122414b0601380d2a56b18cc39152838d9e4a06319856b24ce4654391526f8c7e1cba933c4ff0ad6498623b855ca4b339fc0c78e5ea48308a40f252258462179a90fc51f103220ca90ac10f0269483623b8560a3ab108c2ce412b881e111a093c12702561d1c3a751a78a861c1a42ec47710b9467602492c6a32f0124961519180664a028b6c71124cd455e38b921ea2971c4c90a47418e261d0289cc715232d44be11c914a9e83012c96045339e8214ca890c711224120de0278836914301448b6489f8e2e44e244ac58d2569223e38d9282911b1c5c8974889808a4962443c58d24dd2206027926090ff08bc920487d8e26227a43dc717244921d638a920c8677055419d48738c9a4642438c643233921a638991d490bb1c548d3485b81ea455a2cec58b0b39046e01a811a8b5716342d541d1806e07420e9c03703a5073e01b81ce884b00e421244278072109a057c033015d02ae01980aa815b00cc05640b1806602c2099c045026504c60228130825f0114097411f806a047a063c043018d032e02180ca8193010c06440cd808603320f6c04703d907be02381ee83d7011c0f541f3808e07ca091c035024507c602381f0824300d4090411d806a047221ec049087910fe024843e8877012421d44418092110239ec7130e7916b62c685ac908f2254423475f91421d7a428c8a110a1207e450881e8e9b21a43a647f790d21fda3d1c8690f451d9e4348766908721a442e47c190d21f023b8c8690ee1204643488108e9722043a547f59102216a3f8c8810fe91eb644087ac8eef22043bb47b98fe21ee23c7c7f10f1d2076421881c9013210c404478d90861e32301c8730c05218643988709093222444347c991121f2240cc889103120fe44488488fdf1fbc41f47fb8fde1fea42fc7ef10c120b63f7882c902b1fbc40a48038fde200a420c84110bd1fae42087ea8f8721043e147af90821eba3d2c8410f491d2644787489077223c41d47f3911e1fca3c5c88f0f150bee44682fa8e8f22343a347a9911a1ea2355c87f0d551f1643e86aa8ec321ec355475f90ea1aaa17dc7c505f5019e3b080668eb31d7c03347578eb2019a3a7c75700cd004e3a780128e9b1d34009474b8e96004a3a4c74900254b2e211862f0dba127c054828b259307242d147e58fca1fc445591a0a36f19242c691b6875b0fd40b383ab0d521c4c1d686010d4617ec8d0883191462254418856487531c5c1d443b18e2e0ec21d5c71707550ebe38b83ae8e471c44391472b8e221caa394c7110e51448e38891228ac31c542b045658e2a15922aec7150ab9157e38a855e8ac71c542b1459f8b16167a2d0c58b0b41168e2c585a2a30301348c052798b2649e2955c63b2555477632191dca52f18ec94b51278e36449a154c2230551463e110918ea3af1c648eb51b9848246e28e9c04d23a546be38c91aea2ff1c6c8bf5175844245d28bbc22722ed454611291508d0708cc3414201809e0802101c04f0405081602782048413013c104444780a2111a103c04f040d077e01e81de87831c6c1e047338e321cca0e3c597038d10662ca84188b83164c2e04137809a04da09dc04d027504e6026813881a7012c06940bf807602fa09ac04d026916fe2c985be8b7b164c2de45bb8b2616ea2dcc5930b71077601e81dc83cb00f40f241e1807a07820f1c03d03c510be01f842e885b00fc2164433807e10ca218c03f086110d601f843487731c6c1dc43bb8e360eea1dec71b07790efe38d83bea2631c4489847378e321cda39ac7190e691cc638c87308e5f1c643974c518e2231427cac03d1f294a3631e928ca387013c8e1514b8792059c8a5911e8e8f1d1c00952c781d24b0a962c0e501d23f92961c44d24d54b06069809f0143028431052bf80ce046c3ba8758a0d341b43339068a57b425c849870520ed4aee5ec8acf058e2a3295cc4470b2a105436552b7830a05fc04b80bea56b193c2d652b38c6207341304c518e2a1c4c62852b19d4a0a548325067a0ce43fa7fdcffb0b363f2a957c24107b205cc1444f9580da007c0f04f41809a013c1bc4e739ce63d040c98f94a55b3e6c7a481931cf54aae32b92a989ca1a423aac7110ea94a8688e88448dfb163432886fd25414a9e36b92a584764a7e1f9929ea547073481c52a183d216b294fc6530fb71c443ed529d8dae18b42c58711108a1f1c44885a3064e1474395529b8dae18b4392c7110e491ede43987b6a53340d4786831b21414a5e01d803f252b13c425a529386f60cc2393c7110e4d44be11d912e853b079c162829ca327195c2748690913f13fc2af47db8e4a464c44f47558eaa1f6a878c4b3128d419e83385a921e14a4638b823b07d60ea293bc03b007a49da947c03d05fe0f5419c528d807600f416c823d050d4a2e42488890f694a2630a869090f3222427c8878a28b45143555287839a349a942c20d1a89)) (q (ReplayFast.packedGroup 6 0x4f6a9d5c07f275550d635686bb0a5950ce3028613096150c63219374a85f1fec3be542d8b8a30da3b5c08f0ed546b631391aca85711443ad542981060ba2a13c7010cba07fc2dd54258c16187c14254238c825086372873686ef085c01b8045028647ca1b7c3770d7a0dbaa0fc233272150760a581030a6e04caa0dc7050715506629285270d95505e23e84b0a79f03ac9e74115822a1b2aa0ac1030239504e2f684f109ee10bc01091faa823021c055540f8236002c055540980c6017c0068011281150361b183590d95502e1b386caa81302aca03d3ad02395016082811ca8071e04a00c77502394ffe0f787a90f394ff63d2877aa7f70d1c0da81eea7f302249fc40cb8112032a9fcc0c90eda4914056473ba23a450c39d47e18d8e1ae41ba46a78e2e1a7c30187e1114e1cea34fc69f0d4e4fde8d093f5a26a0ea29f9c22903c146b68d68722a77b120c9de53f18dce0cd419c93ed8456077a8fdc03f23f54fae22c80e724d54f7638d871927ab492457f8a8d078a2daa9e7c095017d033e0678406a79b11f498c53c990921c229b3c6dd0dbe1b44587517b95160f245b450798bde46827f7c75f11053db6932859c8d471a8c1d44309a6ce18ec272865706121a3c9f284e50cae11f426784e50cae18ec184868f045e4d9c23e88a10b620e7403c93d50e3610122d8c35f06b649e2184c47d0c76139432b93eb099e2284272847d0cae4fac267846504661a149b393dd088a16c42d983089dcf036c06c8fd89dbf023c064483d81ce037473744dd806a00e401b8ede8613139423e8657099e01449f0863b27920c2420384090e360d5c31083b7049a092c255802f0862473c08c430989ca11f432b84cf00a24f8431d93c9057a092412382450c3a00bc2028309067a1374365850b27991376272863b08fa4f2432b84cf00a20af41228249005e040411e81df048e0a3c2438661279e45ec25584310a1e1b9c1cf83e7027a137426b880f101a1ddc3d6883b023a3b9c41e81f1041a3b6a773ceeb1dce49242b844dd89ba1ddc3d6811d1de63ba441ec20f03e113763b7883d27da15c49248e9d20f23db426e8feea7db423c75590051f0a137606d818d0199135e26b805f09b94fae9b3847d0c76195c26593eb27da170435b87010c420acc20453ed86b60ad420453eb8466139431d847d27d54d9e23e863b09ca164c9f684e50c76195c9b3868ea7df11646e05367a7de4d9a420c84110254fbe2c988a0a6cf08bc23e84cf01de0aac9e5840725da4d9a9eec4e50c7611f432b85a527ba133c9f6868f01de0aac0698095096135066d98d410b52371a9f6c23327d712ac9f4c46b0bd14f9e28c811ca7cb03bc15592751e814f8e1ae8138a7c30d740aa839ca7bf18d436c8724a36b1bd48e291b5110d4f762d2863b11414f6e040839c8257117c09553d98dea471497493d7909222929eac6210542100c8b582e2a7a706d40e753d184ea077a9e7c6e3279b10c425553cb855603bc17153c9807e00ec257534986b60a949a452098e36091c32f9209077d4f1e35a83bea7530c149d453c582a604e29e1c65b03fa17029e0c11b277f1dd43c053bd8cb618829ddc65323414ee63e48322a76f0f04186813aa76b091c9b453b3843247ca9d8c6cf0e4d4d7627d935ca58f1b6496353af8c5e4db29d6c7670ef14eae03c82e8a7530ffc12383c0a74f11dc24f53a58dda1cf29d1c8a927194e860ff83788e5318cc394539f8bf215729cec2ef069d4e6e12083d907714e66454889b0e7e1cf42f786970e454e5e096834ea23f08ec88f539587ea2d9a9c9c6ed26c54e1641c8753242622a49c247418ca61d029c8c4710bd94e3e0e686df0b3d4e361fd8868a7170bbc92753898c020ec29c3c3fd0e794e161fa873f0e7a17ec35183b0a7070ff49bf53818b16493a446c3c711194dfe329873ea6fb1b64393537b8dde493a9bcc3f10476227a9bbc23d05114dd611e8620a6e7037c058537182ce0eba9b7c4fd0abd4db621185a2a6d70f5417f922f26a94da61ea917ea6ab0f549aa536787b20904321916b0d8e0efa9b2c4830c414d8e391919f0e794d5e36d863526ad4d8604a802ea6bf18d4391535d825a150c29d535b8a86147a9acc633259944a689491b28f9b1f341a6535787961caa9aac2ff07754d4e34d873ca6a31d7c44851f5a3ea068a9a7c61f05114d3609686ff23d94d2e0ab8138a693089410353478bee1ce29a2c6e70a594d0e217852aa6831b9c19a533f82b20e7299ec2ff06694b9e1ec92e684fb09f4310533b82a604d297bc4fb25ed4ce63ba8756a66f0f5c39b53358c824cce1f28736a663197c310532f89f6147a996c3b5080948be1df82470811136e91784daa6571d4c454873ca6531bb43679316a64f228c992c7510e454c8e31686d70e454c86120917ea63f092c98ec24d239d4c6e0ec8284a62713f498953198c8602f42585317a25215742f985f90e46467c39c53138db215a489091290aba228c98951c9a39214ea98ad11d0aba4c4e2fc8738a623212c2ce530f8b8610dc2dc530da33e1c92985c65d0b714c2640e889aa4070c04901853087571c9490783aa9037108c28f8499100e206a983c6d109fe150c90f5305844e17b2981c1871ef14c061138200a5ff043c09b52fd8ea622a490352fba37e157297cc4250ff6019a97bc5430a71) (q (ReplayFast.packedGroup 6 0x541618e8b0aaa07540c66283171975540e18c831b1a4d540619c8396a9ff08641098d20a9fb00e401b8d28a9f7116c22b8da6a46b06d491a54f981be039c643540f8eea503aa7bc0350072331aa7ac0ef05560ba2a79c047008632628f5c66723d5351669b8d57041e351269bc21d042634daa78c463281553be34392e4a9db332429b8cb4a9d701ec03c839ea9d30204041839ea8cf1894a3354e78b2630945e8cc1b0b8a30825c1cbeb17ce171c5f24b818b8a2f42593c5c5164d2c8e2e38b2296f72e045bd85c51705539641685528ec71d8c0d254e38b2608cc2f48081073d53862cb89bea9bf35bc3828dc4a9bb166c68854db8092011467354d98a3a2c2a6bbcdd31b921c146bb54d788e217a2a24c597283708b40f0541985c21a42a05c5930b2a111a8f5c29505a1462e233842ea2c30b7c119868ca2bf0d1c66b49cf9a66334c18d8d72937f08ac0f0497d9a12340418d8cb8922b0b64346490d84660e52479c64b0dda4682459c465139d015e02280571cbd16de8c5854c882b1d643eb9162865f181430682be80af015c0238e8b28923a6c0248ea9082a16cc75c91871d060cbc4798eb2865f011c7458057230e3a0c6588cb300923aa420a85b7121a51842d98eb9065e46041b388b2921b012475480471d1610542d98eb90b6e015c1978cb319621ad4a2491871d363a0c4798eb3116750644598ea6882b015c0238e8b082a0d8474d80471d160124754812b1d4e461c74189151d7222ce2cd88b3121924561138914882b012475480471d161054102802923023acc8a98e8300ae512474d88f31d72245623285e891e71c1448a88b38636394220ac0491d52020c03f8447005604d202bc32f0dce011c74580491d5232cc658897d00ae05540ab84151d363acc2d987051d71015e02b832f0dce011c74580491d5232cc658940b1165015e0248ea908ca3ae42318eb308be020419786e7061e143c0238e8b000a015402b8e510a5e047c285877b026a1f5c19e836128363a6a197c0471d160124754832f06c23a6c4798eb322be119422f8eb9137e3a9a8afc0471d16012475489b51d4e273c75c89bf8e0a26fc28d8e50939f089c8f549b5881e10c2458c7f710510cbe0238e8b00923aa48bb8eb9139e3acc19780810106117c7538e510a3626fc382839d1d350cbe4e78eb300923aa40238e8b22ee3ae4197813502aa394474d8705137e146475b432f916200ac728915f08623a9c28d89bf136a1c142cd8e9b065e3a0a8afc0471d16512474d8705137e146c2188ea6939f01244798ea89163012475488b111e7055c45ac4630ab122ce09a802b28c216dc22348b1808e3a2c4588225044e3a6c4e78eb29163011c74588f31cfe22cc4588e9b008e3a2c1b08153073922ce0a98369027122c61bd88f31cfe054c0238e8b00923aa46598cb1116222cc09a91610b6e5182459c15306da457a458c8f31cfe054c759804d29ae021445988b50a8622c2a6bceb300923aa423289cf939e3ae250ac0290269273e382897c835706ac3c98775023523ce75980471d160124754805300aa015c4e785b30b6e3ae4a6b833d06d20d840ff8ea51d361c141c688f3142a1f4c1fe87950355535e6588cb313fb518409d49cf9d66011c74580491d5232cc658812b1d4e535c8a991771d063ae42cd89b5139e150c4fe54d7882a502e1b4836d06c2457e8c48136882b020403f844722be10541b6940aa9ab089410254d3837a0772a68c6e324dd533e182870106e55336185824b0771532e321828aa8ef1b44a3b54c981da4bb2a63c4ff0ac9531637c91a0a8db51b444154c384560792a60c62d0b8e4bbaa5fc8830e154d66933856b26b11a5698687388d271a543028692a97b18ec278868aa977054c09b54b9a32a158aa5bc723296b4bac38354b385de1bfc3af54b182aa04e2a57c6f70e71496e3ad925aa95b172c38354ab862e167a007c593001d52a620d859ca94f22944248706a94b51d42cf54a384520b8a3dec0e1059e02ac92287bca94351d4383549fa34217ec1d445158f92212492783230a2a1c2aa4ec709109221baa4dc30507711d863018760a93322143845497909620d2a4ac49f10122132a49c22d03c952462358434a91f0bbc3af548d88d610baa45c74324dd522617e86caa90f08e41d45485837a0802a33c64b0dda172ca3391a0a63b1b24a2c931d077d520e27191fca26f0fec89b52ef914e229442588490b3e1c240e492eea9031af4199546fa8de229aa3fc84710d951f69e488a4a8f7172c2cf9479a8ea1c22a3bc5cb0b3951d64238884a6234c444455473a23a4682a38c3030669090e146828903b2090c017546f90c219aaa36d11d0e7151ae36d83c70e494b2620d92c8a8d316a488b5467a35619a2a32c6d90e45518e14d81eaa8c3044c08886caa86311f432f9430a8bf511c3a7545d82ae04daa2dc51b0206047a25ac4b50c1612b2936c0e724da1362a2cc30b04960efaa2bc11b28ab0e24a29c7d70ef55146225840b023a50bc212544f8b5207b2a26c02d085d512e073880f09b151260aa822506c20e6aa23c7a903d60a3c06954458066038c3a75443894a10baa20c0df00660114081875ca87f183430f84b0a87b11ac31d842ea877146ca1cc40b084950de18d851b0a5e0cdc58542d18eb21f0c1684769884a1fec3b453db8106) (ReplayFast.packedGroup 6 0x172c45388a51146212c42487510b3e1c2418b8724ac1b51ac907888ca90f0bc41e29486982f172c60b55fd86fe1bcc3844127808a049aaf2c3052bc955660a39558a3df05448f753bd8b264ef230dc7132bf9029630d80a4a64f189c99355fb8c4e57eaab3c1412acd20960a58824a5f3112c97c5183828e460aa2bc14928ad504e2349412a7d7053c9f552b980a24ae289cc47722711f9637c87e4abbf0544aef532f8db24cbaacec6ed2b39554e0479552a8830504a20469f8bee1a7a9aec6ff26b9487e36e921eabff0bd4aff54c58c965312af5c1572bd5573e22e95ceab970524ae555c388ce570a91dc04d247556b61f295acaa8b0524aa2560b81ba3b7aaa6c4572a9916be11385ae826305140985517841a545a8b0c63d22c158260a3811ca877113ca1d545b828a516aa27c213289d44862b49120a5d31bbc97455ef81ea57bab03c22d27d1510e2379442a8430f8ca1055ab87ae56aab02c22d2a8556161139584a7a708349e954778c4a51daa90c6072a414f0e38093c28197035c06553d184524f42773c0dd1dcd20f6074883ca7c705549f148958dea2252444c13f1111221e37a88869103088c440485b845e216aa86c0eb2a19580e3a182c0a90b0884a4240578086015a4dac45f1369580631f911aa31f06f48c75175807a45d23f2c3ef0fca466aaffc23907de0ea2afec58d07324712052c115014a05c2993d327298956ee18195baa43746f490d816d077d57ee98694c4aa6f052ca9b55f985b24ddaafbc3e50e69486690c83aeabeb17bc2fa93f6abe71c042e05229845e48a2af8c42f004e02faaf7c22904ea0baaaf6c22903b957ae1b08134abd31164074874eabcf11b42ac55e587fe4b9c17155e38c7e1cdaaf0c65f25d9577e382838cabbb020c03e827527a2576e01280be942b020c0408a1504015766041807d05c6196417555d7836a0742aeac65705d1574e32f84cea7cf04140a593e6aba318f434755cf82a21c142a9400980721fc43ad80090849573607792ecab970c6c09155c9a48a564aae3c1892a595716302861505091e86031805f0f41570e01f80f7094e0214ae0c021085d56fe3e08796ab2f03dcacb51478462451aadec0a501461882addc301005d56e601681deab6f195c23e863b0c4148ee0a9923a9163114c28b848f116210928b5d2e722d656d60b7816d236156ce15795b181de3d02997c56d265d0b0631c919885730b0430a82b8ab5f1ccc3728afcab5b4e6c32086b50e6d56ae8bf86e52b53183439b513791561cfa3c7d1370f1e22ac8a444ad936a12b2ad3c30525b956962ca8430ab471e3445455a18c7608c434391fb0955567e313946aab3b1b3c34a559b8caa16e2604c1031811505609f9414ab3305541ae81348aa347cc4148550981b166c6065597894e02fa08bd55b088d045608b8114ab2b1254ac9c08901ae02b2137c26f0c4156460da81ea8ed706943b587908ec71d8c056558f88c60212ac6c10f02f5562e3cb81a4ab13046c3bd828d8fae0e3a141c2830c1a0a32ac3c5750d2150060ad95488b5f16bc10186590bd520962a79401104922c6458854cab0b16cc102558382ba0e72ac0c15d2ac955fe2348558aafb0574abdc4710ab110b6207845f085955e60718493015955de07184952aeb022c056557384660212ab8c7d70f0d302609f940318114fe606b93f8aadf518409b556d8eea1e4c0d1556b82ba45921b2c36506d61b2aab4c7930359559e0819182918f123c212435786be0d5c36548c5918e2314042556584660e7aa15c0492855005e00b801d0109558e00a801b0109503e922940ea8a7052418c916328a6048aab0c49701595026208842ea5f3012420592f88f43019412c940903a21e843d187650ef202ac005811caabf08cc2f4555d8256556e32d85ba8137051ca0240998132026c3105559806a06b43c987950eea555e3ad8005023947be2a991ef071d55562358430a9a70884a69518586d24612aa9c193052a031aaa8c1931dbd1d7601a875caa9f00d40a584590eb9553620585a90879506631e9418aa97055c97f5549807603cc04244c589761314310550d8cbe5432a11c3e128450abe15182af0c41551e082851d28a104c629b8130aa8b041418d811a84cf01fc04085b30bd5097e12f85f504cd550e23585ecaa83011ca9fc7590fae0e22a9ec02d03c154ee01b8145008a11749d947838282042c0c38783025d54e6082814b0a3254de08e925f0a9954d60898136aa67043c8c05531841a06d40e95183834a460c08e514781fa451aa97c03908aa47caa96c08f018d54ae37281e0aa5314dc6765527813a46c2a90c6192a415496026804f0fc149ce9398b6d16820fb45265273a4e60fbc1fa8a30aa070fd45174d23aa06348c6af831d1981548e06c8ca6aa430a2ca168288aa3f199c68a53338c821ac49994c178b92305aa8ec4932a37038c05855198632052408d54e7827e3026081812e978b17245e24b1d8b262c74a738423181217146024b1d8b96171c6018423183d2c6e2c98b1b163e172458e54ff823246c2a7dd4fb1b5a114c6e05285a9fe4a146995517863a4f4aa8ac6850bc5544e0a78147199954463bc811caa1f03aca86c09501a5542e01e803b0515542606f9507811602aaa16c59727e530ee07480db194d2c9e2c98c3b285a30c2592cb271649)))) (q (q (ReplayFast.packedGroup 6 0x1b4c27d96d6ae7f164c2f18dd2ae7b1894163938f25174a2c95956c98e025b22b9dc0e524b55ce61fa9486a7ef0fcc329823b27ed5cde2e586250dda1b4c45388a52e62212c42483138b3e0c4c38457358ca646eab99c3130b3d5cc62e5858b0dda1c4c36988a7114a212c42496c3249d52661bd9498aca719342e596530cd55cbe1d7972da28621129bcc1670e2e4de441c87df2d321592398c6e507c61cc2b95c8a32266521ab94c61505115c9e329959cae4b18f41435079a0f21c8ab91c6d30a960e1c385549fa23a450ca4f48958b8e2252b90c63d05115c7e2e3938ea53f0f2411c8635253d4c3e1f993ba8a731bc42a184fb1042212429c930f234d4f7e1e493deae3b05fc0c2809702e1447e1f8911eae3715b495a4869914a21a2b8cd0d521b61c148505717807a0ce29b6c37b0da620fc9b6971583920cc230dc64f0c355c4e969873cae23226c95a51bba3762172b87c8f325425a8ab86c167270a157ab85d491086a119c34557099e56444c28d90fcae0f195cb82c4e50d1d1aae38986aaae074cac43e5701a23a23cab7fc70124f15bf62e594770a2e1c1aa39d47311215bee0e686310b455be63ef96f88d571a7c355924f24265be6452949e8d3f17fc34f56f787aa48ba8f2c65923c95bd686a90cb0a363c32b10c6592c415bce11182e2a85301f4a1456f185ca4252b77c515112d5bb631f96eb87ba1cd2b74c3df2dc55b9e31d84e5282d5b967518f75031a3fd2b71c2d923b708f48ed517d824a45f29e6c4e527995b861ef82ff048245ac43881d924355b7e2338434adbb0f6cb11517d86f645f29e0c103027e4f02552c02300f202fa551caa30b8e2a92b6dc1a102f95b661ee922ea91f1bcca47439385fa0e4c19a56d78de23fbc8d353758c824ccc9ba56d588d210d2b69c0ed1e81487e27e921eada31c1c28b859ca6f716349bd56cf8d821b14adb56cd8eee203ab65c15524012fee2b6856917f55b2632d85b8ad8f15f47f856c58ad24dba971c2ff25c54e5e37f93968a43052429056c38e0e144ca3b56c1809e01442e056bf8c3e0a1a632c64918c91e2e3c5816aad771bccb5d56bd88ee1272b5dc2ef0a295ae60b08562ad6f491c26c56b5837a0dd2b59c1bd04055ac632485c90dde16b2926d24d03491d8e04580df0ec54f069e0812e835704140a381aaad5f172437787088df7163437d466388461b742c584770ace18a442588070c0647543318498ad5b106c05484b4ad571c0414e56a98c62167240ec3df017a50fc8ed47c58a3e20743e256a7ab8a1a3a9d3c567274d469e36991a6ad4b1c042df56558da659529adc4fb26b55a8e2119476ad4307fc1b8569f8c7e5082b4ec35b057d469e37891a69c5738ac2478e28a8ff51dc426d47f0cd12026312847708465984a3b8161109a202424f80a90305486690c9672ad374f3c0be56998bfa493aa5fcd6d297d1bee37d924ead2f079c1bd8370a99702f4b4a94caac6b0c04b1a48398e2e20cc41c924f242617fc1d845158da61452b39c5672ce55a561ef81af2ced532e32186152866532ca8581db09d958d611f9634ad2712d422f84acad2300f401d8282ad1f02ec05b80d2ad1b138ca0b568b805605c208ac11502e138be85b84931c5d59b62b3966ca7171bcc9c5568982aa5592b43cfdb1d1e06347ad568580fe01e4171568381ea02fab40c3312cff08a40ef567d845e0b8ab3dc1d9051559e60879598acef02f40c2532187a64c82635c07b00f20e72632c5c90cd5318612383bc98b331ac62c85c718c112a62e58c648947128c2548620aceb2184336566d8dba108cb36967389fa59ca965c84b100e4b2aa3dc62528f559ce23b8562ace318942e5967128ed59862b39660ace351fc335566f8ebe2112b36d4970b4559aeacc8334acd3184c2555667882210cab32c22f0739598e31f9482acc31b7431285cb09fa108c23b859d292e158ab2fc41b095556a6ad483beacbb1934335565b830a03d495b55a79d3e3fc40c68f6ea45f0ffcad343bba45e0eeab2cc4592caf019c40a84d8acab1bc42a1870a98d317146345653a8fe4e3ab28c4d109694bce30a86190c3e4bca9d0c23105d535c638093a09adb35c46b6875eac9f03f41754417882e1432b26c4b5096200fc8de564b8e2a13f443b5649873a0cda97dd4af09fe4bec45156478c7a1a4214ec6550d1e0a7493c54818d5a520298dc23f2635591642588610b3e095c335564382aa04dab20c1ff0e02509c1b885c306f61c22b1fc24722fd58f632c82d90c7a1a3414285c3039258ee31686d70b3d58e60fe81c6ac6f00f403a8073073a0cc2a80d501066558d60ec81c69373164c4dc91b0ac670bfc97352c989e202f4a1f84b5259221c2276c4f309d958c631285cb10962184a3b848f0cd158be0b3856b26a54846392920f242158b631e962b84820a12b14c5cb2c4f51f44794c278da21b5c6135625846617b2a37c64b0c4a23cc2e5946e8f9b07a43e685c70df9588e120949aac4308f431e8620a2af059c39f873d0bf617e43509156ac3f138c9e6561d8e4a467c9c6561ba262467c9c156198dbe172cafe5617860a0efa9f9c64329964fcc14452db88ee15ac96d549da93a19aab0ac6310dbe172cafe9475271d584e9eb88f2ac2344c4959889d8f722272986d30d2341495e27a9256ac1f189c36d86ed11e6) (ReplayFast.packedGroup 6 0xd545ed45ff8b8e17fc974575987ca5d4e320911aad871a7c1aa8ba8ac974d1429885412ea557fe0a3875cabef0dfc58055a18c8257da7f7c63b0d1656843484d6b845a0cc234fcd6b0d3e1b4c1aa86f305ea1c5c19e8397176e2c0427d837f2caa35d47f754bf972e159c5e04d6b8d3e1b4c1aa86f305ea1c5c19e8bb7072e2c0427d854306fe595444288770aea35aaa3acc2b0ace2fca34fc3550d3e4e065e185690ace4a4e5f0969f17311f161f197748d3f0d5434f84fb176d1a7e34f86d306aa1bcc17a8717176e150c3e2469f86aa0bd434f86d30de61c5c5f0935117991a7e36986f3067a5a7c5db83971602150c34f453d8092011429e4f178a2e3c5a948c7472eb1455e9079156a42f08e43158760a2af0bd494848798ad22f823e2cbcd0f8a2e6234fc37f297d1a665e685cb17b517fea3a915687db0b64ae84355a42e0fb436886990d9a17fc1aa88a70d3e578c3998a85171e1d0c5e3864b2ee611dc5dc43eda52621e41aa88a307de1bcc17a94210c720fb42c596c32c962ef21f6cbb907da290a949c35510f217fc34f83ef0de60bd4a1086230c724a4c53f8b9f2bfe2e8a949c8a322661c5c9498a8504720ec45218167177121e62ff8355114644cc453884b114a1a7c1f786f305ea21e49c0975d2d865de4bbdc6390e861cd243cc6e30e2e446c31c975d10f25de6544948715f55d76542948715ed4e0653f948715e117fe1aa942306aa190434f85ff0d9a1cda2ffd75d0bfe229442488a30de60bd438b97792702592c1bf858b2caa2eb2bbcc6f305ea1c5c5cf858b249e13fc5cd575d8bfe0d54320869f07de0bd45ce873517721d0cb618bbc8bff0d54320869f22350d5634f83ef0de60bd41d0978b0d9e5d74bbc8355249217fc53f85f1150517fe38b979315090d562ff978b0d9e0bd437983ef114a1f2c1aa88a710961a7cbca977b0be225345c48b9f0c5a5e049648ba2af2b1b3c4518751114e212c34f83ef05ea2ee45ce862d2d865c6c5de9791a5922e322ffd78b0d9e228c89988a50d3e0fbc37982f50e2e5e44bbd97952f262e3c05e818302c20ec42ff924f09fe2eb2bcac2f50de60fbc367977b0a1e5d741e388a50f960d54453884b0d3e2bdc47d8aef0c5a5e049648afaaf235e2c34f86f305ea1c5cbc88bb92f271b3c3169292af235e2cbae978f878e2bd2bc6c40f085d5e2e5e088a307de0bd45da84ff2712059c5255389a26646fc9c449158c7a196448a57898cae133abc3c64b0cd15e1612d87bca5271b9c2c588a7114a212c424924f09f24d14298854108364a4abc1c68f295312ac2e194a8a527168c38581c925254d9632b936486ab011c0228354af030fbc47988a51092229c42586f305ea1c5c2c586d128de58a4a339477295a493c07483830702115427f85b6aeff14b42988555085d4e269c48564aefb06f4a0d577b8c6615ac9b1577987925d7243cc84910f157fe36883ef11e6228c89988a70c9618acaff57778e2e194c11d8602aeeb1b9439948798b161b4443c976cabfb1b54afe57738e2e08e43158602aee3134c26a85b6aedf11dc43255ffac8a57fabb6d477295a106c2a08528a95b1b44a5653758e324dd2bb5c6d12c895d9e2348530aebf18ec278966988e211a4b3494bca5a74b4c8d0575b84661a4ab7cc41b0a61455e368862f0b3d1a7e1e1975b2eba5d7c34f976715fd1a7e1e183ef05ea1bccb7c88490f961f249fb869f06fe1b54afe832306420d3c1a6821303a21deca0a41d1836a074289ac3ad226a455a455d21311561f8c3a984ff23425da62fc8564aecf0f7c54657658cb20af2bb1c61f05795d76379975caec34ce408f575d8d9e09dabadc3e32ebe5d6c36a9760aeb70f0c1f782f50de65be442486ab09f25d6c371976306fe5d72bb1d75f07c65d861f28a6eaebf0f0caff92131156485abadd75b2ebd07463d787a503da4ba40e8575f87c61a7c578575da3be1c2abadc3c30de60fbc17a86ab2df221243e587c90d3e0dfcafe83230e160d3c081845d0a6a54daafac72f0c722f1a34fc69f07861b4cafa86f305ea0fbc35584fd17811a7e1f186d307860fbc37982f50d561a7c27e8af4a7032bd457b84fd270157d63798276a33703a43ab427785ea0fbcafa872523365d3a134c26904ee1882bacc66b0cd257a438357578caa16f23e2c58b08461f12baac7bf059d21a61fd8868890302dc24084b0910f172444357538836227a9cec37f27395d4612082e2a28b2124369858b22895d3eafa930c8be313f42f8519b912217ec8a1919aae9b2264425963ca6eb197c9ba5145a28a493ab7ed19f264551ce17a83b0a0f31b4cb7e45f78c7a1a322f8c56920f217c42fb94730e454d763698423113d21a69ae882110d151fe2e5947eae97192cafd56458b96591229cc6550a715d263138722ae570734a3d53518b164d4499153b9a772225ab5dd72b11e51a7e1bf83ef05ea1bb438b96f90d3e5aeab61d73111e54c9e11c87e48353089c15c41a7834e016c0d45325a64a221296ac64b264d451636985cb2d85227e2e594a128ed20e61ee913e8bfb1b4c96a4207844e081a1f6c3ed05ea1c5c27e81671072159430085fd228a227a83cc71110ee493c451889720f14bf6a47889090730fb417a8167107121f697e887cae8f1bb44335745a28252baba1c64b295d5d061f488f2adaf)) (q (ReplayFast.packedGroup 6 0x2f4660b8bd0aea71b9c5ae574d8b92171462d572b839a5c4212ac255093d5c56b9b9746a0f31bb483c571190ba525c9d7570583f2091415d56cf883614a296bd2d70436087438452398c7a48e208ad5bd02295b0e07c82eaad734eb4a0a568184b6391ab25c09d02e155ce2379572ac231cfc89088a2abef0f0cb00400f8cb61ab435785bb001e575611181c3053e0802992c6d30c4e15a499291a6ab3f469c9eb94aea46b083491a54998112031aa40c0ef2baa56c2a26c469007e012c0779228a6234ba42e39310a6db0f6cba95331861a0f0298fc14b020a5d82949c0f505d548461ee96009adb18ecb8248098dfa2f840e88b6d0de60f745e686d110122ea488d8d6d0dc65d6431c8a8f17b651ec0e481cd227a2c02404c1d116da1bf45f086f317864c7c5e686d10b161c5427e880927022c04a478743108a220c83c8bda90131bf45e184fd242205845e686d10b161c54404929316024e2c419855e901307445b686fd17c22f0c27e83dd242205845e686d10b161c54b39880910662f6c9c5863928422c0298fc3dd179a2f0cb7691d70e6a2e645d486390ace20245ed521183a22db437e8be107ba1bcc5e686d124224b8c1df95f716021ad439b86390c822f6cb958a8ea4231bf45f081d116da0f745e686d10de6183412094210e6a2a3cafb8b01039a51ec8abc74317b535b61bd91f72bed1bf66b68bc30ad62e64b0f8d6d03a22db45e1856917521bcc54786fd0d322f348ab963b271e072458083d505fe48263738338a2af1b3c41f884b112e222c898870916020dec8fb46fd951e18d46b681d116da2f0c2b58b9908fa15a45d486cf0de6195c274863b09565b9c21580bb179a455c34797830b862114425885111161bf28abca8f131e262c162915715a259f411b91f716020f2cb0851578c7611f412391e505b65b3c35880850aae14b26b7c409273535b63678d6f17324ad444881d116da1bcc19e9157072e57dc58082ef176e2f0c27f8d6ca2af1b3c95a889123b2225c4248633131e262c1ea920906f61c2c2a08bb70a862ea48ab8bc3268a13fcb5c931ca4130f5442491f717522f349b69655176d47de1ea86e7267935be367871d0de64c7c44c889710ae212490487450c7635bc37ec7070a821bf26b7c71d2412587c547863508fa1d1431d84e50956106cb4680bb0152195c0e88b6d0d9e4c7c44c87b71096170c34782c523ee0f546b7837b179a171c2d18bd503924844a4096f30b7535be27286570c76170c34780bb08fa1c6c99893690c420c246b7533187aa091c125967d2d0147de31a81d116da1c6c19e83972bee2c046b783cb23ee56da904d31f2412170c34c91e989ca195c8f4531fa6462f32904c6cf03a22db43798899112e212c42495fd0e122c041bd83d5179a5c54b1d46fd83a22db4afe8b0107aa11f438d898f13161bf4123865f241256d431046fdabfa2c040e88b6d0e36263c4c58ad10dfa2f540078bb7234e2ea498f9344a5fb091c99852a98ea65c42908c2470c761c6c00751dfac764994991513b815244ea8abc47717851f3631d92a88a0718f41ef823d0cb20b6498d868d0d220a24142846f09ee02d40ed8085239e155c9a243eb87c6475a0e8c35503a2140c3678ad107d61f3454786350792455c39243eb87d60d54580960d0c5a2f323e6c1d106aa1a7c5d485030d9e0cf437986e707be2f34b2587cd06f60cc419a81c90d924844b1d884b1116477c3835211979a171c9088bd48f9b140c1aa869f17522f34316858b2c961b9c0e88ad107d61b3c19e82f50e2e1bcc3e68bd524221c244458885109621dc2ce84f92df1484632a8ba91316263c1ef86e70b86484416f92fd2cca4cfc04083df0dce155cb4a81850a5a14ac05a944d239d4bf61988335290a1af493c52118c7a1a34ae8857f09e213d42968d758a561424217453582061d72281c3550d3e2ea45f09603293107461aa8bb703a22c0428197810e2e2f34b6186cf0b164bf494d41d186aa1a7c5d485030d9e074417a87170de62edcacf8535151e18d411c9211149914d636783df0a6a35d427c963d8aea4d12acfc71707860f2454796c31aeb262c4c7863d05b24c6c11e8289016a473c5e6858b0ebe21149a285752c7914d611e83df2dd22e645e6974d2245140e0e883550d3e2ea4b018be086a311dc30141d1851e0d5417a869f0e2e0e84379833d29321c7436787452eba0e5cafb97811aea42841f3825116022edc5ed959f112e1f243e58849249e0c8419195fd0e16140c29a814b023a17541a881d10ef55d76a4c86cf06aa2f6c313964b151e08e41e4921106aa2932b25d49906aa2f6c34f8ba90dce0f7c5e6975d06f6592c19a575d8dce1b3c379947b03920ce4b25c6c92ef152661aa94992f16592c5e656c389fe2f0ab25c3552bee1bcc368975d28f62a3c0e68b00a9330d545e696c30dce0d5417a87170de6162c3688be117b61a641f1964b09f21b2443b949906695e2eb6183552eb22f82bc0c3c716015de61aa86f30dce1b3cb258bdaa5d74bac94d513587ea44d2b8fc6312e3d479638d91e4abbf087caef555381b6554a9d7c6dd275d5c6e36c971aa52b18ec94a51d58dba4752613c6dd184d58e61839638a71f18c49c75775822657aaa2fc04728bd50de1bd9436a9831b5ca6052ef8da24bba901c6b52405550601b9540aebb) (q (ReplayFast.packedGroup 6 0x5de42b6823526260cb435a86ad17762d845de8b8d0812195493c8d6d2baa0ee242ac0090c061bb4206931317765e2c30186ed0e7a228c3a8929b07861b34004862d26c6229c42588a510925b442e197790ada4c4c19686b50d5a2d845de8ac5171a195493c8d6d054a4b72206c2350012180c376931314820f461fd8b36853b0ff41fc8a32846b08d400486030dda4c4cbc5862d0d9a0a749b1873d114e229442588492da2171c5dd429d846a002430186ed26260fa45dd920710aa229211ac0090c061bb4989978b0c5a0cb42c586cd0d5a08d41f493630e7a15b4bbc88a71146212c3dd875125360f0c5de8b8d07a218ec27892c90ca62a0c11b8865053a11d4a5442358012180c3769313065a08d445287390ca60f465b096a1158908d635686b50012180c37693132f1618b419686cd107e21241e89641081a1a5439c83c3114e228c3dd87512e364c8cbbc8ac314820ff45b08bbd171a4c841dc86550c7613c4a1f82350c3e0a7405d97830bc20b8a206c65315850cb630186ed2f161b3435a8355065a1034316929b254a567444b88910c9e212488e873d07d20fd45108a312c822912206c32d0c060d54372840d146a44d45a6440d8dca180c004840d10420e843768a5d080e546c88c843725ee2ed2a8dc6e50c06002420688492f16546c2e391a71769546e3728bd290ab212442a86032f161ad435688952d2e4ba252eca5d0dca180c376832d14964b645e04a5d8dca180c004832d081a212437683d114ba193c30186ed0dca1b3435a9135292a590462654958ca62b7a206c40d114a4e928bec54109a2161a1d1c14d035a47c41c4432d8c060024376832d07464c4c20ac3c915050e8e37283a3081b0fd452543a38d9a0c3c372978b0c060024196840d06aa1bb43568a4b151a2cfc11c83a3082a21148ea96a9172e106c3a0c63b290510568ec911d234217e45e0816709fa15921d1c6ed0b86171c5e9865524f2509c0f38acf270e1d0445382c504ae212c6b693af172d0cb630180092f161b9418786cd065a0e8c206c3550dda292c4c0898517b20fd4967946f2c52519c2a4854b08290f468be860287470cb412883c300121b9418783d10fd21d9c1d1961f297d0e8e3728a4b07ea09441d083a3172e13c4b7180bd080e4384a8d8e388747180c376978b0dca0e8c567973517810e8e211862f0c7a1ac4357962105b208f423a9425051207240549495275d0cb61e1860300121bb4bc586cd0c5a4c4c19683a326c61cf42b688a71096002430186ed26265e2c31686cd2f210e8e1fa8a40865b0024301978b065a0e8c1fa8a472e625d1a196c0090c061bb4989978b0c5a1b349b1873d2ef22ef2004c6030dda5e2c373830f0d9a5e7cbda832d2eee5d4c51e8ba307ea192c376873d114e212c316936306aa162c967946f2c52519cb18947702a2086c074845900121034baa57538d9a1b9cbc586032f3e0cb4ba9884b2f6a18b437683c314fe28f496483f517121cf48d28b9caea71bb44539752af6b0cb4301979f2f161bb437383c92eef4a6c448911d2ea71cf41fa8a3c865b0cb4ba95645a34a4e32ad8c2cd059654fa20ac21b01d21052196c6e70dca2e9c373832d2eee28f2196c6032f1618b437386cd07aa5ed419688a711461d4494d894f12a62e742b58b89299629fcad897bb1746192cb2257bb848e1b9c5c497b98d621abcadb55b18dce180cbc5862d0d9a2b043299645174618ecad857b58dce28f2196c6030dda1b9c903873d27064e341f4832caf670fa41fe93b515815e8e8f496e725564f3407a82e6aeef180c376978b0dce1b34316932326c622441f483fd07f64474903832d95821b9c35a92dd16660cb45d052cf8dda5d1c9eb94ac881b5ddc1c4840d259e1f42bcfc6e70dca2e9a301cbdf2f66180cbda979e84ef0f2413b579faf3e5e8c37386b10d5e2e9454595b714922efc2b497b907ea0ff41f48b69276a2b32bdcd7b9159a44bc1238b68af73194c8d097b78dee2ecabdad61f0c05417683d8e9f052a4172301c6e7174a180c44c979f2e362e52301cb952f66180c425978b23aa170cbd1865709d22a2cae882d92f4d180ebcf884b2f164ebc8ea8219084615b4403862d0e225e8c330858b04aa5ed440386030932127c327845b01c6176c42084deaf6b11dc5df42558c020952bd9d79f2f16228c3a893232f662efaad8d5b129051a8e39f873d0bf61a8abd9c6e72f3e15a45d257b189e2161aad8c4e508fa195c31d978b0dce1b3435886af083626d426795b10d1e170c9c192a12d515ebe2f48692af5b13f421185670a455eae3d187d4af530b2426a866caf475e8c5df57a7959a4e0c52457a58dee4c4abd1c6e517ba5e8c5ef978b0dce2e942b4932311224474a578bb2af472f7c3258bd6af43192c39f579f8dca2f72bcec56d23aa4994395578b97921b9c5cf978b179a1bb49898bb8a997190ca6556a187fe48bc196c32d2d415e6e232822d0bd95e66b3996e1a32a5c6ab50c6b50d5a5a8233ec67d0c41532ea6596e0af2f18ec8f2517d89f6150c8be579594860fd45b1517d8d9a1ab441088490a7645f4385579381da034abc5c6e517955de645388a51096212483c4c258c4a172c6125761936a133aa3ec6ed28fa5d1abaec6610e893096335967110de145c42494ac983f2efc2e58bb89833306461285c7183d) (ReplayFast.packedGroup 6 0x45ac203563181de0ba4b09c6b90d8e0aac1538370a2db1b1c358833517b6181cad7873122d957e62cb82732cfd45b636386b1179a2f7c5f085cb22d9547e68e951f1a0957561b482bea7034e045d455af87c61d12ac7c6170d8a181c2ca86b108ce11a4258852d0865549e2e38d90aa37043ca9354a986320c6c8195495846e5cf2a3ac46f169950fe06f814703454ffe07c967ca45711b491553c9a792225a703cfcb1fb6096470353f5958a0b1c54153c7a122410c12c8e42a7734ee439553a389fe4ca28ffc65700a2012c23e91fe8973195c30584b90d154d4608f801103a54cbe27184b4a6570abc7a0531788f215924a7c94f12a6021298ac0512b1d4c2607a80fd287d4bde3208736a593055497f46fb89fe1bea952c14d24b54a464138552a4f311f427184cea3e30f2411c83f32343194c3ed48ab8dee22aa8b9c64107b609049e38736987f15ac95a4c3d89fe22ac9c483b1114617ec8d04c0788c2111a5fac6f723412fce34e87248d5713ec37b86aa970b0f0c1e295ae96ef162c316917325351d563aa83ae969b164c2f44b498c6615acb5e4b45a3e206b256dd71b24ca4eba3edc7db15b61a749fa4adba3421a5c3ed4ad387de5312531c6270e49297e31786d714bb15ac3954a35845a077a519c30b04960f024efc00906720cd4115933e92833dcc0c68ea0927f3a4c0c68f5e90f744748ec84ff2ed252ba434c6f70d291bf627f86f7262d1b9e3a993a28dcb025c0174561a656158234cd45927e1180e004803d066d17e6004947127da44f22e8c8091681173e0048075007a01ccb2445ada2ea1704bcd85ba8ac7172c2e38bce8abf3a6c7b5818d1fd9152e59d869f16cd14e60da93ff27a5108621085cf0b39148631d84aa867f059c9b886a90abd0cb627f81670ac906e61e4887b241e4a6a004c6e7001206e45d4426187922a3a0ddc63d2bf106e600485d12f1606e42b7886883731a6429c8603112e21248d3832d0c0606e437986a10b5a14e444b8849234e22448ec8261037619342fc833f0ac6002452f8c3916922b6c0b396a116ed0cfe0048c2c84c3180c0dc86a10a72225c42491a710322264430884b00125e2c36681bb067e277c316866b0cd203a4b1d82150b3a108401b82612cad0cfe2a585210e1d06ee0048569185906e6bc5862d0a721b3444c884b0b3a1084b1d80370c06225c42491a710c2098400496d10e0e1c242a581bb067e06e48d6866901d2136440789df0eb506e600486030dfa06e219fc603112e212429c91a70d320cb20dcc6991132212cbc5862d0a721b342ce85ad0c06225c42487090e0e152c38896d10a264d440dc851b234e00241968b490c9a1a6400486e518722b6c0ff87451ddd0cb60048c3e83735e2c29c963b0372180c0dd830f067e07bc3d487cf065916b629c8603112e21248d38699001216b43248c3e8b5b1b34388978b0c06225c42485391132212c31686ef2da21674383851326a2152c9748421234e218442b8699001216b419f893f0cd230fa49fc6030dde14e444c88570b5a225c42486cd2f16212c97481bb2c760024187954101d246b461f46998d3224fc29c80090c065e2c5fd93231132225c425884923aa469c5fa493f80122f0c27297b90c3e18ec29c978b0d9a1a64316856f1132212cb2f859c912b2e64130c26123a921a60048bc28a731a6400486e710d22ea45e185690a722eda434d78b0c06171c0048bd48f4f1bc497b479d81de0a9cb794699801217463728be08a730024301978b0d5a4c8c44b8849234e14e434c441d8dda10722d0c3f307f22cba288c5430a2115be2b493228a23108cb8d9309265d1076b0994ac865b06ec1c442fbad460986932971a846b099407082608377174410b963a821b476498a4093ac624bea004ca330a22002408688a3237e1b9411a809310ba28d45cb410d85f628ca049c0090a2213f40dd8235065a180c376978b0dca1b342b78941127e2e14ba386250c96172c967973128fa229c45288a30a96212c4308849237e51dc2cf936f0aba107410b81b901260434948456f85f6002428881bb046a1b9445191bf26de0584b19874507aa4dac91792bb2de1144611a86e517810bee11a86030dda1b9490387390ca62f4c5258acf271a5a8459f41bb846a5e2c301800910aa1b945ec8869046a180c00486ed0dca28cc0dd873d240e1ce41f486530a22159c9da82fa8a231b94a4a96a1189906ee434833d046a0cb400486032f161b9418786cd0d5a229c45288a31096215c8df81bb0a22121c2b38c4d0a7251d2288c6cd061e5e2c3018009065a08d4434833d114a229c4258857114646fc0dd8a330dca1ab451a8c070a722fca17dca3515a506ee42486ed0e26162c2e388950bfa1c1cb6885110a2e17cc318924f0b4206ec9e9879d0f4e0bec3f7810d0aca15ba434c00914ba159c11a860300121b945a68a6110d230aa52ed78b0c06002442a82350dca29745318b3b10d230f252ec009046a180c3728a5d14a62d144348bf294bb28cc51ac4f10c761b9c35886af2b6e5a3423e9483048e5a3c4da9788946708d419686e516d52156bbc9746846b180c004978b0d9a08d4206c62d0dda171c90388a7114a228c42588490ea25b44991423590aa0a3cbc586030dda103439e88a30ea24a6c1e186cd001218b49b188a71096229442496d10b86))))) (q (q (q (ReplayFast.packedGroup 6 0x53ec07191f2a5c3011c69494fd036a4b82a7bc451097a36928b6d16d08925e4448c8daca46b11346d2516d9b5e5624688837b2bf25e2c1a18d9b198e34a418d86c70d620cdc0a494f70422011c2c98aad15ee2be41558ca301b247cc91a87d504a20e3c8b685c71b595e4622484512e77502c6d2558986f657e4bc58cc71a520c6c0a482112e760404bbb9588af17331c0a482111a5206d418d81eb0f521f3c1c452bf82064afabc0c30f285a34a418d8cc6aeef5cf46d687052ed336a42c18daeae7b164ca8a8daeae770cf41a3933b19c95cc60bc8d7eae5b038c64196d101ba328ab68c6170c0e5b3e25593cead7b08c434285e6acbf225412880aaac0f09749e955d584220d1c0f554ef97720734541518d8c1e1864a7795d5231954c606c80e5193554962e385c517ad4e869d081870312324a8b6c68522d953ce2c98597044608128afd15f1a114e8666b8193192945b68b693a0a9df164c2cb822704091ef604487bca9bb1e440d1515fa2be340aa6ad6bd17b5521e99986c70b2e16541f1969f27e210ca9f4d3e91a254fbe9f7845d08b636ea9f7d3ef1b8d4fa668185a91a394e0622b845d1b514bae69495311a794a1e2c9859729a9497e6d2859b1a551a363469184a47f497c2a951b7a9ba34728c2c5d117bd45aeb2f8d529b43186436397309b2b183c30b923e9a77164c23794ee98d34e3cb96948694bf11c448c4a19846651d248cc231169922562cb967e90a3320c24a8da68d1b1a3430386b10e5e1a343a188508d1b2f842c9868d123208ccb9e86170d8a181c35885e928ea280c23885290956225248ccbe112321a34b9e8bcd151e2864a7091b69433164c5ea8bcd12321a341bd86c70b2e1ac41c88bdf03be0ce497483c325d5246630786170d8e181c4c7898b22d61a341bd973d0d8e164c3588bcd17aa24645ef92e91116221442587512c764a6c0e483c3067124665b6973d2f02364450c8cff02ee246250cd73d16da5e046c88a191a3a05e448c4a19ae7a1a34526818b030e36841ae8cec9407164c11993e8938703d413c817707ce4ea4b3e49ab990235fc2498d8692331a34b9e88510d721864363860729c2538c48c828718d2480416c8155080e0de248cc3e717c249246c846fb98f6341412c8d008d1b1a3436386b1066e1bea3a7c22704051bee5808be10e222f3436b859317aa1a343a789190786186430389ab050e02f41ec8b9916da0bc45e18a5f176e1bec44b49ab96022f845e6973d151e4e3c41f88972261246636386b106662f349438be08e9f1a3436386b10e9e0ccc6918b008e9f1d3c1ec86c70d7221443a7868d04f231a4b6783708e9f1a3436386b11b2a24643a7868d2e7a0f544d589c305c603d40be49c38462581a4d5d5250d721b1c1da95b506e201c4b79491987865494b9e88510d8a186435883ff27524da4ada9297007e286448c8a03135614c436d862d2f3a270a3a7c68d10a2164c2cb93810e9e088c10182d91a764614991c1752751461636386b11b2b0cdc1f34d3b90a24e043a785930b2e088c10182d92de24614346973d0c321b1c358833329362f849248d910d0a36523a7d38101f21a34a92973d10a21ae430786170c321b1c30383712e765b443a7840705c6542c8b5474f8d621a34363885127021ae41b8973d2a4a5bc40a9973b2da20ccc07c833d051e0b64b09922f1316021492b9323089253cc6c88d271abe34ec6508d8708e200dc10b81b503d603746c587a902a21d3ab68c0f90d8e1ac40bc8175066e5794b6883e6ae77186403a82db0462101cada92e32c0f273c580538190a2181c2be9192a64749245f04895975222545e6468dae7a2144991942d28921a32991d5f903925cf442885930d1a581c1168b4d08e21b143588bcd17c258ec41f8897264614a49c0468d8c1e181c2ca8d730d1a1a3c6ab8d6d09ea086c21797550afe2f344c68989173236b468e8dc7083e053cb9d57558c1e181c34685850d1d0b5e10d80e505ad4a1e30c8607050a2c049438a8eaea7129c217522d8b2e00f4114922d03bd57e636386b1285a57e419a528787964a1ab9ecbcd0b262f542e38bdeae6356d41df56f18d721b1c2c9859706e622043f054dda9ba3402b68c6190c0e0a1cb67c2d9080d31a630c8607050e0b6416f91c298bf31a462f56a1806e085c92d569781ca0e8ab47c6070d621cbaa4ec0eb01092146428837b17b6164c2cb96d12d2e0e442f1968f17be4ccc0ef8d3326662a3c2c98bd50dde2f3436886490c4a5b44a4e825707c63642b4bcbdb10a25a5c999968ead2f2c04a7096d1179a164c54781cd0bc634ca8dbd1b71601597e65f851b1a99550630386b102f21cda8dbc1cd1a6521462c985e310a134d669a8d5904b2323a8c6c227238545b62c98c2580fa01ec2f3485197b6597c5ed916d2d2e0cf436285930d6215d45e696a11ae634cc6e38c251aae37344288ba90a52106c0a88217006e18945ea898d151e2f7c32482cd039a51fc1c48459231921460a882172d42189436e851717aa2a3c5ef859d0dde0b340e68549108a550442891b6984b0b142c98bdb0aea2f34b5086c50d6237345ea8bdf0c921bbc61296712d9e2ea2b71c4692b495b462c996a117995af656882c7151d5a862e585c518cd45b62cb916d03c65a5e9998bdb2d1f1d14b2fc593179a2f542e2973eac93) (ReplayFast.packedGroup 6 0xb4e06684610eea165c1698c830076025c9e881771a5235fc18e81731a22051c08d8101020646c40268ce485a70324230924505a6032406b8786912b05d468842d385a6216e05580890f0f130c651433b85564bb2169c0c904a20b4a066c0cd08c233dc08280c90eea046c0a585731b510336230924519ee0334641833b0f0e353219dc0e10676541a3c3c7871a220c3c3eac15924011e1e67b80cd1906032423092452a12094419d8d4d05a708bc07e82eb0d1236ba066ccf7020a1dc406484610eea0b4c688814702360c3ca708d2929ee033410a82191a9a34ec6d64771808e1f549438d3c85a70b4c6a687712e620414230877502360c3c18e94e11a511dc60ac80c901ee00ec230879f029604fc6d48ce508da459491d8d3d045634a40bc8d7f04ae545a169c0c9007604142308775045e0b4c08d814b027e36a4672846d24750b4e2cb93d11a520c74b9840cd819233dc08284610eea34440a3811b061e5384694831d1afe03346a6885b0d120e5cb4789c2819b34440a38cf7006a03943ad876f019a328cae38295053234f46cd835b250d033626180c9819235340668d3d006a011c230879f0f02083c3b88d11028e369c169946324d51e1624a80b08ee303246a684610f3e033469e87810eea49143b88c8302e633dc6d593e72ed11dc6054833b10a202c219dc59704a209649f68d28819311843cf80cd1a7a1e04922877119460cec6418089019234440558251112a1e1469440c98ee2328c19d8c83011211843cf80cd1a7a1e0402382d3248a00d40a3965f1a5208343ad876f019206446cd94fd03123394b3c8cf686771dc4651822f08c21e7c0668d3d0f02011c16980350b2e4f4407a8d29041a0cec13c817705c633dc147808f02f234440a381890eb61dbc063433b8b2e4f446948771045e033469e84610f3e1dd430786190d8e1ac46bf8339063a545c1288787012e33dc082811b028e04fc6888ce527fe0cec16147878c2e181c25596828ee311843cf80cd1a7a1e043ba804b0f0e34a43b88d11028e466c01d8095236204049168d7f246b0c7408d522d8c2e181c13c96cea337033469e84610f3e1e043c382d30ee234440a392451906466c128937310a321446d5519b9a520834077822f05c64f2c1478d9b25c20cf41a58ce522d30554b324787809608bc23092450b2e00f4a7081df27a20c3c1288c83281e541c09f8cf72a3633923b8c4610f3e033469e8d290ee2320c3c2c7851afe0974a8b4785990611843cf80cd1a7a1e04922817519ee36ac42895748ee305e4b6887711afd1e066d3859701d2037407180e71a9a328c6418d1102f24f44b688d7f1a521dc61289516819b0b4c6d382252386033407480dd1a9a0a9c65142d3889251d2066c0cd250e0d84672813f06b6366c3ea833d006a47cc3c294e7031e50b2066c22523860a3c943835b1b360d8467287810f0e1e143e1877105a635341538ca303320332169c22523860a3c2c98597042a08746948dad03be178c128866105a51e06943835b1b360d84672822523860cf430786192692539c6a682bf031e085410e8d111a5236b407684cb007a36948b4941d1b51118601a860f0d8a1864358878108c24a1c112836106b64d2419e87d523863394a7b8d4d057e04fc26184cb1b4e369429880e9283a1d5c6d4821d2afa36b2230c0351a7a011c8cd922d19ca04fc91a94f70eae1184ac48da688c334f49168ce5027e48d401a804729ee1d5c8cd846129fe320c07080df2abd11863ff846d08c211bc6d48da51b5a14dc2d48440ab1303a4073955f9a9a3444117933ea9ff00ec69e922d19ca04fc91a8035008e1e04a7b875702061ae436286c70d7e164c35885731b524ae46d2941d02620d2c6cd94fd1a9a039406d8d111946012c04a817329fd53de2249475143253dc6d654758b26557ca7d54638b26198433385e31b5948b60aa8139233734f4916919aa5cb039c0d2522da45a051c0a597691a2148b61ae8d9b067a1eac01a8597246a48b46d6979122da518c0da8d29007a538411581df06564c846bf94751946036c06b92e4a8eb01342c9951b19ee0e94a3a8b64a8c7518c0f78ca328eb16a42658da4a45b48b41ae8d9b02aa013419e80470f5608cca3a8d29036a518c0f58ca3051e0a4c0698d4d002a0254ab18c8308925e2c3ab54758466165c01e808528ea11246d3875701c603a4972cc8327a2353291ac20f04263534b9e8daca45b0554026859300fa48d4106820f042634a46a68dad245a4b9291ac0d500fa011c2c987572f22557c6d6519b867a34f40238781006a1ae43638ce506f204fca7394fd1a9a083c91a919b194606346885235a336344407287570986369c2659234a33715dc2bd8da91b4e11648cd54fd8c1e185c3638607045e53f4651804b01de4f2c15580d3002a5922a7ec18d285b34442be8daea69308bc2c98597040a4d248e18361054e0cf46cd8ce519460664a73516d808e084c3ab47d5808e011469e836119c90e2e1c5833d068e4f14672438baeee36bca16916d1b5a34a40da94fd0422011cbc885851b4e5e041c595890faa0944b9691f2ab130e2cbd581cea2db03e48b6828f046236bc34282e8a85b45b41478211008e165c11493d1285a320c187838b0faa56246d7578b81c6035c6d38ca30096451aac4c03301f20ba434286891b4e)) (q (ReplayFast.packedGroup 6 0x1dcc3d4944f0fc1301e18796cb12f9281e6878d0105a6340c0da8101012a03ac65c86c50d8e335c08c834b02ee511c6868773246920a6503804b0b2a165c01f8095005e040465c8d1d1a2a116c4fb8d01043220a460b8432905334744fb8d01043200dc68a845b140e47cc414875b101e012c2ca8597007e025401781011972121c60396e3182f143c3ae4c079a3232e422d86c50b261ac468b852d0a32138460b8552940f01243f049f79a3a012c01f860f0c2e181c2c985970b2a130c68a845b180e342410f8cb92bf221440a48d052a3e1a3c25880e9012a00bc0808c531a2e5b8c287875d140e54944fb4c539a123474382860f0c0e547c3478bd6980f130c2cb822b03be2fe630b931910a12dbe025803f0c2e181c2ca846902ba10bca4e84b096a329cc5a88d1e95471e1c2338687154631ec68280e10b2a10bc24395a50a1e286465c8d09029202c43b2877702460c3ca24897c9547165c1288a350df5176e2438d151a3a116c30b859301d20874270880f0eee1fd4090811d027a05240428d092816089411593e91a02314c2ed81cd26322a8a5a8c57701922d442358b4e96a303245a88cb1169e132c0418b6f29d2181c307868b1aee2f5c6dc8dc31b92374c59386670a6e3564677963127892c962c98b2516352dbe5a780830c2e1b1436386070b2e16543589345086612c498c81df22a92d3e36286b1169d2d462618cb09233183c30385930bc624643484b4f8a5a5692591c62528fd1f863f08d1294eb185c30384b094e7032453080c90182183c30b87e1099d29862ca8467085e1e1c52ac6072d1914d609f85348d0f164c343922493870d8494348959b8a14dc675485b84321d72428c6c50b2a1ac4219842f08d214b23f0c59302551e1e2ca878188ce5d4a3b8c15325fd1b96026810f0dc903260648cc6852f0a5c1c58a59091715ac52a438b8ace15b45304297852e29442b48a4e852f2fe45b7816714a50a46036806f169904260259360820f16a45b240cd8b26165460340c9819a03246b2821b042e3534afc8d28819b03346d380c91aca05240838ce502060a44641829702361de408487a301d21e046a68d3d2de253ca14bc0c91aca165c187831b063234a46bf827b03c50a460838ce5020601140668da7019235940a4803518e6183c303859701c6042408d830f06360c6469495f9230e51240f18d4d1a7a1f846d694fb0d1e094499983470cce46445a782d116a2122c14b829116ed04260228da7019235940a480350b2616543bc91f3089211342238da4820f03346d380c91aca052401a804d020e04243bc838b0ee2328c0218757248a1e1c694831b2a8a046c67b810110a21b962cb859500761b923c3c0cd1b4e0e2c01a8107019235940a487711946010c3ab924502121de402685970b2a00f43c3830f02360404082802f19ee025c428cc8310a2564a3c3c0c92bf235340218d65029200d42cb91872892078c69e8dad04a247aa3b8c0cd1b4e0e2c0848779020e01340648d65029200d42cb87711a9a1e1c694803d2a3633dc082811b061e0c648c3944903c635fc69e8dad04a209ec8b68c83248a15223c3c1090ef21dc46a680cd1b4e0e2c083804d019235940a480350636551408d8cf7000a0044a8d875700761e7c6418259039d1dc602680c91aca0524afc8d290636551408d8cf70202546c03995cd2c2604d21c5c0c91aca052406a80e901ba038c0738d4d1946320c688838b012a34f415380d2821303346d387a3021203a406e87811a9a328c69e82d384460a9c8e14109806a03346d38107019235940a491f3008e34f400280c91aca04248c38d29063623fa084c6c70b261ac4187833728ae0cf48a9410788921134b9d40cd821233dc08280c91aca0b4c18786c70d620cdc083859328ae0cf48a98d3d068e339406693c51a211a2607281ac85a7042467b8105019235940a482d302361dd43c989c31a221a246a680e5034606243c34689819257e40848cf7020a35940a482d302361dec3eb87790f46041c2c99457071e0cf4b9e94f31b5e36b497586890d07172c59145498116038405542d3821233dc0648d65020e052401a859706360c646948d7f2bf251240f1918704f635346d682511a7a320c07080472a0e1d94bc8875a821303246b280cd1a22042418c81751afd042606486170d8a1b1c30386b10212320c2a48d29066e0b4c6bf952104ba36ac29884b314ea29cc2b38a708a93033468881090192186430385972bf215240f181750511152606486c70d620cd4169c0cd1129042606681731a21033606680d90f0d041e2c9820b043e086c6d68d4d0d0e11bc2f340cd819235940a481ad0192359463985890f2a1e5c3e080cd1a5204241878106821303246b295f91a9a086c0a480350b2e51240f191871b5a094469e942b059e369414a84c11945041e0648d650b1231cc0668d292bf2353410d87950fa61e4c3ba8149006a046c091838f0712001408481070de61b4c3ad88770a925e444428706819b1e543e987930f3e1dd40a48035042e0c6cae5811b071e0e2400280110212041c37986d30eb6073c0e9875f0c62211421040c99b5e0b4c6a680cd1a2203940a38771019200d42c986830afe36b410e938124b5118604480aa819b0b4c6a680cd01921184922817502e635fc641825b01c2216a4e1c5851b5d) (q (ReplayFast.packedGroup 6 0x1e1c63b811f009203944288487034200fc0ae88ed1922012c915822b197609648c8817d0282546c65a48ed81921624234815d007e459465e85a918ee176c65f8851090e183c30c85930182564c14a82bd0eca23b43d68085289e08ac0da8cba8df753c42c445db8192181c42886170bb612c426186fb16992d3e9d69574969b176cb6d811e8df72d34064858908d2181c42886170bb612c434380fd2dc6143c08f803f29e2552c37d8c75195e329464984512882087c1098c9d2ad6326237dcb4d01921624234860710a2185c2ed84b10d0e121cb71850f023e036437d93f929b632346428c7908a2302429a833d042653cc63e46fb823e03640a3803501921624234860710a2185c2ed84b10d0e121c2c98597031a064463c86fb19da338cac98881248a45b466d4b4d8c0e03242c488510c2e176c2588487023e31dc2618c9127f22cae0c68189196a552c65b45db8bb605dc07a80c90b1200fc36286c71656012c04a944d236204640ab80d32c2604e2595c0c90b1211a43c3860f0c2e502c2674b27820a06248c145db81ea03243c3858908d200fc30786170bb6513491e9228964b0634ab34b1b889a47ca554c45123e52a8e15580d28bb703242c496e30a1e176c08f81470b2e4f4469181230ef61f5c07a878715460174073897d1ad2025416983891a7e0d0c06982ab1b392a8e06485892dc6143c2ed811f028e165c9e88d230e6f048c3ba95688bb703242c4859727a2176c07a878708d2047c01f8ccb01ce1cdc0268157281648a40428cc91982082c024844d25491cde08f80c90f0e332c073859727a232ec65a87372de2348c66094f3042e32f41a383a28e6f047c0a080c90b121e1c66580f510a2121c234803f289a48a46488051031a33242268736953f165c6a293d125090cee077833a952b04143ae4a93801a07aa532c23323f5295e29b854c9407164c2e585c913e9236622c84d9246215322c4c5890d8a165406488d92aa927de33085e2939f06b4adf82ce8b1303242c48467169d2366358852c912b14dc2db4589819216243078617139e2d3a346c8951b69162634680c9140616245a780811636164c4fb8bd313ee23642c480c9169e164c52b8c4b18425e9461b49f791b216240648b4f240e228c3a88a9514ca27dc52b8c472242306a4fbc0c90096280c4fb803f0d8e1ac494d83c31b420ce49244a658b12032490388a7152a212c5018b4f01022c6c46c89f70d8e1ac45498a9f08562a8c19c83c307aa313c5c3913514c92a8e5548c272df62caa54fc0c90b122d3c2ca8a5708652a565fc80c8952703245018b4f01022c6c5e548d9823e162406488d900962d3c040803f06f6280c30b859514ae10cc98c8a9316362a543469207114a212454f965525d230ca54fc64f0dde1b4c551840d153e18d434a83c3079236845bc4aa38dde4c4c3464a958b262a546228aa318ad2c6ea43839e954713f42b493290d192a561bd85930d622a8c54a948b0d1a1bb45dd931317a52a8e36985cb28fa1a3254ac593179d2a4e2c98ba106f62e7c36893110c6218b43128a950e862a4a539c6d12621295e362934529d123660d085868b13047c0d088d90b12161a501c083169d27de30b86c50b2e16540ef81e126324d1421949cf88be133a4bec0e72a45236630b80c90d8a1ac4296860f2ec11cde9368cca8bb700d401b8cba8b13047c064803f0c2e181c2cb804b09962d3c03e80810106214498c848103be1cdca8d80d3034205fc30786c70c0e162444783dd0d1e1d122c4c8d9034205fc1e186c70d620cdc362852d0b26176c2c48bd10c1e181c09c868d2c261a3c5b88a57226a30522c4c60f0b12181c2c986e102721a34b0987130d1e273c4be8bd7164e192c27d86f70e72229492782f116f525f64be94de939f544c6dd8d53199a36cc073821d0cce00d48cb497d8e0a146466045db8bb61d0c1f348d9a7de371c6e68d7319fe36dc6e08cd31a66273c02480e7006a146410b931e8e6f012c064803f0c0e214424091b10d8e165c5a780830c2e4c640ef958f0d8a0464ada81771a461cdc06448299b8e54a46db47e18fc254945c747e18b26300c60285cb17f91cde35886070e6e164c3f08aff15fa2bdc57c92492a4d1f8636286c70b2e1ac49a283332b4a020c0ef46fb99da11446734683812a02740c145db8b262c6c3418b24823f047c2be8b50823f2d4453980c9192a176c23586fb14062a8c08f46fb8b265af208fc0c914e632542ed846b169a3424682821b1a2a03a465c8149006a1654aaa850f08d610bc025803f0c2e181c2cb8227045a340c4be8047096202540178101023e1de48f9940b22e1176e2618d1d1a2a116c65c85db18f6038c37d87e10292052c684944d1a2d1f864fb8d0105a6340c0da80471a3a086401b803f0b2a1d5c9228775105233c4aba87e1280920a61698d0301de012c04e951b19ae517c1a5833b1a1d1bee68a85db18f6038c65c8d1d08b627dc6808219009600fc30786190c0e547c34786fb050e23640be951b19ae04fc2ca853523221f8628784870865176e65c804b007e183c30385970b2a03ac04a802f02021f840a4814b1a12345c23496e3289a10bc2878d052a3e1a3c2ed47e1809616542cb803f012a00bc0808cb91a2a34744fb8d01043220a40748d0505a6340c0da950f051e0aac5038c070236) (ReplayFast.packedGroup 6 0x52aa02dc11f0192106c36286c70b2e1ac4169805b19ae05cc0bc8ceb196a14c408c8ce10a3a042464980db019a337467693d119b245542cd9504819b016c06e80db19d2068c66e405b85a6047c064841b0d8a1ac402d817302ee32e468c85310a3a033468280db01d232542618d14819b047c6868cb905a6032420d86c70b2e1ac49e884c11a020ce42ed8c9480b7016c169811f0192106c36286c70b2e046408480cd192a33c406e80db27423454682846d27a2068c8db80d505a600ec101811f1972032420d86c50d623464298851d136e3024914915e819b1b14363811900b60b4c064841b0c321ac40bc95410a620efc06680dd0b020a5a066c6c70c3205e41df86c50192106c35885310212165c64880cd27a2326c2c08c3a819b03240848cab0a3a05e4650954100761b1c2cb85950d6245542798c9680b70b4c01d80c908361b1430c86c70b2e1654358852f095e4f4426086870232016c0bc954122aa0efc0668ca9192232ac6508c970a3613ce18e890715da2c24588802f079215ac05a80b71521033636382d3095e1304343861900b605e41df86c50d62165c9e891552a82032420d852f01ba0a5c0d180cd1b8e33346978d8b1b8a166c18e94d8852f185c064841b0c0e12ac6de8cf903260a5a066c59705a64f4436280c908361ac429780cd034613cc6678cbb29da334c28b8c0c89e7032420d851b09e636dc6c18d2b24be5412279c10309e5016e08f805b0192345c65c8c9519e2146c08180dd2742047468a8773019a1dfc0988d128d0f165c9e886c50192106c358852f023e1b1c0b981771a2e32e46808c951a1a0ce428d85db863a03745858d15034646da260c59705a64f4408f805b00ba035436286c7021204640b992ed0556281a257c11f095e341468b8cb901b603a40818c951a2a130468984f38a6e13ca257c2d30d8a1b1c0b98119021212bc3438ca90a6e176a343c0dd01b635446a980cd0a6e353a2edcc9b194a033461d44af80be12bc06d8c91020613cc65441098076165c2ca810889e7017c064851b2a6d12be064841b1aa632fc8b5843b820654da169c43b05a615cc071811f1a2a160c6e142d38876047c27984af14aa176c169857b19ad176e2bd8d168b13185c30384b285a7038406b811f00b6017c06485930af632546828d1303460b4c205853727d210fc5f88c2f0ffa108c411854c895f13cc21d80e30192106c30b8607095e33a46d88dbb0a6e36ec064841b0d8a1ac46de8529092e145c5f144f38876035c07180cd0996329a21dc43b190a047c63d857b0996321c06e8c74887731e408f8c7b087614dc279443b8192102c21d8c87023e31ec02d80c9191622c4279c577191110ee08f857b18f5047e08f80df01b231d426194f8823f047c07380d50192106c21d897d245a02541698d871a7e13cc2cb93d11a5a032420d86170c0e332ca8b8251095602fa279c0e7087603242cb811f27a234b44be804b007602548d88101083648b402d87a30ef2361c91a8cca887715cc01d84c30b2e047c9e880d9192e12f421d8ca50192068c657859b00be106c36286c70d6232a42798c9913863274a1b8c9089e70324205859b0b12553221dc0d9194a139c06c8c930192102c08f81a3195e166c02f84f3195214dc21d85898ffe1fcc213851b192113ce06c8c930192166c08f805d01aa164c1018c992a9a16a440089f50f5e48a49fd8c9c8407013ca7992292de1069e37c82f51879068e2378686823f0394a9880e709863542064c11f14c2032208fc5db0192214430b8607096213cc0d38203023e37046ab8813043635ca08fc2030bb6068c08f821f043a351a0d1c45b08a21bec6d8411f89e603242c481a32dc6143caac811e8407181c0d384f30192214430b84b10f0e080c3cd88139026012422688ec8407176c2c480c90c1e18642c98597041635145b782052d3a080a476c11f0346051c06485892dc6143c54a853519fe1b94676479b8f0e23b422680490b12057430385db034e13cc06488510c2e12c408f81a3028e121cb71850f08d200fc05d9165153e2a5429a879b19e61b9466e48ed8f0e16240ae86070bb6069c27980c910a2185c258811f0346051c24396e30a1e11a401f8593102602ec8b28d370f3604ac6a748138b1253c46db479b806a116c33384e1101e1ddcaab47878b12057430385db034e03244288617096211a401f85931aa2370410e80bb22ca34fc023878708a204ac6d84787823e03242c484f30c0e214430b84b10346051cb71850f152a14d467c86e519d1069e2c985e30192162423485930cc217a403681a689e7176c08f80e701ca35420d3c11f0346051c2ed80c910a2121c0d38795101e135c3448d50834f181c064858910a2185c258811f0346051cb71850f007e183c3bb86fb099e02548d881010239068e2c494f101922144243811f0bb632fc0728cc90346332c22684f309c220543cd88130f86181c30b84b1034e06b4030814105aa32d414786e5196e0624a878c9089e7176c65f85930cc2199c2f18cd2834713cc66980c9023e1e1c63b8a19198205345a6811f0bb603242c48cbf01ca21442439593248a1e4c59581a289e703244288b51198213cc4764b518bb6032465f821d0f0e31dc019811f01ca2144243814d28561d94ac98b4d89863242476c4510bb603242c48cbf043a)))) (q (q (ReplayFast.packedGroup 6 0xba4b4842778b9e09dc29a828707aa14ba143c6870a2a192c14382c70c4e00ec01f84b509a219b417d886c850f145433086870a6a0a1c465453584ee14d43ed880086930f1c2ed42778a6a1f6c28a88630be209dc94f82c70692247213bc5f110c614d43ed803111c209dc46f45f190c614d43ed8031111a239c47088df05ea1be41f785f111d5223648f85350fb61454325803b007a0fe41a495fb058a0f0c14188ca90c71a1c28a8661050e232c28a85cf058e247c1a4c6870a2a189c325803b007e47341a488a6850f00c4038803b007a01d4321824105d20a1a343c5cf0d0e14d428a87db128e218c4de88f311461d4461f89b090c7251c28a971b11224474bd047db8d9e1b644de45db87e6218a29ac03b007e4cbc01f852b0a8214d428a89a5259e266a29ac5150c96223228ac0310a2a23bc329853513aa1e1c4f345158b9e176c4658515116e14d431987db12160f2c46986ed13f5234e32986948fb71f6c1e588fc8fb708dc32985350e264a6c5bb889908ee212c3ed848d225a24223edd29b11321edc29a82370c6609940e688fc8a2b00c447185db0a6a1454319865311aa234c49c823707921f6a46ac5db0a6a145446586d70b1618cc94f88d5078614bc48e86f907f25dbc49b48d58dae4a7c11b86530e262ddc23b8936915b1bb438545db807a176c00488ad07a644f2456c5db115a24bc29a86330062259c95388e2915b0f0c40945db8a6a18cc45685cf0bb6583447e48d1aa16090449745db8bb624ba45bc6d70db6242a456c031115a0fcc47148ad8c7a00c4343927711c122364ab878712bd218e11d91a08fb70fcc3ed481f87921f6a29ac53512e52006018897b11c624bc376929f07e6232c9dd88a32266223447e83df0a5d1a1e1fe88b68bfb4e1c45b45db8c7a49da2e7c03111c514d694b89468a2b0024947451385de1802288d6e110b912ce2b486d90c664b3442e4421884615b4191440da28644741fa86a284ef1be413b439b8c9619aa1a4c8612ca219b2191d357062b499489642fb8ea217f203bc0450a6900c603b832313160c544bd86cf0dda00c4206931305f6170ca1389e285f7262c18a897b00621bb42ed8891223a1cf41f488971092226442583230d9e10342c582fb04a21c7438996a90e121c1c1bd85130a2e493c17696410c062352018c323062a0bec31a898b12f61b3c376828f00620d24456839b123a0f249ef8899112e212c3db8849084212cc2888925252e24ac32585cb20f252b438491ad02a256c2288c511124d12ce210884904721bb438982f1039a4accb919145046a4b5a1cdc34906460bec18a897b007600fc2e788f72262073444c8adb109624949c785cb252a24aa1a4c98b12f60d54343831512f6262c37683230b161c4c17d88fd22620f2c1bf82ef2ddd0c8e17d898b062a25ec36786ed06921c4c039803f00ea12cc40088971092207c1cd89b31252242c1bf83cb0e161f241bf82ef0a2a0c8c28d8d62903f12cc4bd83490b9e26cc494869f1271200618a82fb0c6a25ec36787250786204c18a82fb0bfb44c447e44b39316176c448911d240e25ec2ed84b30b86225c42483491366469c4e645db862a0bec31a897b0d9e1c941e1922f0a5e2002259d42713e50bee465928d12e608f44c5831512f61b3c01d803d0c96189c17d82872a160b141e18a631132218433585cb12cd0bee03b831512f6190c4b382fb128d0f6e32586270d290c564c183150966251a18ac98312ce25ec03b842300ea01cc18a839d00e2176c48f869f07b6094417585fd06fe23f4343c5cf125d17f601d803d007e40a4714825920e10f6e4c58423007600f434f83db0c9659c446582c5047a190414343db92760f6c46b45dba51a232c03b807500e60c541ce803d0bb60f8c19845db884601d4039839d11fa00f401f81cd20520dfc48f4077869201da18ac34900ee1a1c2ed895f12ce21744198819106a212c27e86d313161bb4389858b084618bcb8885fd0b3a5eb492785c3062a509c48745db93f6244c4f59711039a176c46e43498692257a400d1310e4a0f2447c4349903e20041a489572506260a40fc03f0a561504b01880112ce25cc967898a900327ec4ec8349131600ec01f858b0c5e200450886e32c0614c45eb89eb09f2192c23b914b295e228c8df85650bb6058446e818304720f7449e48018692276436b928113d51e1e23b856b25f50d2601d803f06924cbc4d2434986921e1c4cd4349807600fc99786d10b16262c37688630a820d244418891295a1c2c4d0837b251a580c46889a92262200448143499326262c389911d103e265c27f91ed0e7a481c3af812507d2267417683491ae224922e7c2ff0b9d235650688d5121e22c60e691de90c700fc2954851a7520c140ff87010a6512ce01d803f0c7e11f425946018b16494219fd20b0c020cfa411c63325b5204e2979636900300fc00486030fff1b2429844f39ff6404203bc07700e601d4038894e87b70f6c27947b38b16218c3d992b28f374e3c1e2928a8f0f00ec01f932e8df7108c896468787c614ba2edc3e509e516561fa82f1078e5d3a297c00905fa5c5a279c23d0c82542a260c04f0096187c30982c2895f117cbc642d3a7fa551214bcad104070fd455941a382fa05fc14080be8213086cb4b40cd8b96192c31686ed10ce229cace947d1096) (q (ReplayFast.packedGroup 6 0xdc0198e10869b1be41a64c73856612ec3104c5380120bfc1eb95a8989740c484c831b1e0d311618081de987b086c92d4aa18b861724a138aa098771b2c294841b0191305660a9344986f17149c74c2f8da220fc424859f0e1207241bd83328d571b8417886aa984f08b41198336984322043484c17ad82282a60ac3d5138530361788600981302d40c14c07aece14b258fd367163e1b8460d4c05980a2e742b58b88980b15a42b68b8c97fb095c18b8a6e82571c040954283845e08ac1414bf9806603848f94b2381c655d246fc3bf28b21b1c18689f491b30f1c46f489f95a2172c36886ed0c962b145fc850f17fa2afcb31841b113e2c8ca3b967101d22114425911d111652bc384815111b12ff60498ac297f3172c560897b1585024e23b864b295e024c45345a18b422ac41f78ab28ed355e4249876897e32e4c1638abe97c70bf4199493981ae493449c4b7b84520cca5bcc3e315f51e2e0a8953e8edb1e2c3b64b7788ee30fc2b594b896e30dec19a4b6f84425aca5a8c099017d07de0fb85e12dfd2d3635d9344965704ac267447f858e59721a8c71506a1106623f8418964f00cc01c8e3d1c521c1471d4aed8c5a2bb258ed049207616a480c4b1b8c9e52ba1cac22b0729227644e8264962304b48e4914896135d8cae94aed8dae168a551c19502860d14097957122c52a465ad83c715dd298611593e08a930384107925d0a912956a8b831d0f4628663bc811a942305140a58ec2802b00549154a0d802a546a503c0152b6927f600a931493f70054a654503802a140a4fac01526c927ce00a965a89db005427649b9802a26e24f5c01524ad279e00a923a93c7005490d49d9802a56ea4eac0152451273600a91468487005412149c3802a4c724dec015277926ce00a92029363005495b487f802a21fa241c015090526a600a91bc934b00548e749a1802a45924cec01522b900be00a802e810b00540424895828a225201dc99d0076423c24990848077125c01d499d9c3e386c2478e189337124c6fc49098d8a5be40644883abfa24244414997802a1b0c186830b04824d9243bc58b0dbe0bbc43b49938d8a1aec36086b313f9237600a83d31b424c8417f871b001223748fb80190a5a1b2c115835f2b05262e92c819903223d32097c143025d260e0a2853711b125f6318976a91c7012447145f58dee30f212ac5f504a917e601485f892f7192cacf49138c3a244a2f8c0e30be125ce38d92fc84070ff4101479b84721e6a4b7c6d326b514e6106853892cf1b74bd6495f8c5e59b247cc6d111f1046e09f811a92af0414a8c40a7890a029a4a3c0ef154521461ff8850927b0834ac8493b81b2571a282c505262d24e606b9498872700241c9493780124cf2497c00928e10cce00483328673002419c433580120cd2374c0090dd124ae004941a925318ecbc1492780125302492c00925dd247e1f89378923b0024b3549138c1a4bca487c3f52c5d242e0049154913f1b4444f49098daa523a483c6d52715198e38a866292071b44a3d48fd8dda589a47cc6ed2c51029630b80a491ef00e497c48ef963a0322476c01508e208c4921411b8206046a475c5b32571239e004918691c7039c58d48e1949628dc1e48a1e91bf1d4489982f128d617d41d448dd802a58cc1e9800902de44f40ec91ce91af0de41b881132c8523561eb922e91a73e3c75b818d202523467c781931d6d232e0c48e5a916f059c9c2920a911b5d1c95094769103181430584ce90db1474081813f28a1218e6fa84951ef5204e42e949723a920068f492ab0462139431d865708fa5b9c25580f5083603248d491e505c51f6e26684c90c410cde00483368f670554a9a940d02711cee12d85488d4f0054ab9468781b22c9a336ce331c921c147224131820604c2301c14906360e222fec40b0896109a2f8c49504ba02c22e7c40b0a3a231a29ac6ed0dea312a297c45308b643ba28ac15101d216da246c299052a41821f0ce8f1d120a4c75143b1806e4eca17dc00906060ce2053c24901a2029a143c3ff0cb2091c15d427786e622041ba424f802a0134931423b868a539a03ac5df0d1501ce4428751187d01c69079122807b39f414a8fd280630c141bc4015931625ec3768073114e2184018807100ea005417483e10b9e194c01e897312ce18942e5866b058e232c1439691237223f449783c305f501ce2fe85ce807f406c12e8e16807712548414019801244f200ac277130600fc11d8073007600f403a80150786095c12d88131bc223f41cf83191c1d00563a1823b12ce18c431c8719007e0b142e7823704a2194c018803b002a006401e8d35076223f440983d7049e24bc1f993270e761a9c48f888308ea0bf4310897b0c0619541bd92e912dd0ec64b3823b007a073481a83b107ba24ba1d8c5cf05f61bb44bd403f847600fc1e18813076209440188073007a01d493d8967073e073480d83191db50ec601f83c3102623f201fc277007e260a17dc2f127ed00fe17d85cf047608dc32987130c720944018803b007a00fc93d88fd12ce18c40e687b31c1a407423a848d21e10bee1f083e3102508ee13b82fb130618e411d88d1119508ee2e7823b07e60bec409803b11fa25ec17886ed2776228c89983b102c2060a17dc27705f6260a1f0c27713050bee1f288ca850f00c4038807507c2) (ReplayFast.packedGroup 6 0xa32043c2fd0d7a05340d0830f168a021c2e485d324b625b42dc918f0b7d032e0a680e5001a08748fb830f0a1e032c01a812319ca1de43bd87d7071e174c8f981d1126103ee019814d01ca08745a286890ba61e4c92d9245000602aa065c00d0cce24bc9a086c905fa4d142ab81351d8e15fc75f400d801a032c7f580e50a1e3c0c0a3830f0e6d032e0f58143043603ec1ef83e3001a47dc187850f02b60b3c76b8ce5282a0cf41a283410ee61dec7fb924b0fae0e3c0658f9d08060a3c15a8e7d01b6064ca9640cb867a0f0c330816102ee3824065948525760e247e640cb9fee0a3c15a80cb1cf90b3e287830f001a07ac0ad8143043603ec1ef83e323ee039434483a30f221e4c3ca833d068a0d0492587750fa6048c1c78f13059e3b34201828f056a24ec72742cf9e260f0c330816102ee37b4167948525763b941c4c6270d9e09641d58a7a859f0a3c15a8e4f0443063449c41eb801a086c187850f044205246728123067a1dd43c9868903d63d2a110c21b061e3b1476b80e507460cf40f5c99326964d1207dc00d061e143c07d8feb1e0605ae072812f828e1cda07dc00d061e143c07d812f02b7050c10d815b19ca50541a387751fa61e4c344415b84363bb476b83472d2d04be006812f02fd028e05182bc825f0c3c006812f0292143c09187750f264d0436493452a961a247a5408780a2021a097d34105fa1b244978ec523024d1207dc00d26820bf435e8331009e463c8a985b9010f06140bf86c90012025c298840f13b10036187850f001a013c0978f03010e05e40ba8e311f6242fc0708105011604843bc87672a0e55d4ab08259092a42c48a890b901f6119c0d78084810f3c0c027850f26820cc484f86bd0d920bf48c7822122a6339c67485b91ed238c412d80e1197a021c22289d8825f0c3c28781eb02b60cf417e934102f205d40a1821b19ca0e246f68ecd1e521f3c3e880e10216022c3bf9245015a04bc24a81931e42130c727415b861e07ac28791f702b60f8c0bc8175080a198455194150ef61f5c3b987890286086c672816b071d056e0f5800d009e4d0449783310d7a1b24180918f0442454ca4285b919d233542879485051e013c364822119d20ad43de94150ef21f048c786bd22a616e410d82210d924d140ad89fd01aa0b3c12891748f7b086c7858ded1c9e096c3de4cd5858a33540c14ce98012301c6784aa39e263b340858aa299ab002415f8531081e00ba0f5c21b001a0c3c28781eb067a3394004890919aa3b141b68c9483d707ac6744cf1a8024d12674c21b19d2143c0a4830f02461dec3f587d70ee61e243308ce5071e33c41f1817902ea05ae0e885d10e8a39247e490eb011604141fd816a99e30c3c6738f710cc207441e7871d0e8a3e42674d3c51d89339e0a9892f02690036673800d024a0bf41ba86bb002315dc9a2400d99ce004482c850f1e060c3c1628cd9001a07ac854400d869600349e0909f032a05d47d8401199ce004408182c519b247dc1879457068a0d1c674906299df160c9a24ce9867a1012008cce91dda339c1628cd9061e00440f58f1299d3198417e934107c61d1479641eba3ee1012008c34702860e243e787a9052633a4aea8f0b002205d45518ecc801b50543b987a906960a4c9e081eb032a00347d881731c62096c0708cbc99d3050c1a391630f9e1ea414995d5001a00445518ecd02e65e146f64ce799d23b143308ce71e5933a6674833d19de4f147b44cef99d20cf48fb866119e20d0c2028cee99e341b46738f5299df3ddc67390ea99d30b1466c830f0a1e33947b486612186339e3a283e3125e52ea672c14928aa048a671ced700ee3d2a670c889277e505266ec48f2a8d1da6229840b0ed1336e13a968299b3335c66c821d041e416266cccd72096084c83a4cd78422087c10d904e99a7416c1079076999702243b44cc986320c748134cc7829a5a82660c15713f908061538223040108ee09f8345047655c41c44b118dee2c421a7c383069e05143854cbf8b9631a265ed6b9015532ee0a4875c8263064c0984cb9997232ec723848f1c7d32ee249849521f932e687b8e43092e443265bc2170436408a65acf8f0a3a3dfa658c429005d2fce8cf935e80e301c41d743a9879208e431a8bf3075122de23b88b6995f00242c987012911069e0b381a68d4f056407d86a6995332a42b484fd22424df445188910e7e47649cf4ca989fa15a499483fb07ea0ff4bd2937d112247648d98161159a2cf49d48b5e994f15a4b629195258d207e11c881e8fcb192c3f24ca58c6a47c23f2c23907921f921e9c3d3245d005602580148003123c22980e309b2203c40687f1248a0004ab04ca38d6a1b2429448c78816231a650c21f006a0524a154c9d8296053c0a88ece9937008c06942bf813a028c15f4c9982920c6c9a84551ab725232220c537028a012401980e3288a15448cb87fd0b92110264bc1bd0552013c235917504d226a4a044c95a8c252ea412c53702062092649c009266d081681b90a706363c420e2c1c50409324609292ad030e06347354c8981de0212642cc851bce03847794c8581c603a46f14c8388fa196c2674c7d809a013c1b74c7b809e089c04241c18382078a63cc23928e513ae27584e701092c8636e86e116412d1610f814d168a0e3a63bcfa71f82199c7e44c758072))) (q (ReplayFast.packedGroup 6 0x56bc00182c90cc20e922dfc0db1ced0e96a0f83a3a68a14ac3649605067102de18186c9016e26ca164c6612b5e000c33081eba6820cc436481078012021eb02853080070b14187850f00060e8c2e6866518ee041c0f586671e46390c08280e102421de43b380872a0e0cac9e341eb861e392479680e1020a04843bc87672a0e1cec12c90490656436a083c3a30b9a0b143328c77000607ac0ac830f0a1e05e407985cf0cce08747918035020a04843bc87a3020e3e1c09f82c9074a08ac4fe9101000e036c756804b0aaa50021d2d0d11e46002419c87d720850b262e786670cca0e8c79181071f0e011401a81eb02f2087407985cd058a31dc0018159061e143c9a2852b22121b2422e931f0672036c16482cd04563ab422f804b0d0644044d2882503b24cfc53385cb1541041e187850f0b9e199c33283a31e4617341628c77020a04843bc87a303d605e486880f3000601343c487a1045629846608ce926aa438c88086bb2eea0e9483485bf020d1e868688f2305f61f3c82145cf83d603cc0bc83a30b9a0b143328c7700060564187850f1e5a041409087790f461fdc3d087bd221e03a488b8f91112a08ac4fe9105089a173c03b90ff041e11a43e04895a1b63cb4004833920921f5e36482572a2e301c3e0c9a120d11ef63d0830f0a1e0e8c3328f2d0b9a0b1463b810502421de43fb87a303d603cc0bc8003009a1ef488b87c10fae08aca008cc108d244142e790fe8faf436c79682fb20921f3e12b95172bd641a23e0c449049e08ac1c882fb23011ef61d18665221d1e86187850f0746199479685cd058a31dc08281210efa20b40f580f302f2000c0ac93450a561b2419c822b08be1e848879115220a3e440a5845914ad1e860f593450a1652ea22fc05108be02123c4c159268a142c09b45cd800607ac0ac83a30a1e05d40b986650f12199c10e8f231c864344070825b0ee23e1c03b8cbd089211442e6808922021e847568051208603b411580848f130c3c7248f2d01c2443c88b90db092a096c05887650eee046c3b88f908ccb15f40f5c3a303d60c3c28786648f03063479a473784560ce20f5c57503d51c0e12d80b08ccb456c332816b1e591996333816b1e4507ae1d180030a1e1984a1a8587268a14ac284850b03d6199c39b87030cc91cde9a2850b0a1e05fc1959643043a1cdc3c08f4522f2400c8028f9900ee54e406d85371cee132c7ff4781861e05aa39bcec91da23c7477082531d7e0394a9d81872b151c0e1878177012e4b24167955d0b7e1cdc0b587028e6f3ba478e8ebf1e3214dc2d48bae8e073d147ff91792006040c29b953683d70e8c2c3866103d61996ad7818483d70e8c38193450a161424295943500060c3c2878665065605fc04b82cf2aba4b240f5816b1e423b147928eed1e361164107853712aa0e2207dc07901f61d12167c04f059d1c0e07280e9200d199633083a30b0e4d1436495af06711296091811b02963e2a1d1c57307450eae06d80e11ba90e8e27384e31aea4d12099c10302650e3e0a3956d02450e260228894868b093c1c8813486833e440c68eb8859f276401781bd06710a360a5813f1e8d094e0a0814f1d8107ae8b3900d2002113c671415bac6a02d44d240adaac6565a006c185268a14ac2848780800f01245544003800e00343338003217615f40068667000e3bf4187850f1fca4b1409740038af6001c187850f0cc207ac05680031fda04bc7824003800e198400681eb015a056c1f1830f0a1e15fc00140ad81ca03847004003843a094c1468003028e052c7f340038066048c3bc87750ece1e4c0d68fe71fd211748f98003130a02b44b0428d806608747808eff1d9e327422e868924b61e4c001898512c24914056c56b0159094e6f28e011c5a1174aac41eb82b60f7c28781772b5e3fb47828fb30d0e3a6c27193ce82b707ac0c240878cce0b1472190d10e7631da003c0091212001c287808702920c3c091877d105a003433395cf04a60a340ad85772211056e2878149061e048c3be882d2b9e0874333800919de160c36086bb1c823254070815b1f050a36003817926820046364801084a7143c0a4830f02461df441695cf0012242410e85850b02372ca1a9345192a1b247c5934102f23914070815a800f143c0438149061e048c3be882d000e003433395cf04a6400c2ba915884a7143c0438149061e048c3be882d001a573c003821d0cc2094c0be828d268a3814070814919ca056c19e89931e8d0a36287821d0aae15fc70580e1029233940ad833d242a3d32129c1eb07c61d142b9900e83d700249a0833102fe1b2404b93450a62565c2ab81db2b8503eeb4f97592be1032e18180090a62242425295bd1365021e003800d0cce0c3c28780cb010e3b4c79385851e39032e10e845d0e0a47ba043c0870b02160c79140879da215fc76c4071856a5212003c00d010e47dc1ef83e30786053407281a1043a1994187850f168a1a242e587030ba61e4c3ca87972ab21e7c038817d0152032c1d8800703a5032e07d875b1262261406588cc81f724b44c088c901971c9411c889c80e305343448793248a1e5c0728b450ba61c1410e83a30786199c0b0817701962fe407d80031262261412980ad05ea01c2065cdef1bce15fc6f4408781ca003410e93410662032c022808682b7048c03b877b0ba6) (q (ReplayFast.packedGroup 6 0x244848003061e143c0ba81af036215dc9a2852b286a1b0422f8c9505920e3c3bc8767074a04c47308e8d1d1e125411041318ee61dfc06b83431f463d5c846813121110e962be8e22871f5054091814b1eb10d0e3bc87670ee6492caca8f5b2aa23e92008c00d0af600341a1801101f50d16114822f06610d0e10581a9001a0284004890900060c3c287817503ae4d14a1a86c10d920e8c64a80cb0afa31dc77c810502421de43b383408197032c6f143419d224244aca90948443564c5918e8c8197375c7108e1b1be2037406541a9802a00340798179035e075c9a2852b0d9206a20ebc577001906a605b842b2bb64fc205bc3430109005600680f302f20024041806d016e03ea006c22109861984050801503ae06141f1822102fa0274157800d2a96082c001850f065615d40d48ef886570cac06f80e71c350cae6ff80e31fb10abe036800912120b941d186c30d920c0c4d989d90a62104432282ae8443075c0be800d2a9600342b98220857f0afc73780d71bfd08860eb8185002a0284001838f0656088477c432b844a082c187850f068206a619581a88683089411785ce844b08941a080e301ba37521a0ce0301ae39da112c0df01ce03646ed41d7802a01fc03d806d010600242d78095074a08941a095970a62142c4d2834503ae0cda1a0c0150b5e0e941d193cf090e0d040bb800d0142000c187850f0aea31dc77c810502421ddc7ef90972122116ca254225802a16bc1d293cf012a0d040bb807b00da002448485e503ae0cdc11281c70c1a187430a82451e8117964d28531023232c22d7c015068205dc00685e50006143c2d745e5802a020c004807b00da0e8c05bc0b70d9257c429843b19f3e39fc0c98f4c871f15d4006434180f601b407d80b7136106a67ec8fdd1e7a032e22d8076802b032c0c2817d001a0284001850f0aaa155c0d4804b2a96005404280d501de15d477c8fdf06570c3c0a381230ef2051c84890971c463d7422d804528820ec410f9023065641da0d4c5570aaa0c3c2878573068203fc042804d0aea06a21a0c30f0a1e198417580d50aea552c11085cf0656015c1a08f4d202a40247e7813f0206116c42d434180ae051c1c7812306821de43b385cd08b60ec470a8e832b2a411a2e7c50f00ae173c7a6901520123fb409f8103043e116c3ae45cf80ae00d40a3838f0246157c1a08779043e47cc22d85cd9d5a06347c342218cc20b941478e511db237bc76381410441032e3309293001a000c28785550aae16842ba85cd02ee032a2e6c661000600342ba85570aaa1684949830f0a1e05fcaa580a68b5f15d406545a1809603ac04244a581b23ab2200cee7107a3a321d2c04b0f8100369a286c9001a0e8c07d807f0a56000c187850f0802161c1d2817d09864bfc05343a582ee0e92200c661001a4d1436495af01f50b2677b8ef31bc6125416443a3845208bc19b40fb8e6e4d02006c3a301f64d14285852b00060c3c28786610b0e003404383d502fa593c97f964b014d0e8e07d93450a160284001830f0a1e19841d1818502fa0f542f2964b027a424c77c9097014e117409181550efa4af4a7243a38a56000c2878661074605dc2f283a58b0e565c04a80ca874701e49a286c90142000c187850f0cc200349a0833913620554af784871fbe424c77c90972122117425287772895021e233808685933bd47798c851d7a260c77842bf81be03646eb40fb8cc20afc9a286c90a56061407d8343059201f421589b08687007c9f842c98a12021405d842e81f70614295808101f507ae0d781b10109028633080a107be0e8ca0f81ea81430284330941f0466550c29542bf87c65d72124c6710bde19ba050c66101421b2461383372c0a4e44295423b8b424612050c249044e01fc33080090a62581419b82fd060602840f582e523ee000c18781352c7a08ec0ba840120ee3be48288f5d21023e9c1a18195278108eeb1e8661001214c4b02833705fa0c0c124807f026a082c05082e523ee000c187840320ee3f7c77c8f5d2102063c11d42498012198460385ec8353012c053ce911fbe3be47ae80d9031a0e3a050c6610b9a11c405086c90749028633085cd08e2589433080090a625814198873b014205e40ba80a68143198400485312c0a0cdc198873b0b9a11c40d4807f044e08c432f80a081973a447ef8ef90d0e3e9a050c6bd0d860f8c00489090142032c32241a9a7221732056c4eb003605c2043c0f70159000e00180870cc2507c2e74087810e1b240018661184e4e442e74107a5361b5c7b64087810e15dc2e74087820e198416483eb07be021c1e1800323ee0024187850f0a62581419b82fd0cc24aeca6a84030b421f3c8558f150d9e086cba58ce481970c0c3d085e702fa006c124809d01960af407f8c7a810f000c2e78471058a198404382fd23ee0024298873b080a0c0415f817d0bda02540d442bf813a0afc2d782b8810f000c0048661010e0cda3e7d18517ba2a2c5b487e51679179e2f389b28e77581439d83368f4302dc2f3c06d0f42179a39dc5e30cba1cea3e0c0b7279d1ef647282c7119d1e8632e96c0820f1984001810706611e267b58fb303263a6a39dc6bd08d65b044ec840f260a1702332c58303090a360a3828c8143092405082bc8b9f000c33085cda68a14ac364846b074b309c2f642c98cc2) (ReplayFast.packedGroup 6 0x1882149d2b105260a647454d1f9a3e34a40ca81971cbd34a673681991e71347e7528f7903263eea68bcd171cea3d0c0c98f969a2f345c733818d1e65345e0c481871cad344e10c821f19b2461c80d4d11a1d23e3c0cc8eb6932f1b1c4cb48d78d92235a4fdc3df13f51e1607187849307088c4c141a787de069a083c62d020d11fe315847e8c07085c30145f987aa17e2158c09f056104ce09f813285f7086c17d4253828e094a2a8c22d0aa1343e10695d6941b012c50649278dde249a4d9c6c91365165636d8594819b1b540664d0d8db64ee24f1c61f13c50fc675b901303123f1a14bcfd51eaa06347454203852e080c1f88b6c9a0b53446824d09a0e60c6c80f4d0587ca4f3a52bc04914ad340e3678a629a0321b48434cff81b639ea67cce9706363a025a7c0e3169d33de06c80e51d1d2136426859e85630ac48b74c398dd61bb437786f1261630e2679c41b01920adc15984a299e3468c8d5839a99df38ac24a849721590aee302860d0575320eb0b84089657320c5954cc184523302674cf091e020c5c7714ce7828e3c02671cb8f0b8a2e4266ac6250c562a12660c9fd03c92cae23e9433165612d265ecac50ad62b3a658c0dd01d23a42639cc731e810eae07080e321210afe1d582be928325047f949d993b20ce264ec4af2812133a648ce99031a3da2644cf5d031e4202642c0d901be377a2e6c5cd20111436209850c98ef04fc0a48f6a98af11f4ae944018802425a1d5c0e507553116321828891973e447ae86671f0d100682885a921150e9620083a48f03232c62281890f01311673481871cb1301627f891e91a323447e34bc5978a3e7c7a681951ff12fe67118e490cce390a5e2cbc51f76063c79c4bc583164c0a52cca591df12ebe264932a94b33cb43338f2294a706247524a51980a52fc5d34a4f843647d22d7ce730b5e06240c38e54925b425477c851d210d122e4e78a590916293a1d8c3b1125a39b40c68f38939f0e2c528838b0ad2294a3b2d03f0eca3c7a496c189030e397a465cf451cee064c7cc413182623e9a246c92d1922232c95643e1891a0f844e7907e97033d240cc8e7a968b3efc0c38f84955311f431f84b095472bac5788ae90d3e2bf2550c03524b52a5604b80be94c301148fa4a57808a3e02511c6070c2e12aa4fec335188a0cc24e7c29b2099264e4ec833493171bc43778bae93070a941744931810624c24b6c06f00d6156249dc07d00f21562498c07f0ab124b66488f368f431e8488549098462005244ecf491fea06547cd448d891a0f820e2c22303891c3e305934e84fb1814b94426d84da09f2386c70d0d2e1c3a412c8251515225631286d1294a52b242dc89f158d20f61fa9270904b29dc0e88a7a802f005cab181708fff0f2c53e47e595d21f5e1e58a7684df09fc13747cf8c165afa3e0c14723e91e8622b845121d91d9618d90b68e7705f413c817e89535d342548c568e6f051c54a46718092011c0218e868bcf00942f3432b865619c22dfc5bf178a2f22341c047008a3cea195c0e5065519c619580e901c2380a337c0272d1514be226852e855f0abc10b821f2089199635889088c8b1ad43ff45e7805205c22f2c50b2e39173e14a8a228b7f172c5c045af9cca063479844a581ce116c92d42c9808a0b22200c0e508010e961d2840088c303944e743d3863633921d2c0e90b7d0e3e05c8084868756f40174341804e111a17dc217043e4082164c049008e3d42157d02b043242fa110c79f03a5075e74a818f1ca506a697f8fa682b73f7c748818d1eb904c67ef81871eb9028e051817081a3262c7528ff9031a3de2065c0e301ae3ab205bc0e70949029e2298426814b390c2308eac8143547405580891d4d00560258c88801b558c05f4003802a15ec00a80a1001a0f7c1288003061e143c05b93450a56029c3648509030603ec19c93410ee207640ac81b108be034405280cb059220741a1838f085e1de4037876728222692052c00d07be02dc9a286c90672076406880fb0a5600549a081590cc2029c0d8845f030650d400482e9267e0f4c05295d281a3012c34189a4816f15dc00ac00d07be061400a80a7816a02f41ef93450a56142428582cf085e01bc0ad4015801a0f7c0bf8185002a012c46e85570aaa16840ed82fb2c95005600683df030a02e405e817f00060c3c28785752a9602dc00a8275014d02de00683df00060c3c2878345014d0056004833906621b240ae80118a62301cae08084801b0044261800d002203b402580a100122424001850f0cc203440eb93450a5650d4360850b016e0fac0d78015192a132471181a9010a10ac3228131299225ccb254131861e3be41c787790ece04c471141a98a1e0c3c00180a11df20e3c3bc8767268a1b2407d8175026304c463b40b78afa003200ac1d7268a1b24295800d002203b40bc93cf002a10ac05b4131a12255dc84a40d1801a0044076866105ca0bac1a283e301a20aba008c00d0af6198400680112d8606a40508003061e143c098818304421dc406583a5071e1de43b3857d06810e961a18ef51de63bdc7258459092a5adcaca40cb9bc6388470d8e1d01960e3c22d814b0baa48fa110c1a90262060c330800d00225b0c001850f0cca1dc477c82211c450d0e06b80e31d1908861a087650eee50547ae41318cc2003400896c30352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x352c6628d27190226ac5388d5e9b93145c6e443898a2e0e22666cccd01913b360648d270b363642763d3d103093b165288dd09d871ef44bb4ccd8a2e14746664ec18b2e4fb24d7c0c9132a26bc21189d09d7f1b1c19c86190c0e0a149ea4ebd926624041e389868c2f165ca2483df146912ae064841b0c2e181c2558a509d7729fc8978b5c9d4b08b41994d21842a083c6904b098cbe2c22564c275294521f65688ac3158a21f45644e9d8b52274a74cd45b285e50ea6c1cd832f111a462648657098656cc348467d96de0dba33ac6750cf93a3e31d943d23161a4a70fc9a50a592aee31a8aba99a7387c6694ded9bda06440c58e6c9ca73b1c0c68e50946328bc524837f1461358e6b18e531ce2064c79f4e538312061c7294c9199223faa2d7c48d0b5e123c3c0493f927e3f826edc6930caa17a26d7d34308d614aa361cddb0d8636bc7f34e6f8436085481246658cca39ba746ce8d028e053c7924e8da01a052c76b40078426001a31fc63f2d193a1e5a391849ce739cc57742d188b20b42740cbdd15fe0dfc59f4e1d990a387470547ad8f5a1efa73ecf2b21820c6c8234e218c1a4a22103c6910d2619541034e07843e08648124de58b661d3a673cde5029a339a6f2cfe902923b52279ce0709e62a12146c03500663792140c0350eb5036e06d80e91d39094e129828c84e309c4140862099ff380c22d911099ef33dc67f428d851a38840a28eba88af3a0473e910708ae43ca593cb2712f1309633384e084cf099c2d98c249d0b1364740c4591d01376e0a78dda9d03114c22d90f89cfb115422e90f49cef57bc4c181c69ceb011c0218e849993332476e83171df5396e72d8a8e84fb4ccc13e4b2f96d20dfc5974e73972a0dfc598470f88b216da13ec2410c8209f438786209cdf128c2954e69839a18c41324c7d80da01ac1cf8c7c9c97392c5f04e678e26194c11b91c089b7113426d4deb863637aa732d3f517792136312884c8acb13fc2b24e6197265d1c5ca4e5b94ee0fe45334e59858e2b02418c4ff10610b9e173868a9caf163432883509cab2ef45dc9467177d393e01684469a8b2bd459b837f177d2d1e37b8b468dff1bfc28944458e025b24aad84451a89392e56783f9167d3926278863b096139163198a7c968f1be45a34c598c963162721cacb10b7216c5664e418c721d0c39748958b96225269bc58d1a6d316637b92d2866f0bf419b44a98952316234fcb890d3e2cc2221c5df08852d1e3768b469c7f1bb49dd41fb8cba07ec2e0431390921b5431285cb06261802280c58f0a02493a394c75311361ca271ec6db104538ee2e5938e8beb0bc42fa46c58d721b12718d29b244e1c92221c4432d9138b636794b5276135c61239750908335c434845dd88b6177442084e09c57196416c96469c53092c18581c69a27182c309868a897312e4bc442fb85f6344c816821520e93886129828d1da5255e01a933912ad387e108821b20a1387664280d71cfd386e0df892a9c33086c06d8cba84cf11941338c7a9a2708746894d759fd23b5418d8fca987735d48e845638b7e2f1c2b18bd68d8b1ac436386c51875385e11581dc9c2b3c7c85b8319219d38465da8b5f078e2bca6cecd9d174d383650f8a4b079628ba4c9c9370cde264a6f4cde91ce126864d081169c1318e439a4d358c7634d2702c46b18f5380e22e8459221537fe86c9681212937e617e83349beb0fd45ad42998532101a6f8c60d0c2a1a3a6f6cf9f1cfe065c7fc4de99f26065c7f14de7899a03bc33f8bae946f28bc52583c7146d35964528849114e212c2e589250d925db25c0c5cb12492cae6b28b812dc912b62568b2a9bc710d421980832a79378628e8f269bbb568c0cd4cc184ea33026edc14502a23cfa361c14d02823d9235bd1131f1e14dc88143738d6e1b0c1b94dd7829e05047c44dd581be03646ee4dcb820657fa6dcc6bb0a5136ce00494889b6303dc54a4daf82863d1a6d6c6d90dae1b6c5854d2d831a3a5a51cc6351a5903fe05c80fe848b494c1228a3895771b3c9c9424587fa2aea0fac24503e90af630682bc9b571bb4a3687089b531b443844da7a91a462c34745658c965d142b24da58b161c5c178966f225936865cc8a8f17525cac5804c0d8e2e30326ceca7f07922d72135c4e52b6e5b9c30a826b2c8d1db6085876c96a303dc5a84d9b95ea0f2c5414d8b8b1618948a54d878c7a472a6c1c60b0c261a426a7c65709ca353c9554d7fa30a2d8459b8355177d35de10e8215041e405a6b9ce51052a3bba6b8c6551ae129c618d825914e135c66ac97ae990f032424b848f190d2466307860712321a2a2a5c54b174535a60ae92008687179c337810f068526ce31d84811365358e7978e63031a3e4a3aac6350ea911b6238846d0d1d1d5611c8754913b358c44e4d659aca063c0c68ea29acb3dd40c88e5a9ac7358c0c781871f71358e79b818b1ee91e8615794d319b114be29787a09ab311c4236869283eb07d415e4d578192115c2258db69aa72d9c0e88b3a9aa32e8c5e384231725353ead984ce9a9b228c39f4d47a42644da6a2c1fd005d34fe881946920d50b7616d82dd010934f616f82e1010934ee1fa8b6a9a6f1c4c37a92f1240d34d6a19868e9a6718ecb834d2fa40e2eea696c62d150934ae425912c9a531cecb4d42a18c4e479a14cc2a1055a) (ReplayFast.packedGroup 6 0x1cf445191330ea20ea4b0f8a688c1b138c306968d290602ec4da8912828b051408188890a32500a34bc6cf296d105620a8b608d1b1a5c3464beb8c6a3912130c26116d92fa63e586f297cf1ad41b8495f9732257c5e64be5801254025e8d4b106692ebe71f8ac497072e345418af508422ee22a4c5491add0cce0ec833296a30fcc56244a59ace1294683493787aa24da5a0c3fd15892c3e1fa93a48de71bcc9ce4b0396062172586c3fd157d2c0e3a988a92f412b5e32596108d3f2d6c34f8b9495634e1c11b8398953f2b2c9178b3a94eb04b459f4691ae0221aa02dc05b0d2119d602d867494e3016cb69427180b609c21b2c05b06c90a6602d829894bf016c6f3426b80b609aa52dc05b1a9d28d602d8b509447016c6c34a0d80b636ca1a1c05b0685282602d956e940f016c6394a0380b62eba137c05b04dd09b602d826c9403016c64a49f980b6325a3d9c05b0f65128e02d84a28fb7016c3ed497380b625ca4fac05b2f2d09a602d82689383016ca0649b980b6520208ac05b022926de02d89f4935f016c8d449ab80b647924cbc05b2b79264602d94309233016cb1048ef80b656da04cc05b0131131602d84c486af016c1ab48df80b64f9246bc05b1e81219e02d91888c43016c31046cb80b61b2a429c3f71681211e31a8e66905303a4b2c481f881610fa3f8d74317551f8602d86570c1a187c3f046158c1a185434543ed8cb20fb214ec29d15891f8634884ce8e6f0feca6246ef83223d82372cbdd167e07445b546178c2e28f2363c63d04820a4234bc73d27064e9434b468d8d1a1cf2362c6db0dae2bda35fc6db0dae2c0a167c2cf2c691ae6a138b648d630fec59f46978dee2b5a346c6ed0dee296a324c6ed0e11186637693c88c2f29242a18a3e8c1f0adc203460787f62ac22d5c3f516b9109622984248b2f0fa46f6459388b630922c4c6df1b4916162688cfe8a9318f44cb44a98d76235a220c56b234a219c34b84770d424aa42ae434f8de60d3a21dc44d08810e26019854885231c6c46f411f8c6a207a064c2171931016e02d80c90c1e181c1488389023e0e2435f86c5087612a4666829100b603242c285aa8953170c35f86c500b606bc14886c70b26165caa0817909523334baa93d1121648046918b0d1616171c587443b8d7e1b141c48291019216246e385170876323424b8b8888771afc362805b2a8210ea2c4c6bf0d8a0e2414885930d62178c7208a508b0b125c6438585191d10ee1488a510711109624980e32af2491c270438980b615f46e8429180b6032420d8a230b0a160427889aa823f160c2c0811f0d16320430b411f8b26178c02d85830b0211c448c405b8c32047c2b9829100a2013406486bf0d621b14324805b09e210ec4d78829071215b42118e4114010e2600e801b137227042e389b680b7192435f86c505220144027804d0192106c35c860f084a27e42c48a9f00b629d450185171a82305a02dcd5700b6032401c8dc719da0e246db464985220144027804d0b2637346a18db50d1a3a7230ccd95023d10ee028804d05221afc36289af1052013c2c989a7133e16ac2a18d40884b1afc3628a08823f047cb478579023e5a3c2ba80c90836288c08f85930d6239042f186bf0d8a28d42128dc71b82145c2478b88884b1afc36280c90836288c53a87e10a2e10ea08fc4250ae6047a30bc7e12e7d047e21294f10c32185c064841b144610943078607023e347468a848f0fc215d4345411f823e186430b80c9084a15d4372850f1902183c303868b0192106ca7d8a230b26374c6e18ce30c911b9630c860f0c0e10942ba868b0c2e032420d8a2309525cfa324c0c90b26123c2558bff1806203ca9287f1287236da30cc4250c1e164c2f1860714be561a30bc4250aea3742212ca710af210922d5c593170512ae24784e08877123c6dd4425884a1afc36284aa884b10942748dc50192109420d860f0c0e288c21d940b010211943478d19023e0324667851b0c2e132c6558b2525fe33aa21dc0c91b6a102c6de841b1446371422a8a71084a19843078607199e146c2d5868f0876185c50686e51956332c6454617999e346467d8d290d0e32aa2d5cdc50192333c28d8db5009236f468c814f08aa00e42c995151aaa10ec2d58a07141a1b9430c918d0c2e34848ce45ab999e346408f817f19f6185c39b82151a6110ee6e280c90a361154675868d08751096538857917a2164c2f186bf0d8a032420d8a2329f6109421b84a91a3a371c6e0811f0a2e123c5f68be517ce2fa44c88beb0d9e1bbc32485ab10a6215c423888b2c76331cb5744258192106c5118bd10b26178c35f86c5084a12a62c984a914ea23bc2b6856917ed1096064841b29f634746e38dc11b6e047c28b848f081610943f9880d1d092f462c985e31b9a164c2b14a718b0e26ac27886bf0d8a3b1251ac5930bc61afc36280c91b8a3734667851b14e926ae35f86c5019237446e489aa941301340288291135e20a44fc8a0311de27fa4fcc29100a201342c989d713f22824a928828935729d4b9f46198c32181c14486c70b2e26ac19a81e327aa29c24d5c6190c0e0a243078a350d1e3b0475f89aa946b1b1c2cb8a350672538a53ac59317a230624d5ca750192106c2c989ab1d9a36446718bfe9833164c60c4c81891e370a538c6c7066a548453a80c90836)) (q (ReplayFast.packedGroup 6 0x1164a9b85372116132c7488cb12aa1077677c90950af6424455a8e91154204fc08181dc956b2a842bd909102e6388c1d58ef9027e040c265908b089a425424a84d92d9a0472550cef9212a255e28c892d8aee424a0eec1dd0717501caca41dd82e6388a0add0951fbe04c40ad8573212612f48458ef90a6e05120adc5871fbe0504098909521224b943c887930efe49143ba815b1f4e077474895951c4605dc77c907d0206046ca739519061e0c7419e9077204605741ca41dd8bd204c40a0909525ca1e5c40880e70992136424384951c46543c9e78ef926ea0e2cab3415b9fbe04c40a090952122356c0b087631c46056c0ee8e912a1a4f3c264827102fd0776073813102824b943c8924b2aa1056e7ef813102824244972879710221e4492580e7090e1364aa885e91d2104c60d081dd02b6130c84885e915722aa484a8131035a388c3cb849510221362159c02d283501c61ad8070826307747ae81a102b632240988d5b01d65434a8784c909960ad415990951df2422c828892d041a408c1378a95090e128c680492d83ba3d740d0815b1df2040c84a8957098642442f48ab9008a2aa4aff96570a1e146449684872daa424a4abc0351df117a622684cb211509b607380d92122130c74841dd8bd2424426181dd212617a48488a0d04da04dc0aa8ef90276015c74880d9032242041b48cd312ad283622784bd2115255e01a8aa924b517a6136813702aa04ec0ee90931552116450680270bd2015c748819121020da466989568bd3424c22c815520ee01e403f80811552034c265908b223201244ab821f0bd2425a506c26d026e01e409d804d141a42040c581911f4e3a4404e95e125da5c140174a0d83ba424c22c826d026e055409d8aa906d24144669804712af039c5508ef884db07740d0810f1f4e062474884c30b0d07765548d5b02ae2ad455b908120ee552ca2e934b2a6a3e9c014810106d60da450681891df241446698e91008e2ae401a8d5b099a130c26584c92122422c22688e31976255c3bc850f20fa5514811826d1262077255cc0e70986424255bcab527c6420255ac18b155f552c7d34aa9828e3be2536ca6d182615b46244a6d8ad6307225dd50f097624649e748c784662672052ceb71d4e3ab422988c68143032c05280cb014126be6968f66855b0ab44d74871885612d2156c61307b229b4a66931923ba0ab41ec824110e208a407e867905d12a4e186816d25cd29b612083d9017a4fca535d28315f929a645388a510c22124334917d0e0d13de27b9418945b12341da95a692bf2ea44af8bc2945715b49614a29878205d4a4d4a258c6636b439549c7935a271c4f88813140928764b5896312a6204c4a5497581ea2b223b1c4950ec522ae92587a91526031a3dac471010a08cc6b5479ba5ce44948934761a5ee2a12357c16709fa4e22355cb8b0d5e1e6c31c87430e62382457783c307ba2d6c3b086aa8f372e4c3578b8b172a150c3cd46af97125d6453e86af172a580c5c987b52db22fc451d8b8f161a51ba3dacb892c062e4c0018aef172a5d6453e8b5b2d761d866fa8a3a8d5f2e2c37b8b9516621abc5c485430ec22e4c3cdd2cf171d1d865ca8b3103a22d6c360c3dd2ef51abe5ca81d116b60f743719759223629f43118639171e2e4c7308d652c2a2bba222d6c900a211122fccc83077916b6376841f970223ca206c13b02222f421f5c3f5078e103446c8891114644aa199c30106650ebe33b8620871f34f431e824107b258b4144822d071d0cbe31a872482d315d40b442358e02556a0b4c6e30e660f74a6893352c06143c0b4823516b62d845b18b6916be024c5b642358a1e580c371933529a21ccc1ee81690e5e188c1f58717046a2f7c5458afd172a2ecc5df8bc90c9608e417884770dee13fc2c585ac846b143cb0186e3266a534439983dd02d20fac11a8af316022bbc57a809315ed08d628796030dc64cd4a68873307ba05a41e1823517722f34376864b25b2290a11ac50f2c061b8c99a94d10e660f740b4823514fa2a0c5478093150108d628796030dc64cd4a68873307ba05a42e582f10e5e0f0c71d8cbf047252543cd884507d2227c1629143065e0ebc68281610aee05f20b4c72f0c461ccc1e18bd716f22e4c5b395f515122ef45d8897505e21b5438b858b0472073427f86f10b1230343af841f0f6a1f7c3e392b3046a0ebc1908327043605a465d45ad8dbe1d821d4c6050e5a16b419c43159962038ca878e22837306e4a688acf03725e8c1d441b9944a1abc3a08429083647fc23e8e492c06195c31d81b904a22acc5638acf0e3623bc04c824b005e17e4556831522611abe8f18acf0372598c20d9211156e2af455a888d15710ea6512863515a22b1c5658ac30c961bdc36b86950796000c55643a7a262499471d42458d5e1b0429641b983720e9c1d4824507520e9c12883a109c62aa4b0083c305ca101c4558a2d15c25354101816702ee3e82455ca21226a2b12122c3a115be28ac5728ae702ce091450e83ad11562b6250ec3c500062aba1d4c1b92c062b3a1d3c1b92c3e29a450e8a6d14d657dc89a41b9875206e41d38a25ac3e299a1d3c717079244d45148a250b161b5c94d84ff0dee22443af911d10f60e9c34641b9874228b457181672c3e29b410181b8944f059c45543a995c2289c56a86f707ea) (q (ReplayFast.packedGroup 6 0x1d443278051003e012cbc48bd713d2268c367959d224213fcb0f8d37078626ec46d82ed22624fc448841658b7a263c90388a3237e229437a87130b1a15f4028804b0cb619ac4d189a72f121b3c30f8999115e0104025804d09fe531c0b085ff02ca059c0b187810872135c407893526f61d2c17992e3120919ae028804b23fe587c62b88db108e23c232dc8bf23fe22ea2f6c04b009a32422e0d1ff13e217b44f045bd8b8216f22f6d283135917063a1857500a2013c2f697570caa170c2e086ad0d76008403791ff085e14a450e45ed9416283c8ff86cf13ca274c940899e8b7b0144027806d00de25c432d85ed0b791916bac801f004201bc1f1825d0c8a4fc22ffc0510096013468b45fd8dda529c47945e985ca535400245b390921c322d4c0f7017d15960018b5c8a9f2bcc59a837f176512863298bf48897239c365440195e62bfc9ea961f14d62a421cac7190e8223bc27289b50fc10c5627e847710350aee933856b0e5109c62ab852a84db05340728c3c84bb580421741dd97922bdc1bf8b388353086c10f866a82b73fe45298fba81970f74ad440b788ee1592052c10f26750286abe8586802f1ab46dc400d9ca2029400b800d1d42013405083b101a20ed449940a580a23aa40068ea102ea39b40268e5f1ca23adc2bd85771d5a3acc22685372a7102860268e5f03523a6c035806d01420cf49e0830f073d02860d48e9b00d601b41ce4017874201ac034806d00de005c45c8e6d02ce258a006c0511d52013472f806b00d20084036806f016e39fc0508e5101960c3c08d87790fee056c00683c9119e02f44b5842f129628ac052894e801b02dc73f80a11ca2013472f80cb061e046c3bd87eb1d6e05cc0288ea900d601a4036806f079a0944006848710da3a9c043893325c635c41238e211d8600120adc0cb0f8a261a052c0a50b0214aa065ce51009e3a2c0268e5f019629540ee40cb9ca206a474d801f04a2385c741831d120102866ef81a91d360144754804f1d16013472f806b003e39440ad8e830142032ca0d8eb90b520e54b5289708197013472f804f1d1639440ad8e83003e0084036806f19660c3c08d87790ece077c218842f04a2000c24380b101960384250800504d219e44bb41f18cc25b0a050c04d1cbe013c7458ddf02b63a0c05b8e7f003e01b40f8830f014209440ef41f1809a397c0278e8b02b60772050c0511d523a9c225804d1cbe04fc6ef81a902361dcc3bc877d0ffa1d9c3fb882d0142160475985370a363a642a7881f0bfe17f20adc25d14a902de05b815b03bb3e54741415b809a397c0a080511d52013c745806b00da00dc10681dd1d4e07c47288a5502b609443bc808711c63ab20f8c04f1d16013472f8ddf04ba295472841dd809e3a2c106804d1cbe05040288ea900ae112c0ee8ddf190a09748c884971d6d0776728804f1d16013472f80511d5201ac034806d00de2954128800d090e07c205bc0511d52013c745804d1cbe01ac034806d00de39440ee8c8501ca02dc00282711d062954128808704da0032138c0511d52013472f806b003601b413a8cdb010e09b62438ea703e321b475b41dd861e013472f8e5102361de43ba8035028206841e180511d52013c745801f00ae001c75c81dd1d0607c43ab820f1d8e00120f8c0511d5201ac036844b089a113c7538ead28263aca0eec30f009a397c728811b0ef21e8c01a814100a23aa40278e8b00d601b402b820d2c0e238c8f98ddf1d5a112cae18ea68353256c0268e5f00a23aa429b8eb30ae6013472f80511d5214dc759804f1d16084402b8ead089a25b428785771ca239fc08180b72bfd056e18e811a8263011c96f410b88ca37942d98e4e80bb0a745e14005800a0174849814b1df10176002857715523f7a002c10b1eba00148498aaf000a424c2b9805d1fbe04c484a909125ca1e4492587631c46039c0b08d5b1dbe3a4426485e92a1a49b40bf848704e24f3a02ec92d000b3be484a810b1eba1464002815500ba3f7c098826d230604140d4405d82163d740028155212a146401a8d5b0af61ecc848845903ba3e9c9f381050ee61dd43d493e3297604e4014833d06c24144023805d0eba45b410690971256408a02ed0511ab6017418a8cb1051e0aec265893d03e21f6c8118e1b0801001684a851920ee056c9f38fa7000a048c18c817520f9077608587711eb900160ad9077212a146401a85411fbe161c098960904da2834091800503ba47d4253c795070a4a420adc7750f26056c7ef826d03b9056e83b815b1c46425428c877d105a573c84b87790f46042c7ae815301e6255c433846f13ce31ec105822d20a2408c023831b2a5e4f4c8438251094e57c2433c95702163d740a99077212a14643be882d2b9e425c3bc8811006a356c84884590ee252ec09c8fa700562a8402b91f319a632dc1b488e706da219a550d0950996422c26c8cdd090e52348434957a0ee056c71180f302163d740a990950a321df441695cf212e1dcc3d487711f4e15ec8488cb10996543c84594bb027205e41478cdd00520cf46fc908728363814811893d20a1056e3ba879302b62a8406f8956954307744abc57b1fbd077609881a482b71de43b38541212a042c7ae90910b0e12540a98b230351042e0ad8ef9212a255c0ee8fa7027e042c2bd9091023a1dcc92585772126) (ReplayFast.packedGroup 6 0xf9497b86b50d5a5b641cb86412eb2152cb758277055a090454986610e32197c9ba80412cce1aac09d8b470c5215f42ba84c9098e07ec2f1847302be09f4162856319e1057e05c8e7702be07d400e4277a30a17b41208a930a9619841f286412dba5b64182863f09ce0724b15828b27564bdc05c92010d5a39dc09b827689cf5d642f685c102c20ab44af447389ce15d4239466b8d5a111c04094e90c8b04dc1ba463f8c7e17b41208a930c821c64b1c804c8c7f17b42e0816f04822a4c2a586610c821c6402693c32f3611122f6c5ed178617b4bac8ba90c7e17b45ef463f8bda152c31f8b6d179a59840b38a4c8c7f17b45cc80bd0c7d17b62f68b690bda29242f68afd05e2152c325975907ea2efc5d286af1a9917b62a597590bda2e743228b5d12a225345788515ae8e1b442e586250dda229c452884b10c2212460694770b3e5e1c1cd94ad1b5213fc22a81cb0a2919162f69759173d17b62a585ed0c8a2d841788bb90e26162c2e596d71755196e16291da8c8b2bd42f6c54b09fa17b45758a2f15ee17fe42a970c8bdb1bb42a5864b23765c54b0f8b8e8a9717b45eb97592b42455c37685ff16762e8c5de854b148e0a4c1fd861bae262e4a2ffc33d0bda0f945eb97592b42455c37692f70d9a508c3208ba3177a291c57d84fd0c362e4c05e82ad0bfe2d9c56582f1123d186e27e8a47178e2f5c37697350ace4c1c54f970d16e517fe11e9377051608a40f085e7030517b61f2977a8bd7080c9348a4c896f12dc31045c585fa0024504836306691706b6c879a87230e440ed8be28b7b2ccc5ae81d1174915263558b988a0703c450340758caa13d403a429385260ab2276c2e5000913ae88e9746801b00343da438f801a0e3a26ec00d0a91136e00686c6898300343534491801a387a245c00d13250d0e006834285bb003416e4489801a26ca241c00d1a7910e6006964c881700344ec41eb801a07aa1fcc00d18290fce00684ea852300341484315801a2992175c00d11b90b060069400857300344764293801a27ea12ec00d0a05090e0068fee841b00344db41b5801a13b2056c00d13d5024600689e2810b00344ea406f801a5522036c00d139901ae006824280d300344e1404f801a47ea026c00d1379012e006887e80830034241402f801a26a2010c00d1349007e006802e803b0034042401b876e0ecc0c0400d92b6003400e801f0af215ec2b984e30036012c02683b10916010200dc01d003e006cad085a902f900360488021131e00341d0898712ee189c32581b500063af4434895a801b00844c7806b00d2013c025806d0e8a261c4bf89770d9e189c376864b00060e7c480800d05d60834002930d0f7a0fa415c400d931e192c499801d003e13449739127060a0fa449188f306fe229cb3a804b001a013c0268fb31ed6416c04781930159008600e8169004224cc32296032eb200740b48021052631f41f4898f12fe240446796bb12ed0086371802100de0f74ad4825d19450a4e4c7892312660d544bf40ad8eda554a00ec01f0af615e400e8987131e25fc37686cf012225dc32586272e8e29a42e5896a803b007c035801d00da15e42bd80ad00d20f74ad096ed1361092637b9702841b0f2c4674165a0be0d1c850409189d2007a028c62f06290106028804d0d6d007e00f804112ee02444c3898f02ca587c4b1844112950246025806900a2013c03695a1012106d636c86db12a6000c480416580d20144027804b00da0246175800516121ef2020c01f04920104048816500d601a4028804b009a01b40379789098206d44f888c50ad634420dac439117105968ff894a8123092400f8f1501220c3c124801f21c6014486f844d0096003406e804d1ef2198408d87791022137a048c249003e438c3308f952072013c832820d006e014486f804b001a01347bc8f1501ba04fc8cb40418492198400f8051009e0104010804b009a01bc0068987058218e43988f95086213740b28f7921c6419486f8f152072437406e844d020604fc0da820d08161d74033875709b61d24401848908461244048843d0c3628120b2c051009605944c38069009e012c036898f11ca0a4c1fc83f3000a248c49996dd05c510e61fe88e485e708dc72b42498492007c17985c1142d0bce02580510972170c8ff89870582271a124c01f009600341f4806b00d20144026806d0cae5e2461084750c3e09241798a1313de4e9445191bf11862774a6381610326059c4a192e32bca0e7c7408f6a85e70fa48ff865705e647fc1f493a5129646944b142f393da269c8d292070e7a1bac60b42498096014425c85c323fe0b0450e416589825e2200fc165003e25dc3a1898682cb01b42de85a5131e01bc33085eb003e481c453884b114a1bd4389857d00d60144025888102ca27b44ed88c1142613fca108afd073e27fc31285c50c021b7cb9985ec82cb01b42de85a5131e01bc33085eb003e481c4528849114e218442b864f0afa15d444396b10b920bcc63282490be618a431289d1089a01348d3816501ba1364406883b0ae24bec8088f8d031a22f2179c051009e012c1628b0912b6469c0b2829511ea23a4bac87bc82cb012c0268e5d0a6e3ac200fc71d2eba16f44c79207003e275c4e591ff234a265200fc5bd131e193c00f878712c5007e2de898f02ca17cc23a92071146)))) (q (q (ReplayFast.packedGroup 6 0x89c23789e71a16037c06c8c7f193e0a9ca87422180b23624227804900c20d846ae805518e216442c580a71afa27e4692803719861d5c18d8220814f01646c4844f009201542c7858b0072019c3fd84270a36330a030c3611aba31c422582170436044c6928d49037a0aa48ba841704d101660ab805900c2029c69c83611aba087cabd8d8e814f018402c821104263574abe8d8e80c30184aa5817e80c30cf42c8858d00c234e40f787ab0eea016466181570ee233d46c683630a3a55fc6be406180b201846be846902ae1562030c061198614746c6406186c235746fc83d319850166661833d18e216442c6850f00b2342c03085270a4a27046ae8df90896339418d8d250afe07bc1608d392efa363a030c0591a16143c661833d0b2216346be806105720d8469c80a703de1eac3ba96090202517215ccd7d0572018402c8d0b0a1e330c19e85910b1a357422583d31a7207bc2bfc7ab0eea026caa58cf487a70cf48c383d31a49112e6388211042e34e4692836706da112a15cc11328b9029e1078d691a9101862878cc3067a01542c8858f0b1a162c1878df906c234e409187730ef21ea43fb81ef00ca109a02cc15718e217142878cc3067a015463885910b16029c6c782b91a9215fc3fd80591afa149c2928061138234947378d5d0636074cbd591628aff143c2bf8cc2814f029c2878cc3058235f402c87fb0aff1df41b1877119e90d8e02a940485830cf463885910b1a149c29289c11aba087c0f78d3906ce0db436540a78a1e330c02a87ab0eea1dc4031d40519e9018623482b92836524c116802d037e0b04622948c80b3163c2c580a700b1015602a8d0b028e330a02accc3027e337c0a58d8900aa4d2a02cc5811b09015602a8d890296330a02ac05519be04fc6614055867a016402a80610b22163c2c68063193e52ec080810f19ea330c04781490e9235743d5836103de34e2031c0ed2976018c030813d0b22163c2c6802b19360a3c66181491aba0d841b18d3903da1ec4401843d1b02118c46389a08adf0a9cae645239bd2062c0c88e6285af0b5cadf86888a3f1cbc3208a84893337ec6ef818d1c1511e62e581cd1099047e1fa811e839718f42ab85550afe120c34741b7836e2ea40e7863b0396520c20d8479072b1d0c1ca447990f22c045f08323151d0b9e27286570c760b9c955442389e2376c3e641cf88f2073c21181b716da1d1415685e888f3073c5808bdb0c4a00f47218bdf29aa594c54741cf839e11e4b6c918488f3108c5b641cf88462db438d81b713222c045d48b2108f2147c42881cf17c2172c2b4932511622a720e7caab18de073c24c451f89fa162c38a851f155631bc5ab81cd07960bbc94e94b31885147e27e858b0e2a172c4418a7916b212662b488b088f313f42c58715154e31b45eb856926ae22c42e3889718c6241c4288b5288472c045ed82f103962a3c5ef83c5047238ec422914326e229320e5d61f036f2ea4046cda1011a2a4c1ec8241007a2e642b3847709fa15bc2e181b7230a0c14973816102de59cc41a81cb259618f42228c5f18d9073ea928c66811b02345b641cb88461b7c41a88330ea6212c40c889b275e148c18e8a24815711e423d8746811b36842b781b70dbe16dc2cc85ed112202345f7803d18162fec1e3872a811b17b44488817100a15bc2db859b036e072c2cc803705e2368412886df08ee17045d484fd0ace4e9c4b381cf0a3e1264071831d08ba18bc3ab92452a0e02ac04692188c5f00f450d45ed97522e648ec885c8bc71d34a8845c18ad60f1c51245b797325c445d4456f9752204c5cc4255902a137a0dbc1b7160d073e27e85670846259c0a5851e836f18bc5898567084611dc48b891b0b162174409921f2e2220d441987530b86086422e88071032226c24c93a712ce1344071814b0eae1e7c0db83510cc6191c59481cf0ade2cb20e7d1570c721a2a0dbc1b704aa073a2a5c41b22590b1e16386c117450b1e01e82c7173d139e97f836e858f0b1c5d444d38cc20b940028e5914fd11ce23e8972858f18945d286ed0da2172c163839b10de20fc2cf847315e2073453f447387ae0bfc61742c7974a1bb4312894d12a229fc16582c7059a227c2398af107ae0bfcb1f8b812e8111ce2e586d10dda192c0e6938f12062254426884502a2116488e97430b6d0f960e68903109a22540a883852ee109f636986d50da22c2a13bc24d02de0ef211fd73907ea351a0fdc51116b907d636d86cf15fa000c5eb415f94920fd45b4406b847e59ea026c027004602d4035403d8c8250842a585ed152619841f2864102be07d405c92f72b5a1ab435a8d6f007a07ecb15403d809a17b40af83e525ee1ad46b7917303ea02e497682ad02e656b41f486cd2eb2152cad08277152607244ba918704fa15d433886610bc616fc74686ab0c5211cc26a84d32f42229c452884b10c221242cf839b09ce1bb43848cd71c86259492d803c89cf30c46238c59183511ce3259787109a21ac88e88f3238a315213ed1870d6a1ab413e952b137e01fc322427d8d6a00b4335404d8bda057c1f292f70d6a35bc35695ad0c8207d405c82411526152c330871903f646e48c38235009a5e6c9e141fba756260c900864483eb057c2f682410a9619841f286410e3209f41459429275608a400e80f90309057e2f695ad07d2) (q (ReplayFast.packedGroup 6 0x546cc87b30012054c109956521b5044e3b880148223005407684c91b321ecc00487711f6e52ec9e2802919363c3419e8361051e197c82f857721b2060c86a93e70ee61ea449e903504de385a07ed0cb2dea1da200acff30136005486680fd25923edc08984cb1d421dac0a38f0c81fb005486684cb002a433408890d501ee3fcc04d805701f904467f990a1029a0054866809b2a963edc08881a50f22492c2658edf1d410446aa58fb71fe60624084c4cb1d4100567f98d99009204bc0ab954b1f6e3c3401a8015214206ac0c4818b28ba4d2ca9a8ea1218e00a40118111067a0dac3658947000a09b40848451253224ac86d41ab802a4284097954b1f6e3c347f98147006a055c024809b0356069494c87910f2a492c650857321b64344238822d089a582c00e8a4f1d4203bc83e4015825e552c7db8f0d020a3fcc0a3803502ae026c08981a523061e443cb850f249615ccabe90d121b6582c4718007043a3a84105905f20fa00541538361142904be86a844f1fe6053c024809b1e1a03f49648fb7022606943c9877502574f9c86c411383164f8c86340fd9e1a00d47f990d5029e03f4b7a925b00ff428410b807e81fb3fcc01a814f24b642847f9814f035a129c097407f80fe40d207bc45901e312f486840e58986434203fd0a11b32084410d821f20be41f403f90da81bf012402b80af89964332053c0df015e029a06fc57321a2116cabe90da814f029c7b940afaa9615dc0bf40a788d215dc7f9809b014e05742ac40a79e1a0724850929906ee286204dc0e701b2021e86884c31d4101febbe892f13f1019e2278455219a103c8654063969e5012030c061173a15b462640618ace15ac61140598256557202ac22d2b725552005c087001636242ba8d928017002c02c8d0a8017361422c80e7198600d402a800b0a323632005c00b2ace337a02ac00b19be063402a8c9f100601842658d8080c3163c2c68537087d01560058cdf008a01540c3818d031e33d464f8d7b0676352407280670436083c10e82151aba34e46c78d25037a0d6c15a930080b315f46c9400b80c6342c00580591b1254cc0bf40598016330c02c8d7d08aa146c05387fb0efa026c8e98cf480b3002c9e280591a92015468580610f2e1a22030c00b269601846c28d8908b21e8c42188110016330c02c8d4901d252c46ae84df0436037c08986611b1e5814692406180c23624005934a80c3119c02c8d4900aa018c6858061015e03c40aa8d5d00fe0394024844f187903c6005801d242a03dc0bd40af806a330a044c40f097e510cac281c3096d01fe25e8d8080c301fc030405980b2021e2bc8d9280b3018c6858d8501ce01542c8858f198600d402c8c9f0086021c080810f19ea023c0c48088810f002c09d4059815e31fc0058cc300c6342c6c280871b12116407380591aba02544a38d7b027600d40058029021e080467a8d390316011c10887c0815f002c031813b01525632044c74729b9021e02c8d5d1b0a002c02a85910b1e055c23480871b1e08c4484804f193e03d40218c7f0066022409a81011986178c2878558810f055c00580550b22163c10f845b010e3494114801d002a03d464f8c7f008600cca2280890e8e040409a4087843e002ca998cf519860b4c089406382a60186005813880b345a4005c05500c234e4005815506ba35ec0318d7d00b2082c109820f1b1e352402780f901de03d46858c9f18fe064414d893880b3330c01a80631afa002c0aa80611a72011c02c8d89067a01542c8858f0b1a07bc3d887af1006021c11580af1a9203c46c284590eb2035422f843d1b0103c623380fd049d02be005808704560cf42c8858d00c234e40f787a90f22330c01a80631afa0d746bd804700b2362402a95e91b0a119c4f3824f1a1603dc0788c7f193e0644a1f4087867a16442c680611a7207bc3d5879f00c635f4005815500b236242c58d251a1e0944057845908ba36146c7806d04663524043825918fd02be19e85910b1a018469c81ef0f561e7c2c58d251a1e002c1ac83390f62217c3d78cc3006a018c6be8155008e01543ac80d5062a363c2eb82cd2d963522031ccc300b2362422a800b06ba35ec0308d39067a01542c8858d0a36029c3fc87fb0f5e1df40f781f3041e0a3c14d8d49193e03bc97680628017018469c80591b120cf42c8858d1aba08440f787ab0fe6330c0058d7d08aa029a005cd5d00c234e4108833d0b2216340f787ab0f3e330c0898d251bf201646c487b110be037c6c78775248a01542359493283609440168431291a143c24380bd023a31fc00580ae822716442c5831b03a50326118804e80c301841b08d5d00b2362419e8cc31bf203243e8885901be363cbbe86031a49037e2c6858b0e0a087c22e85d88193330c2878d5d0b161dd43cf80c9230e3492030c3611aba01646c4833d00aa16342c580611b1e1c1410f845d0bb2217c3ec838c814f163c2c5851b084d01861b08d5d06da0d9c19e8c710b22162c030811306da0d9c63886b304d2037c6a48061044e08846c280e9014d088623789e71a160394053c0a71afa104caaa40df80c20d846ae836d06ce0cf463885910b16037c089c6cb11ce3494661831b03a61e7c3e8860281bf0db41b38c710d66044c06f822104d3360423288ea81bf0db463880df1b0a039c5008d0a81bf) (ReplayFast.packedGroup 6 0x292c0258a4d148229249d18a3e809729340f68a471482012c0f98a4b0ad628ec524863b0d9e290c316865729065a34b0f841b0152287c0f78e31020e226444885c30f6e44746b682c504c628fc2fd94ae83e707b4523960303a5012e0f68a471482074cb018a4b0ad628ec02581ed148e18ec2788481149a292437681d32c06292c367837b03e615f412294350a56106c2148a430c5a29cc52286550402170c2dd8d6d0422229c451884b0ea2168c94d81c90786102cb3b8e0c842329340f68a470e72194c477829f14410806a3c92f4809707b452381d303e65ec4025852a83e7074c0f68a472c06292c52486cf147e155c5209281147613c432b96e708fa02ec2ba824283df074c70691f711c107b652481ef03e607b444841f394961b3c52081d3187e298c51d8003146e0a4c70641ef83de29240e98003145e00f450f88451c76290a0f7ca4903db13ac52641d383da07bc51e89cf03a628fa0f7ca4d03da28ec51e8a43007a287c51f86f703de1f1451786fb108a476442e8a4083df07b451d8a3d0e86292430b935d148d07b65268a3d03da292c52085690db21bf451f41ed949a185c5248a43259e0e5452341d3949a292c52493a31481012e524841b0af615f42158a430096074c523888d1499074ebad842283871f14a7481bda9a230ea0d5c57d0af619b43498bf917ad0696159948c830f49d49e594f5055618f44dc41658cba48120acc6050579054ea54902b063a42720a5cef71dd60a547264145808225ca099c56d0ad62e72097c52b0a12462a095c0a50309044e198833905fa560a088c63b2cd1042e247859b221d040e081970882130d5c20441058c7a0a2a081c5191e2d040624185f681fb445c88691031f1e444c21d8e4681ef171420640f3888607dc0f540f1a5fe05ea072c3e727aa002a06fc63d2325035e5208b37025a2eaa063d4912dbe1a4a057c00906ae37e2053c65711ad0236287808c80a3159c028409b87ea1aba047c0d916490226181848880db1334036404d87be0132043c27d163d01fe41f831280e311f4256406f848a1992036c0ef1405019e023838880cb5ecc2d54063a156439438290ea80bf332462540578d5a2f9a029c47118f501260e18de4802b07b43d682d480170124005809b1fe5002e00590d5002a3dcc0298537219a042400590d5002a3dcc0298537219a015c0244053809200547b9805300be3a8406b8193010e38da02fc04900be05cc71b80e301c9017e024805f001643547868fb72a724362029c00b21aa00547b98f0d028a4362024c00b21aa3c3402980490016435400a8f731e1a040c09f8d992a6e0474670845908aa117422780670ee6434486590db219a510c3bf84bf02660cf4044905f06960d1c86390a10a0613044a040538016435400a8f731e1a040c0228537219a014c031954f01e1018e00a8f731e1a040c09f8053023a1df441687791022002c86a8537219a3664032855300c63fcc03690a12e32086c108907d20be131c0858267053e19d2036c0650416056403690db043a175483e80f908be15ec86590d109564362036c159002a3dcc7868103027e130423290d1099601bc047406380a600547b98f0d0206460c0d0800b21aa00547b9853700fd014e005805321a9002e00a8f731e1a040c09f8d97001615dc7f9809b00da018c8c181a50a1e1e443c9877f0eea2224a73811b09f61b84177837d296642843e3957d0642086486d406380e2018c2b990d080c701b42bb8ff3013600547b98f0d020604fc226845b219a436c8c181a50a1e1e443bf806329cd01c603685771fe6026c00a8f731e1a04fc01a8a6080db15dc7f9809b002a3dcc786813f006a01144a08187031e3edc863806d0676434400290d900e202bc61e875b23e6372c850880f0ef2143c28e815d0236432c1878469014e560481a90db0456164c2d084951c6d02be2bb801500da43444a0844d015d01c6107821b042a417c85080712069023e7508e3707164362036c01500d9021e0b98fb680ff4334265894080db130c4a04063867a00547b9957d22ee0592029cf0d0093146486c4015802a15dc024806300a64332031c4cb1d42015e06e80f080a7014c8658015011e42840898fb71e1a435486c815119ba06aa029c015011e428408980491f6e3c3408290d521b21464029907d27ce1df441681530af6434406e95cf1d42436c235890880a73c34029805f1c3203a40434049a1aa018c71b90d91e1a14640898fb71e1a041404790a102a2015c8668049089e1d7410d821720fa330481a405782263edc082801501e6023c850815102a6132c07b80570eba082c10f899d21b5018e04790a121aa05440898fb7002a054c03690cd01ee04dc0808f0d097a434406380630926432c06f807f0eb9031e01990a121aa054428796f501be132c03f842d1d421d5c24395c880db044c7db8033011e428486a81510092113c03691f30ef204ac786406d82263edc045808f214200540a9821b043e01fc83e90db01fa01b4868408f802a054c063905f27c6023c86340c786c204e2047c1111d42044c7db808f032e00540de80571b321ecc0048153053604bc063876f03a60cf49a5890d21aa3c3486d814b08ba0a020e9c1111d42044c7db8197053600540de812f1e1a4364455877327ce15dc86a41bd81ba06ae2bd90d0825f))) (q (ReplayFast.packedGroup 6 0x2b42065c1ed058e08d404980cb1766089c9088b8a844f1bb4163936d150225544ac8af30c962eb436a85cb07c9032e04981ed058e4db411a80cb15ea2efc541822d1771032e01c81ed01960584049864b058e4db411a94af114e212c05b82b9044e2e5454596630a962f2215cd21115dd089e049803903da032c0b080b70c9652bc45284ff0dee1c4c16386e300fe0f74af18b8e81970b1c3718305019507b61818093046a07b401e82b90e5a0c041138bbf172a2a2c5e484770472362c5d94227812608d401e82b90e5a0c0432586230e2e07b41138aef15ee29bc57a95030b1608e423b839911e5089e0498235007a0ae4396830105ea1b8c11388cd11922a0c28a8760844f5aec113979486032f7c5808a8f044e2f3215cc093046a0bd488d8301007a2a3c11c823516020bc45ef86d517860f0c38b804b26e21f7c3f1875305722eda180d11b078600f411a80930602012a17ac03d05e907b60f68303812600f453d823515d62da45b69747114e212c71d8b6283db024c01e823505ea58041e1804b03da0c061fa913515ea2efcb5d8a8283db024c01e823517be2c045478bc302ce07b45e642f580962ea45d28af114fe16acb5d415faf425d1c0af429ba5fe05f211ad69f046a2edc5ef829b1752150c378809317324d745e6429b8006024a11ac23505ea0f8c0499747007a00e466a86ed05fa0a6a17ac23517650a6e5c08bac846b024c325803905fa00f400487430dee1ce445387bb10c20a6c1eb8c532b56324c46a95e302c20fa4311885b05ea2e0454281e790e611fc0f385c3046a158a17ac30317290a6e14d800907c6578c2a4429b8dee024c3258739114e218442588a500721d0c17a8b690536159217ac0930c52012c01c82fd0602000c17a430187ea1bdc049864b0e72229c430884b114a00e43a18b03177e0a6e27d884910420c3cb5185432caa1e9c8d3853d244210dc2e9821f0c520cf44b285632a7e446414d885a85eb1bdc3258739174a0f8c5c08b9e812700e43a18bd717b61bb40498b67007a0bd417e942107c6188c5e3804b07ea4e9449285630e020ea217ac743007a2a240498b6717b62bec1e28bbd056744d402540938e86024c57d8bdb17ae1bb401c833d009600f41ee8a89153e2ef45e393870ca608dc2c58631114e212c1a8912d1726106cb31409380721d0c5ed871317ae1bb4004803d07ae324c46a95e31512188c5e38e431726012c2c58653156211dc5de40398e86461401c82f501262f5c5d882b300120f5c62995ab2bc60fa45c9816117622ef423b883127490ace57d804b07f64e340968be91149024e180839705ea3a1c8c28313114a024c4248965179225a40ee8af7175a0acc38485d51772212438585470e121c4c27f89070afa15e42524313a30a0bd474391a307f6012a049c30105ea461474388a51092208445388611096228c312871306261b442e594772c32167c1cd97871b522bd4579821501d20e0c02584ff012625ec09688f70a7d0c4e57e8bb3177e13fc43b430180723a1c8c28009007a0f5c62995ab05fe578c66a816107d2468c1808b81172a2ecc181c0b7177d0c060b08bad171e02dc5dc42f580723a1c8c2874316762cf417a91850e862cec3258b35167a1c4c7438ae916722cdca5784ff00fe229217ac03d07ae56ac17f8cd507d2107c59c42d38c362ef201cd1850e8600e45b48b3d17922f5c1f78ad30b16192c45388a322660b4c17a803d15150bd6bb98c790ab62efa169d18500722da43a18bd7167a2b4c4528bc90b160bd43898e870c02493c57e86dd000616f201cd1850e263a1c3a18d5305a6012c41e88f911e651bca33841d114e229410d845901d215044259477083600e418085bd0dc614a46bf84f900fe598c181835516be024c5ad430392421e2a180c2d30e86354c8c2804b107a23cc287970f2e6e1a7cb4f8aa285a72d8c0e88b3885834f3c32b96468117022c21242bd87ea059c2fa42b98de213fcb4c832c85671b4436a8af68553106c69541d5865a45045fa412b8256060a07fc28501fe075400e429f860207645f2429b8c9a5ea214bc00315e901ae1ef83912d2a190c05e81b500d610e2145c3d504e90a066f485231f56062474a41d783ae0634377427980f2485213ac2ff13bd09a6a8782a305b209a2137c2792cf909a647793ce84cf5a4c216426387fa214a127c60715a108b671d84eb1089089e11c83c51c7607b442781610f72060c0548e6883db0bc471d8239078a5cba0bdd131150905ae1e08177077104fe56893a515990446339867b0c41028631b8864802b13a42c382ff09d204443498c271ab20cd40ae801d01aa38848bf83bf2cf20ce4050850f0cc20c3c38d8227245e02bc1ad852501be195c3a097af0b4a57cc0ef84cb036604fc002816b002a012a09fc17b000a173414b8ffd1db23d341078453027e07b2113c2ff066a13a40888693184e560a0bdc005202640247fe8fd51cfe123c2e74015800a0a5c6b9820f0029028608882ff09d21a4c050833482230bfc19c8111077e091c4ba817a84430d5cac1411185fe0cd4110815d067213a40b7818504ea25d4b41811105b908862748586842f29d45da421383be2f92108c24d003d08061198ea483e708bc5bd41ef84524f2a0f6c045006a4afa0adc59702b5074e40584d88097074c0f68a472c06) (q (ReplayFast.packedGroup 6 0xb8491c40b9835e155c0c29345016a0b3a006c63d0012120c98d881d009a0b3c248977f037e02e4008800d03b65a9a0dfc66f03050226b8d8c3f173901be2788089067203ec31d86572dce520c9f880bb085606fc00e855700dd0b3e284850b059e008222fc2ff07aa0bac34c411788022bd2015c1370056045a22ac3ad07ea289a229c4e91c5511465b896548897236445183c70d46483c89544438ad62efa21fc6c9061a106400f443d9fb63d6c0c7907e85bb155c16e401587aa005221dc56b17550fde51f8ac307ee2cd21c0c6cf0df217f447e82a919e20e040a8882888733e144cd8f7c88632a441c5442d8fca0e0a1d7c3af09d910a63308288884f565c295442599fa346c0c58d9e884710144fa8408842f009401482ce807300e410b406180720182200c0390801107e01c8a6c883b00e4740441380721ac2205c0391a750fbe01c925487cf00e472543e5807238421f1c039146d0f7601c93d487af00e465e43d3807229421e2c03918810ebe01c92ba875300e4628439980722f2a1cac03913010e3601c8a8c871700e45cb4389807226121c1c039167d0df601c8ace86ef00e462d436d80722e1a1b3c03916e90d8e01c8c4e86af00e4615435180722f4a1a5c03916a90d1e01c8b6a866b00e45f0432180722f6218ec03907cd0c6e01c8afe862700e4582430780722a6a181c03918910c0601c8c0085f700e461942f580722df2179c039174d0b4e01c8c0e858f00e437442b9861a007a144c0390e89099e604802084c74f8c6fc426180722f02127c03917b908fe18396b482a7054c674422d945a2caa108c6770cfe265a0ffc5410d2d07b601c8d9c83af00e41308be081cb00e407241c380721b920dec039176903fe24180fe835705bc97341998c6e0bca0b4c3af0511057e131824e825f28cc10883c08203195400e85e102010306096853f033e10dc0608c5681fb16343278350818f170c2e386b881331c4c88e93470ebd021e5a88b6080ff07e4020407783ae3cfc73881991fc5014636a94a1271d00f686090bb092a38ca01cc039007a014439a403d8096021c01e807f03fe0c041e183dd025d014630586050132021c07e8487007a01dc02881ff00721ccc00586ad018e32e413384352922378c2dc808329d2158cb6190c320922ff400240c780fe02640d8808701fa121c01e807703fe00e405f8027086615dc0818a7f17462e7c578822d1749026603b80510072161c063893b0131031e01c80fd090e00f402880770b0e5b5465c93cf00fe0c041e183dd02ee012c89a83f10ace2d72043c0fd090e00f403b8051007218e4bbd80c7197205e42c38931010d04be89a81ed15d629ec5b1822d16cd03f603f86ab007201dc8d783c32dda01fc0ff8301009644d45ae81ed15d62d8cb8a839516cd026601c91af007a26c2043c7190c720c4cb4180f501321964171407780fe01440ff80390e32143c0b491d72c06466437194d10b0e190429584af038650d40de81790d562804041844908d60794b6182fb035603f403b849517ae42ec8848705221d01fe0ff830100720c545808bcd17be46140b4960323321b8ca688bdb0c822a3c296852b0bd201fc27c8509083612bca468c390b122db203bca5911960eac03b4051860207fc02886e3025e06dc043803918ba202459c803d07ba5b64bbd85e8825f0c0402886e3010e0b1c268803907ba0c0cb76977b07d204bc37682d31606519c5c7412f97ae2c0c5ca4087807a014437181ff06020c54043812f09d22d9a097c08700a21b3426881ff0c962d8c5b48aeb08f229ea043c0510dc607fc09782f5025e021c0ff8301007213f4325804b2e1a44d411f815f170a5de457b412f810e04bc2748bd6825f014437181ff06021bb409784e9174504be27e84e9178e2bec2c484e31aa1021e02886e303fe2a2c53f82b909d22a22028c12f1c8207fc02882c70635014618e854103fe04bc04380390e66390493784d106021c5427e83dd062a0c8423b856700a2373c57b8bc90a3e57d45b186ed0c960bc490b4321971e2e54577971517250c7601c926f025e5b7c01c831d02060b1a18ec039063a040e08197091bc243ea18ece4103fe0c6e5ae82f5174504be01c926f02d204bc2964315836e2f32189c63910810c065df803d060200e418983e90f8a2bd45e18bb9150608b45de86392dd62d842038c690cb247e2189c303007a0c0401c8bc300962efc5b083f50f8a2a0c5dc8af52d7631a49518bbd0b8649043494303807220e2180c30109d213445e1804b16c20fd472a430189d2134401c83dd227e0fa472a8bc28553192c348866884bf37ac709423599de38bc85741ff80721f12063d70b086a576406341e785ca399400241cf839a44b4b56825e81971ae45594093995e07fc25440398e8600e404982350196073c01e82a903ce0ae402583012e2a2bac57a84fd0bfd0c065b18af72f2a5aea0f3c03d2db2390c02581e705732a14b8a8a6e83cf1bb49c388a710c21eec1fe81e68553024c0658235007a073c01c8afd177e2a2c5e482b916d25b64566804b07fa2c0cbd08b95114e0aa4b3142b9977e2bf41e282b2844f0acc53d41ed87ba2da20e7c0cb0a1e08d43a18bc3039e2f32065c235012600e40f682c726da032c5ef8a8f179a01fe5db86f1178613fc38a8b010b9601fc437847f2db2) (ReplayFast.packedGroup 6 0x1aa290c52100d5108e211806a802b005403541bf837e01aa229c45300d50b86170806a801b003403543af8cc20eba108c21100d50fb61f6806a82030404035416982d201aa07fc0ff00d509a6134806a83cf19840f342c1858201aa088c11100d50416082806a81e703cc03540a7814e01aa300c61500d5037e06f806a80eb01d403545ffae4a01aa173c2e700d5072e0e5806a83eb19840fa44bb897601aa2fbcd8300d513de27b806a8beb224c035438f871e01aa26ec4dd00d50a4e149806a89b7136c03545f19c5601aa2f6ce4900d517a6747806a80b7016c03545e3af5e01aa2f0ce2100d5081e103806a8bbf5c8403544b9897201aa2ecd59b00d51756689806a8b9f5e2403545c59a6a01aa2e0cdf100d516ee911806a8b73288c03545b79b4e01aa236c46d00d5120e241806a8b63356403545abac8e01aa2d0cd3300d5167e3a0806a85230a4403541f783ee01aa2cdc80100d51666b7f806a8b2f27d40354287850e01aa2c9c91500d506ee0dd806a8b235e8c035458fa3d201aa2c4cd6d00d516063e6806a84bb0974035457f925201aa121c24300d50836106806a8af326ac0354567adce01aa2b2d3cd00d5158eb74806a8abb1984b12455b923201aa2a9d4bd00d502b6056806a8a9758b4035454991de01aa2a3d5d100d514f68b0806a8a6f50f403545298b6201aa184c30900d5149e93f806a8a4b464c0354523a4fa01aa28fc83700d5146e2f0806a8a33177c03545158d0a01aa285c68100d5140e33f806a89f319ec03544f58cf201aa277c67700d513a632c806a89cb195c03544df8caa01aa25fc63d00d510c631d806a85cb198417242e98cc20ba216cc2d900d51006272806a87c713a403542df85be01aa16dc2db00d50e06277806a86ff13d4035426b8d1601aa0bdc69300d504b620e854f06fe2ba4518812d04d62bf436783e30de223fc47d871b09fe461437e938d0e42229c452884b10424d3429f8705086e28c41fd8e73083a1b3c23e84e307020774035817b0cae24a452f978887c74a0420e437f84d6107436d837f055a4a04739437f883a0f2c545837f085909ae20e8401078e2cba08ec4f1072e09ac08e8453081213741f18203086242ac874856b0839047613584f1072e0474518841d230a39cc250d6450859047608e84bf0095047627490bb21824f7407284f10cc2135c4069245094238cc08e804a89430f0cac982950be23a6c002902f03de137a08ec80b2496203c3bb84e92176112c74d80dd094206bc0b980c91f663c1409c81632aa231dc65a811c894313a425044f190024f34072426b872e012c6a28d79097e2e34135880101c912fe6bc84e921764304243803d091e42cc22584a1019313a40d781b1019212bc6c144a18b0e4d2c2af40c9819212bc25c444b84d20b0221fc00b02f210fc01e844b1a8910fe0258b8b07161afc718889123b2447421f938d1661112e01e854f05761072215cc9d258210ba031c4e90b0e06bc122805b0a56132c1188453279e50d48f0842f1d1e50f404193cb054e10ac0c1888f063a00249a28a0909524cfc9398063097e2eca215c1750a66277c96e83dd001510362bb943486171394699913b282d0ae618582b886bf132c21541d587ea07520bdc47d02f502e61ef80b884c7098c206426f81ea09ba190c3fd0941028623b86530e7e228c8df855d0d4a1a8405042d7970609820a6c14d05ad0b761828a28852718743f0417b8c76296a035cbdb09e22e8c0258bbd06420a4c9ca806b234a1cf435084f880d7012c1498bbd00d644d45b3406b80960a4c9ca817b06420f0c5b38b9308960b7408b80bd00d600240c2850b0aee14b2149c17b067a2ef419083050a06228c8d2875117262f1c36b929b07862a7c1498653151244c457d91f724124fc41bd9175299a2f5c6d5835f0b86556c2b1450382f6012c9c192070a0513e62b593990ea649820d3c60d26d105ee27c804b16762ef4190817b17622e4c373926682f72cec0bd804b177a2d9c0d38bb082f70a4c0258b3b0df22ef4190938d11461d4428a851909fe2bec3a8871110ee05ea28cc321162a44c454c451580962ef459d938d11461d444528849114e212c37c83fb06420bfc9b583d523ee0584904837b26a6072428a871f178e2bb420d852b0a821c2c5eb451586424a6c5e34503979e214456544f9974613c65ed8bb10dee0c849898bbc89db4ea43cd83ae810b13c42c3975f010913ae37697b689bf5334af644cd862e40f43829040811b3044616808d1869131e7298ed8898345ec12744bfa5a2437a017c02f13e912f618e8180803f38a400f44b794ce0ff454744ad81da034c0138023025e0c1499d44ab856a318224bd50f0301116651c8722887f2f0c9338b9882b70344aa5815a8873429422c90a2852b0384381414ba0ba052c18c8e9720ae0a5483943c9879210e2215c30b087d0fbe1f783468793218c24b848f1bed0b761e48a88859f095c52a42bf8656130c15f42898e0216e2118c6590e821f34a5e82310cb21d043e697b108560b72008c0092dd218f411e82d907be06fc026828501720b3c0ed801084eb0a241ea91f704ea31ac03789b0894f35a42c344a587921d52118c23108d607aa244c3e9276911fe5438af907960d4223cc73f2c2246945c4446f87aa002a233c00301c90b861458014837f))))) (q (q (q (ReplayFast.packedGroup 6 0x12cb19824107b22a4c917839325fe153c05781732a1e006413f80b7018710a41e988d2816f1c6c10640af87b206141ec8039048245fc549871b015e143420b80b7085215ec65c40b784821c6c25f83e302d232e2044c5550aae120a01cc0390d8a06ac09486ed011202dc15683d904820a44067827d024a057c096949b07d20474319856b07ae2bd43298e3f261a2294454878d10920c4418c838512ba258438d824107b206fc25f80a702c2012c3768713152608341f181b317561404080819d0336030c06281270892041407f410186320e141c381a101fe496c080822501ce14542ba8975099903fe25f84490a8a03fc383855708b63c7208ec161055a090438d8abf171a38fc45191bf0b7211d408e415f87b20ab40d58089025200e414880cf04fa04940b786c5152609040af949b07d2078455f86531b56170c5c793d9088a2e420f0c3d90482526c1f4816f0dda2a4c2b583d71c7e229442487090b862ee49ec84451775057e05b84dc824b012c3628125025a0e5c204815f214d04960b086ed0482526c1f4868d0d364d8c3198b8c819f02dc1f180ce820b12fc95782df03d5033e1ec8241053a04b4a4d83e906f60a440b0804b011202dc0d584bf019e06849578173035e0b7c08284830aaa0784a1a823f024a37741d740cf819e161a14ec0b7053a00e436281ab02520f6415494cd07d212fc29385c30d1a4f5c32442a98e36090405b84bf1526083214ec2ad07b2090438d82d9037617c42a584bb230e1812148c0b7052100e60d581290dda0ab41ec8039060a4b9c0b0824129360fa4917826107160df423b93bb114646fca6381bc807306ac094831b00960e0c20993a5114a1f2c01c86f284fb02dc27482d9097e09f4295827108da0e3c0e5427d85b21c6c2ad84e9097e0ab420885b68253093c05b82ad07b21b145ca8bbf088630fc44884db23b204a208ed4c7171502261568089049e047418292e702c22e545d29799177d04760d58089049e2e9408e8bbe81130ab4044838b011206ac37683d904fa48bc025841304c25c4c179427d816e137404481ab0dda0ab41ec8241060a526c97383e902c2098423b83d30ac102260d586ed04fa02dc1ec829d0112224488e82a9075e1372154c27d0112225c4248899100e18cc38d855b037648bc23a80a9025a1c2438585c307da134424d8b49093a145c5ce429d855a2e2415681ab0dda4c4c5c641ab83560cd2148c24107b212fc14840cfaa9615d406741ab8d8a13dc5ef8bc3187e15ac44891d90ba20c14973812982c2483205bc12917860ab405b86c5025206ac0b08b99187e15ac44891d9241906ae09492e7060a4612094c0b70d8a189c156864b02520a740d583e9224e012c0b083fb16862d2c2b5882e835706ac14ec3d9245e1e6c5ca844302c20a845df41ab972a110c96a8b3c8253119405b86c50252583c47988a30ea25d24189856b177104a6094804b07b248bc1e880b708820c4a094c0b707b20c4c09483e92c46110414e41298626119405b86c52c1e23cc4518751187e2ee205bc2ad07160f64120812929360fa419a84ed02c2093c23286d50c52098458180b7035623f415485fd070e0e1426a839507121c3a0d5c129060a06ac54985c3088a16fa094c33508ca04a41a586f906c6192c1d48739114a0ddc28984ff176504a619a84650daa04b4a3e804b0b9604b419a8465055a0c0c09483008607172c18141298ba6172c37686d50c960944ba391bb114a1f243e588490e162ce417783fb272e0d341a786f30a9a04a441595370f4a343c192446586362bf418983d9009611941f4962316020fec57444658d8a119458c9281162d119647988a30ea230fc57a4313855a119436786d5062511961568465060a2bbc233838a88cb04b427b947d0b96119227bc2ad1731119e1568b9927360fa4b078465855a2e3a1d7c30527360fa41ec922f0d1904061d2925a80eb12fc03a8100859b101c20283690c09064e7af8fa903263a4a0e9cd091ded06d68098f8f031e43a207ed23705a9037e18e8184819f012c067861309ee132446984bf07c6161c06f826b0b360b7c238801d0aae0f4a067c2410e3616e204dc3e30b0e56040ae920102f5024e1b782a701a101c61d7838d066a192c038831b01ca21441a886f50e72229c4258c37073101c602583af01260d44428846700e1024e1d783350126026c9da840a8137169412785c913ee43aa049c38d075e0cd41c4839507d20ffc1a3846705e609842c6864b238a229cbb988610472228c37a862b01fa44d404d861705f20bdc8da8cf12f0e02ac22682cd03a501c619a834707ea0bcca1391190126098427e8465068e0bf419a82612e1a44d41e983c3072608044ce81b5019e02ec03840939b46024a30bc5c9098118565b0856916b9153e1ef82fd03b20ce2276c42909d91076a87927884eb10c423941dd85d609d4170412d9462461420e86c50c2a3514096854f168e4a0473984312c3e167c0ee8a391c62106cb0e86951132041c53b85fb0f6e170c1854615a30a10743628615025b04b46a24615968e0f6a303c63314b90476743931280d7047403544f189e201aa064c0c900d5112e225806a80c7018c0354605aeca01aa185c30b00d513b633084ec802300440354231846201aa017c02f00d50216042806a8c075aac035406f80de) (ReplayFast.packedGroup 6 0x4060388627006615b4a328891223a04043f88bc2820300cc288807081830304076c409034d01c612780ed00060c6c36a83350dda192c21481bd295e229442481010e1204b40388039068e0984082c2bd0095040612785cb073103b60de82f3066a192c0768033295e228c8df885d04c103b6179824f0a8613ec19a864b085203b401c807107062c4402540ed8852070cb0f807081571684019409f85ae2e72019c033173102565f58122806703b404f8095071600cc5c6810111461d4489080ab01e22e22080c03300960254903938d1722214459840f1adee0772019cb8d157e194c076838b14fa00cc0258b0d012a586c23c845f15dd00ce0258b0d01da027c04a871b071605840b6816f00662e3453e8beb157e2e54329961b27061bb4367959d08f22bbc45288a3078600241f182ff03ba47dc42491bf17160dec0c289b10e16531c6d593cf00fa150423a85c3286a173c22292b8806715f404a804b161a03b404f838b01e2002c0198b8d157e0054329805b08f103c604a804b161a03b41ea80ab1122447434640ed80720252055c38b0d8a0e2c019832f14f9027e1c58095013e0fa402583fb161a4ed45778b310db648bc42883c317221bd41ed409faf42228c3a8809f1712000c1c58627012a00e40198122813f0e2c56b8b8c812b2e545c6804b16b60e2c04f8abf0ca61bb42ca8aef0bd62e2c04a8ca514fa0f7c1c983910d9e25244a28407180a075498980ed05ee0be405580ad0ee6202c09084d71e1d03b604f8b5b0716189c0768b890006033c08040ed87165e945c6409f96b60e2c0258b8d02ce0fd41f593850fba5b145c48aef14fa000c008409596622d6c1aa8b94800b0f740b7968300960f0c0168005245e0e5c096812b0abd00161ee806b009600b404a800501a2056c044842703090016002802d08120cf40c2850f009636c454a808929d6131ca29855e812b0f74035804b005a0b94b42968301e20f8c08284990b9a1254019406b82de09342fc403f8752040c23f858d0ca200cc01f824f066a09841c686ed08ee18dc558403f80661b146cd8beb187e15ac44c91c703322a3a019caef0ffe0e2a016c00107ba543c0c2801fa9925e4c04f85f880034f741ee922f0002007c8e984c3051e0f749178001048e01ac1dc82b527ba0e5c096801f0676025409282bf007e38a40768575005a00ca092c549279d00b61ee824700d60ee415a93dd245e0e5c000801f0676025401f8e29005a0adc07685750d860794a4980830416162421784cb279e115c16482bf164e496a076d49302f502561ee922f072e04b4000804b051e10a466980051ed63fb42619185085a05042c390bb271a11842a08667114a16cc07b403f87ba091c03583b927ba48bc1cb812d0002007c19d816d009600bc9e7809503c600fc12d82571c1d02565478a77271a29f454191a5071900ce3618fd11fae1a0c7008fe51fce083c019825b05a101ae1ee93dd0002007c0b786c905720f749ee8001048e01ac0c2406d8a0601b2035d50d279e132c2518418803f48bc1dd8c6103024f3c679809506bd00061ee922f072e04b400083bb09563184186933b0afa0aac0e0902f1ed63c1482d82cf000900062be83dd245e0e5c0968173051a1dc41ee816d02de06bc076806b1ed63c140228c77024a020c105857b1c66430401e90bb0002038c859965708b6113486190b5292631ec207801e824b38cc0d781eb07e607c4224803d21760eac00284d9248e0a5208acfe9214e063c7b34103955a0df41e58a6681ef2bf41e5824e819310c425840af886202ba053c02d042d0226aa5858680ab015419b4063a3a64eda02dc089007202242bb806300b60494005857b00d6132c182922f052653241df405b8aee15ec044871b036214ac27280c900b6029cbc9842b004e020c07b40a78af605d41e1806301124ea41cb843e811302240538063836215ec2bb93450a5609148f085090192040c02d806301ef0b8c2f440a78112002402581af036212fc1ef825d0406101c6d180f7014e347c20684e50229022607284bf024e0224292412787c6039402585f10406101c0d884bf0be2368c0538125819214aa091c6c50e4904765b68ad12c1a2c0208dc04b2d360fc2084c4c70a3a32d47fe818d1d4d041646992ff07e1040e1d18c2702f504062ed8abe81ff4c246b840f98d8a1c9a00ec51b0a320072067c3c7022d03169e784bc81870c744d840b782fa1cecb4140b1897e0fb405340a5895a4ea412380a526624cea057c4a323f90106157926b0ec900e601c804b04820f648bf9633152602dc02080c52b3202bc05e81730032076413f80c3028a543a057c24107b200e48bf8a93018a5664187825107420104214800b079a1fa43b387e70eee02dc057804b2c660a0c067833b01620a2c07c922f05d1033e0058005052a37bc08d8dfa818b00e41ec963302de122a058ce1d01621262020c03904820f64549871b097e0104199820c80830f6401c8241016e45fc0048a930e36010408484170b7101061ec803915261c6c917855b053e010205bc2eb007102be01c83d9015e0a2c0c280392c6605bc54983d9015e0a7c145824122fe0bfc48e8487061e1c6c1d08251126e006411593db2b0609fc66d8435041a094c02584290aba002c08183cd0fce1ddc09184c7098a2962057c4870072)) (q (ReplayFast.packedGroup 6 0x7745999645006610c423980ec80232efc00986cf034e06ac9178011150610541978891223a067a008c0070026069c25f856305b208f40198285002207245ce8adb177106ae0d580391afd06ae5e1804b07a206ac55d8a828357001c0d38d7f0e36077412381330353152401941a78d9e012c00981a9081206ac05c81a705fe53341098937045600620d5cbc31afe2cdc5628039239a2fcc54141a99786012c5a086ed035202e45628bb92dfa4eea0d4c2fd0026012c541863517862d0437686cf158a4eec45388a5109621245d581a924124d040e4837b115a1504295841b0b462ee20d4c4511739069e541863517862d0437686cf082a4c343298ac4834714442de412180de00ca06bcbdf151e075c3678b6d065e22643db86350472129413282ed03924822009c1a7176e001c1ef81a7151e0f0c1ea81a317be1b3c197889123b22db411c9143061e012c06b8167065a4dc401996c50a0a26244c6847508f60be417b840100261d1c2f688150ee605dc26b81211d91069e0d183d507be0f0c11381a707aa0f0c0d486cf0dda0cbc44b8891109244740d58ab303660bf49d2920707d259045b241b3a4e64e920d5c3c30566068a0d4c1a307aa0f0c1598b68834f0f541ef81a717be2da46528a8a834f0f0c0d186cf07be069c547832f1122450c1ea8b6d223e012a0d3c3d507be0f0c0d38a7b1472176a0d3c3c30c6a5c9a0d1cbbf07860f7c54186cf065e224488e83d5033f2f0c5b0819d961e012a0cdc2bb177d06363678619224505a619a873d274a1bdc1e2413f806611e48d28653027d057e00382e082bb001c11885908147592c05140d782ce035c5bb40b98072000c00680a7890e0f4a006d61f0065000e00680b907be000c1bf80ad0906076c07d95c50662478429e8233039501366bf856b038500360ae80b907be029c00184bf001200342aa8c07048a12442f28267009a084402d415d81720f7c0018401017a049c006415b9b5a1162043c087178505061ad860482270c5cb1d41098ad644a206bc6a926e1023e13080d72f1e00e45b040558aea044c498800707c6023c02a84e508e2118c2d885d52796133a047c0070072114c2034055800e044c047847d084601542cf408f8ab2055c00383e30aee044c498804b00660504b6a815b0b9a131c469848f02123dfc7fe808f1d4d056e0c382c082835b540a041138aee012c0ad8575022606d41e980070b36163c2cf866f2aa9056e49d81572a9604dc2ac802308d211c400385750b3e068c2934141896a0402089c575178901560308575000e15942c7805509e101862ba806082171824308826a816b175430085b9279e12e2042c033279e012c09b85ae80c3001c0ae85772afa02d4498893b2bce22d42ac817b0baa11a46b48085073a00cc65c95dd022601849e795d32cf9018619e830f0c02094403a854f0a3e0504030841f20ce042c58e4141a08e41ac69f8538822717540bd8d292ba609ba05ac00702ba15dcabe89311276579c2ac817b08d235a4042803319722a5405a8cdb02ee044a093c38110e1040665c803281ef13249e785972a1d035e6cd8260819f0e645dc8bad0d8a4d62066c58f0065030618f869d065101c624a8032800f10a4003804b01ee0334060807117862a0c57a81e722622264448884b223a1cdc59b8851177630dc5dc4007809603340608bc300e2033c59b873711521e3445288210f96229c430800307a22e749b581610df2192c07b8a8312ba25843138bab01ae13ec3c7853f0a76067c0a7844f01b206b492d879703520b2c1a9800719e1033e06080cd07aa03dc91780ce81ef00e4066c0c11786192c06680710c4e2efc07b83c72b3903de0608bbf020201c407b88991a06587c20a40f7818235fc57a82fd17862efc038864b019a189c43080f7082a567207bc0c1177e0404038862707be2ee460f85ad0736196c5a840cf8852079a066cb610183033c0608b6d019e03045af80710c96040406780c1024e189c37b97a50d2a2d74001961f07b903060608bb700e203345d49121110a0c5417f83d508a22f7a066c1012c3e2a3c038800316022f341d38bde81830404b0f804b00e2030454080f71736000c5798bad019a2eca07bc0710c9615a4654961105420f2c1f4816126aa2bca060c0710c960404271961f00961bdcbd294af09fe229c45288a3115220843a8878d01ee29fc8988af100ca05049b58b3302c203020a0d6f70852134a07bc75100e20404b0f800301ee29bc54280cd151503de03886f700061b141ed864b22622bdc4be80f682534ea491781752025049e03886d903ea2d72067c0cf0006012c0b383a1020201c4b0f812703da075c2b482a0824f0404067800300e2047eb0f804b02ce44d45478ca71751033e02581670742040403880cf023e1b6c178961f226a1294547411f820201c4b0f8a6f1602192c08f4101806601c40808141024e000c0a081290c9600cc038862702be0a5c36d815a82bf1104038415b90d22eaa094c141025200cc03884411b3505060948101006601c45e18ba9151e15ac0018b0126ae22448ec9267176d04a6080803300e2189c01c812917862ea45b6856b0006033c58086db0e5622448ec914316da0cfc0254129807201c4094814115ea2d840a2c3eb009505060388441006504a603881010066000c093c4411739) (q (ReplayFast.packedGroup 6 0x461200bc1bd000e170c00b851500360c3c0468bc3036e30d200dcbb7000e057401983e3176606f431984eb00b62eac2c3856b03fd005e00384e50b8601bc02c80170b021494311801b02c206f400383e317661b54019805b0b0e150401086a10dda2ddc61640218daa1c1c34b888b0ad6212c614938f152d006e003805907c6005c5d985250c4613942c0803300de170c00d85f71166056402d811b0b0e15040bf83c3004215ac616972715a900865d98335060e0bec27580508037001c00b830f07c601bc27285250c121604225802100364ea40724021836205f200dc007002e149430484e50b020f8c225803301a6009c29b8cb8802f005c008805900de170c18780290042006c018857d009215042ab8053018200cc05d819e8093001c1f184e50cde037c2958daf116611f425182b10b9d00c62ba8244805301642ba91e08043006c00b80590aea50d4003866f09ca14cc20380a3021e36bc1848374803701bc1878017063a008200bc007060a1c6c02c830f003600c4014824b038e15240d282712aca04dc1ba8575002d00c6003801b0e3613e402c830f009205bc0b6820d076e015c18280312d120dc202bc6ad01290126003801b09f203b4182871b0022016418780490a920efc1e0803307860fa43198123112244743468bb680930934024968900ae0ecc010405780ae02562ba849080930c1401083b306de0de4ac09434804315f40bf401b800e13e4076806f07c60c3c010861f049601243a785cf122603cc07b807929d60a6c00d94ce8043001c182871b09f201640888485012a0834010816d02320da41e04095800e1c6c2a48033061e01bc02584f901da00440fe80f128b228cc1e183e906d20254448911d0fb61a3406b80fb8ad62f0a078c161000e1c6c2a4803300221b6c5d98bab176e262c08440ed800e1c6c1238287275207e40b6820c80b301bc18780ed00b200445db808d89d62e6c9898baa80b3001c2e1859b006603c4003859b00660f8c09980550b0e0684046812900b103b6037830f01da0392078c2d305f6204c1ab40ed809600445db83eb16bd031e5478bc317aa0664568406f800e0f8c27280390b56587c037801100662edc5d5811f009501be003961f006613941f185ab007200442e1830f00de03042a0852a81832ecc1878bb717560f94275856b1c5901be01c800708d6587c20d803309ca0f8c2d580110b8612bc03780c1099e15f42ba80c703020f0c08380ce818f001ca8782450ab50306b0f81a5083600cc3198475284a1f3c1e180a902462264403843b093d01beb0f866f085d01a618c8f1080b3012c0ad8891223a4e0c5568ac715821084533401f8bd6101c8744019800e10c427294830b4249e4b798058802700d401b80c08023001c19a824f0dda000c18d86d504c20ea40088039071a06f4009835109be0e642c5863100320e0c42881f706fa194c73394af08ea11dc453803310960f8c0cf80bb05c615fa00cc4ff0dfe22949c6804a80270cd41278b1b114e212cb8f839880230c6c0de8347020a0cd2001c00700220cd4009801f000606f400c80f1068e012c89a816707864e140374019866a0df400c806587fa012a00cc01907860cd40de837d0ca652bc45191bf0a1e0024187806907421c6c17f91f7079e03ec3f687ef00ca0cd412494c708ee15c2034c00700320f0c19a81bd06fa194ca5788a3237e000c034817f02c201bea6384770241006619a81bd06fa194ca5788a3237e229c3db8003071a01bc11b857d07aa00640e4817f030a058405494c70be60992037c335037a194ca5788a322660d1c1d6804a80d3000c00485830a5a478420389df241245d4254406582c201a41fc822126a9007e008826080270044130801f002602e4008806507a6001c21884730096070c17982fd066a13ac39e88a5109201bc89a83c3098211440de406f86da0d9c17a80c7234d019600384e500260f4c2189483033e26d420e401f802600441f4801f07de4da430683d2803f0fa419a93b50816012a009c04b0022004c03283d500de228c8df936f02c24dac9aa93a904c6035c00f849681af15f4246406f866a4e0c1be848902d10196003833509fa5c34205836d0dda5c4c0868033102e0f8c23e8521083625bc1b3401385e60046037804b0022035c0768013024e068cb7b81a700ca13f4890932911465e9a032c065174a2aec53f41a7800e068cb7b83e305fa15a41e98065174a29fc56084310dda4e9431a8653046e229c45287bb173e30bc49385c30c062e820d1c1a30ad218540f691348347068c65484fd265213020d1c0651d75047e2b5811e824f01bc025801101ae00e405c800d023f22dc0fd406f80de000e01c800280df035c27580ed05fa004c90480110726002403780330ad6469439e83e9023e160c5a6824522ea28241bc411f809605fc0c292ff279e2caa037c007002601ba06bc00703462f7c36780ed05fa0044025801316da059c08f800301f6035c0eb80a910460614019812703d5047e025801103462db40b38ba92f3200cc00681d7023d068e5ef80ed05fa00440098039151e18d40d18ba90ad2519444b884908a22eda0d1c00717be1b3c5db92810241067e003856681db461400880ed0072000c0d1800c81db001c00880131d0e4c4c07692730b7a1cf48d2812081db001c0258e872626) (ReplayFast.packedGroup 6 0x1d940a6825f019e124c191403d800e005c2728547061e00b484e8ff11ede435c8679033008a116c6634031867615bc1b74005806200141878b2b006e00f4028c31d07ba569a01ecb2b00020ffc017c22d061e00bc08140318af615f40184037800e00e416c840680630014018815302ea2342018c007002e042c2ea81b1035e00041879241097e00e42c98075053219f2002c007002e00142bd80298afa05ea002c007002e5a1c67b80050aea15cc0bd40058052005c00286c3000e005c000833d005e0b543df87c30fa61e640d690112bbe402a017c8d3091a058459583e9061e0a3c2038039045a023c00883cb0d364dfc5474029935e3fa2002c21d043642fa000c30f000a00a401c8001005e09dc01b8051007a121c09683970096014c9e780bf006209e403b4053809604b41cb812b00ee045401684951c4900f6028848700520014017827700720084187812d072e06c42be80bf007901460038029000a00bca6680010042005c01980910bda01442be81730c0217e2028c02f00520014a668039061e078c1cb805f000e00a401c830f000a00bca6681e3006e00040968397002e396c1f386350796427c8128fe108b6381c0e680e709c2177459c880f0fea175c2d2820920a607a42d3959d15a100de0178001000a00a401c8021061e04b41cb90a32136396c1e583e6805f0004002830f025a0e5c0178033033e05dc0bc804b0063543c140402f800200a401783e70db600e472d863500ba0f0c010830f025a0e5c00b856b0c0e12cc9ac90b7217e224422d91d924c21aa42838d0d2a6e42f42ba90c0805f00040148039000a0084187812d072e005c85390a3005e121c24a8e27279e05dc0bc8e951f563bec7f183d30a1e1a1a017c007214642a422d90a7006610c40cf80bb02ee05e47d58efb1fc600d40a380e709c2203c3bb813127ce415485296f30aea081a000c007000a00a401c871b00420c3c0968397048e012c000803100a2429c85181a9090e125401b8e268003001c014824709d200e40028021061e04b41cb801707860ef496e94cd04ee00040b686bd057216ec161802f2d0607140198235081e1762028c0070052091c00280390e360084187812d072e1524018804b048e00cc01b805100a60154031811480ab012c02a8e9702ea02947d781951ecd01560cb81911f5e05d47f44053892a012c0298fe50316063c7d691d31ec5014e2be90ba80a3012c0288dd900a638040ba80a5229e06546f940538096062c0c78dfd23a637ca028c197032245347004037a79e05dc0bc82808063001c12383bd299a09dc84e909b02da00bc01984951c4a4f3cb4185ba8053001c0028021061e04b41cb801700520fb41ee831d24e64262014c005061e04b41cb823b00520f740184029800e0c3c0968397000a008411d90a3002e42a422d90a704a242ac2be8fe301ce00a424380bd09c2389c40692450f0900a61878397025a08ec00290a7009a00ca002c0070042005c00283ed0072100a002c409061e04b41cb803707ba091c002805100664304014801080a3001c18793dd0a910016003830f006e0f74028816d09d2005c0028589005e0a9416d81e51c510016003830f0042005c01983d3005200440bd805b00090146003830f006e0f741e1804b048e00049ee84e9025a0e5c1dd8055061a06bc2be81350f1100de00384e900420c3c0968397002e014401b82ab02f616242be969a806f001c00b830f072e04b4010805109d2014c01b83b30e3601542be81790aa600f4019405580960084187812d072e358c0be8007027204ec0578aa480a73a4c7d4804b080a0eec0c98189061a4cec7f04051800e13a4025932d080a427484d83b700a2014c0b991d3127d014e003909d009604ac712893f092a15f42a9803280a3001c6b084e9055604942c480711c4900de0038021002e0c3c20183ed0639008600383e28037001c05d80c8802f001c2e1830f002e006c01984312c3e067ca4180a90836012400880370db600846cd8a830dee18d48988695113217ec3db94ef04c90126003819f017611f41f184e502ba090c02a81af0b0d00de003801b0066005c2e1830f09e21454003804b2c3e10c4a41841b061e13c40088021057a5e9436d847d07c6139401b913114f629fc23981b914722a1419092a10afd00de00386f7009613fc21894830836067cb0f84e51132225c448884b1042447443d94af0e7a17bc0ca859d0a7e10dc93c80f716c5008654783cb020e2f3200dc01700361b6c940830f003618cc2e180210072366c54181231132212c9c78bb880432d840a28bc28037005c19a8261003604141a3401b802e09840108037108a170c01c801b071900de19a847723b24474a63816100960af4190837d27520d1a010c017066a098427f86f7049e070c1c186d500720bbc1c680990b86211400dd38f0731005e0de8017061e006c0104031863a4262010c007006604b41cb961f292613c428a80310042001c019847d08460f8c851906f204e135c01b8215101e209c2be800707c611f421190a31fc615d4852843927d6053c2a68569139100c60038033025a0e5c23e80210846429a010c00708620fdc23992728037005c2e1801b230a2cf40108bbe80370c3c09686db00363a1c04780730e1100a68c2830f1b361f5c010d6450095006e187812d031a)))) (q (q (ReplayFast.packedGroup 6 0x8dc185402fa26222448a183ad2c362aca009c011150644c444891431786004c5b04029a26222448a18013ae72012a002c04b000e0f8c003801300520014000835906c20d7400b817b0b8217d401885c5006600bca4d83c10786058400380110db6005c000800506c2166401b8823007500be003802900260c3c0028155073e08ac00b85c1006217fc000835d06c217d418e83dd005d00c6003802900260c3c0028155073e08ac000835d06c2005c2e085f506b20cf40b5950f04060f8483f90e721c2418481b845b01d224f412a87b0805300840098029006a00c40038013005200d400b85c100020f0ca4d820300d2429a01ac007002e1704000830f051e0fb42fa87a129a6074c0a9876501d20c740228ce701fa35d2018c007002e004c0bd801100521704000830f005e00c401c830502d60f042e28161006600d4a6982051c7a00ee5a08bc2806b001c009802902c2005c000859909ce01e497683e110f900c60038029002e004c187831d040609442a3907f214e439c87082051e22053426f845b16de09ec0a4921d20c238e40338fb8805f526c0204029800e005c00985c1000a0004187836919b200ec1668605007200a40a58e15020641ec84e90d71e1239d406d845b006a05249354029800e005c009817b0b820014017803b059a00041b481c919b216641f483c3076a00a41d28ce702fa02a42ba80ab061e004401b86db01f218cc44c88971122201c3e491d9223a00c431986db002e11dc5a492610a22058c24f85850d421aa420d873d064e14ac4e2875c8053001c00b8013005100ee0008369002e00ec00380288077001c00b8001061e00ec0c280eb2a1e543414383ed0b12030a01dc007002e170401d871b00720ed4092817c8077001c00b830f008500be0038017002605ec2e08005061e054c3b2802f00760b34021c31d0c1e151a01dc0071aea054c00981d3000a00041b48017050e0ed40be950f0aea1614023804303123ebc765803504d900be00380170051004e01781b1000a004c01d830f00a60c74000804505c608a42be8e7c80a70014017801300760c3c9208152808f33e47264045a64648ba020c203080e431201dc00700720b642be801e806f004436d8633256a22448ec920d00632f0c29a9362805f001c0178017000a004c000830f006200ec01b871b00724ea4b429535008a3fa4808900b1f3639ec10f81510e0a065c0218ff506ca25e402080dd07c64012022c007005e001400b830f006200ec01b803900024ea4b4295350e36004c0228e971d6a39ac7578e79043e1c140c58ea306d20d947448979008e01046ea80e71d560146200850b09ea28d2020c45d008101160028001002e010c0c8818901b23ebc7e28fb91f86087c0a8870508ba0d944bc8041a466143c1634037800e010416c803704063ee47fa81891d45010618e83dd1d3e3ed40c48ff08077001c0028013005e00c401d80210112140c2778045027a043c00b830f06865c746568dbf1a36334418e8273008603642c280350081011697f80048077000400280390062001c08783e301124bfc28196850af201fc2914031800e0014018809d0042043c04481710e3601b2018c00700620aac16c8001061e4ea4212831d04d20602018c0ef2a1e4bb40be402f800e0014a2e802302ae4bfc000830f0e7605fc14d80b7063a02ec9d4857505cd004e18796ca800b001c0178013000a0004187920129d606bc595835b006e59f42918050805f001c0108005002608bc00b80ef030e00bc01c82d90162080c6cf402f80260014010830f005e0c741ee822f030e43147b7818f0faa3fc2017c00701de59f4151822f030e0004187871b05ba01b42534013800e0f8c003801702f6004c017857d165500be0038001000a004c00b85c1006205ec20380390afa00ba018c007028216ea009c007002e00840bd8575000e0014010830f006253ac97680170b4200cc0bd80110db64ad4448911d112e1f241f694c3279e0004a13816106f6004c91783c31c7a34bc5e14013800e005c187831d07ba40cc869801320f63dbc86b8e35219e08647018a11008a03849354031800e00141878021002e13942a394c30b424f3ca7494eb00a610ac63a80d30046009c019817b00221b6c95a889900020cf41e4803b00620c74182812f07d20d6c2948d7700aa0cac27987830aea132c5a28dd7233a3ef202ac033002215dc29580c7027e027a018c02d0061014e0038021002e13942d08547279e05ec000830f27520c742be81848063001c8648e351f6a022c8674005800e005c0188005007b00840bd4005800e0f8c0038001000a03bc01880170216175413480b101921e74019859906de0aac0c381ef01a6020c27280270856111c11a83c90a5e31d452b8143000e005c3b2825f01c60102018c007000a0004010803d0062140c27788df06de22741b982a714e100f60038005002e00f427285a10a8e00cc02993cf0afa004436d92b5112244740c0889d07860fa43468bc305762eda029c007000a000400b830f07da4ea418e83dd018a0684b63403d800e005c00284e50b42151c00893cf007a15f40038001061e037c14383ff29a6045421e82051aea053412f818f04b23d3a01ec007002e13942d080050a8e4f3c019809d061e4bb4bc9807b01aa037c0f2803d07860ed408a843d1aea) (q (ReplayFast.packedGroup 5 0x45c1e18a6f0c6a10c4200848115fa1b1401686ed26262bc457b858b000a2ab49c38e67114e11d4425801b09ca166c2a484cf0afe092c2ba88a10a2a00640078490800b0004003843108e6045a000c30f0002004c1e1800507ba48bc00b4005800a004c18780210022023c2b5800c802f001c0028013061e0084008808f0ad600cc20083cb0e421b6c1e18001002e0f749ee8a8f02062a2c376804b150a12dc9c388a7109600a423f859903fa024401584df0afd00ae00380130786001418780210022023c2b580330002005c2cc81fd012207dc21884ef051203fc2da40298026008400885c702264f62010c00700260c3c00280170042023c2b58033080200d4015817b07ba00a40174021800e004c18783c30002005c018803707ba0c14917806b0096008430083bf02da11142c7803e806f001c01d4031800e004c00b830f006e00c41ee4037866a004c1e18001245e01941be40318b260fba009c0132c3e0014019803101f60cd2018c007006600140098039002e0c3c01b82f1007a15ac31983490246224401883e307d900c60188add0dda527a01ec007002600ee25f8017007500de0038013097e005c01b803b8022149a01bc005002600e4019856b16c100d605e802a80630fbc2b580868057001c00b84012866154a009c30f002600ac072402f800e000438d801701ea5bcc17185990106001c01b80170b1e02d41a096828057001c01780312d0a0004182871b0026005c005803501ea05e40bb96f305c6020c01b86010782012c09284b907620dac0154037800e014201ac0070026002c01b8035006200bc2f6805b00760f8c2c3817d2a965734068804a8077001c2f6805b076a05f201bc0070026005c3058526806b001c0098017019a029c0024031800e004c00b803c805f004c014c0070002005c18780e507fe4ea4022804b07c605ec044809b0125004e0028011002600a42b58033000e0c3c18e800104ea10c42008481060a1c6c00b85490b42067c1d9824b01fe09bc111837100ae1832014c04b150644c4448911d177e2f0c0008017005e509c697401380220004009922f009600a45e18a832262224488e802f2c362b72017cbc316822eba014c0070096001400b856b006610c40148635226222643db802f00622b42017d13111321edcb0d8acd000e18d4002856b006610c400b959d0bf60c2a014ca8f1516299c51c97268027004c0148227151d00a60088029005e18d418785eb023900be003913111321edc42580050ad600cc200801709d2162416281cf00962dfc36d82f102ce1292014d131112244740008017005e0a3c0149207019500be017804a8063) (ReplayFast.packedGroup 4 0xe4c17e800500125a0c0f98027004a008c04b80ad27e2077c219890b0109002600383e3000e002405980250002000c1e1800b07260bf4006817b003a08040ef94d71216161a004c007000a4f3c005800d000216a405f85e100fa01ec0d880150012101c0b285e28013003400285a9017e06c42c3800b000e00340bd800105fa001400183c3001237e419c855122ea01842548530801702a40028033001a00048c28e8702be070c6bf804d001e0034000815f0015003e0038005006611dc319800d000613fc9d18875227213045b4875309a222a42f8930f159900160068048800700040018049000900360018000800b0004001846f000a00cc006800f05762d82007c00f006600140088bc32246224488e819c8023001400786cf001a4d64019400f801a00cc0cd8004801b2ecc5af8033000a2edc5d586ed121e012a005cb3516be07445d9400584c20cd40008003037a002c1ea834708aa012a000c001000a00e408b8aeb1602012c89a8af4800b001c0008b0100960c6c5378635000a00342188afd02461bb4448911d270e2ab42398af5226a2baa006c0010066001418d8af505762bca002c00114de2c04025831b0786045c6cd800500660034556922f09410036000831b0ad6012c58083fd01410016000800700962c0418d8d9b27ba))) (q (ReplayFast.packedGroup 2 0xc1e18009001a17842ef800100160bfc17e8005006620940268dfe8017001c006817b0002000c1e182010012002c2d881eb0309002e003800d02f6000400183c30402161c0d781b1009e001400681010013001c0068003078600040058393001200e405c8391015a17c400f4009800e000400183c30016) (q (ReplayFast.packedGroup 1 0x2c04182e30002001c005800900060f0c0c189fd2cca0bf4b7b83390bce59fa003c00700060f0c00481bb000202e401c800d003d002e00383e3000e) (ReplayFast.packedGroup 0 0x70016001400183c3000200241a281eb13e5002603e8081000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36127 : (runProg 6 (evenMask 217) (s36127,get4 s36127 0) p36127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u103 Z2429 103) 111) 112)
  have u107 := (R u112 (R u111 (R u103 Z2432 103) 111) 112)
  have u127 := (R u112 (R u111 (R u103 Z2435 103) 111) 112)
  have u79 := (R u112 (R u111 (R u103 Z2436 103) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7472,(R u1 Z4 1)⟩,⟨Z964,(R Z4688 u114 114),Z964,Z964⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5696 u114 114),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),Z6782,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3854,(R Z7659 u64 64),(R u68 Z172 68)⟩,⟨Z1122,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1122,Z1122⟩,⟨(R u117 Z1907 117),Z5990,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2901,(R Z6955 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z387,(R (R Z4264 u32 32) u96 96),(R Z7822 u64 64),Z387⟩,⟨(R u121 Z1270 121),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6294,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3040 121),(R (R Z7124 u74 74) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4461 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1403,(R Z5578 u124 124),Z1403,Z1403⟩,⟨(R u112 Z2498 112),Z6541,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3424,(R Z7274 u110 110),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,Z7510,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1726,(R Z5780 u124 124),Z1726,Z1726⟩,⟨(R u117 Z2752 117),Z6827,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R Z7696 u64 64),(R u65 Z214 65)⟩,⟨Z1157,(R Z5178 u114 114),Z1157,Z1157⟩,⟨Z1951,Z6062,Z1951,Z1951⟩,⟨(R u57 Z2921 57),(R Z7000 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4319 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1310,(R (R Z5407 u114 114) u127 127),Z1310,Z1310⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨Z3178,(R Z7161 u74 74),Z3178,Z3178⟩⟩,⟨⟨Z758,Z4498,Z758,Z758⟩,⟨Z1447,(R (R Z5612 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2584,Z6594,Z2584,Z2584⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7555,Z88⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1790 u39 39),(R (R Z5814 u107 107) u124 124),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2788 117),Z6869,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,(R (R Z4112 u79 79) u124 124),(R (R Z7729 u64 64) u110 110),Z281⟩,⟨Z1180,(R (R Z5237 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u103 Z2010 103),(R Z6126 u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2940 121),(R Z7048 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4415,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1344,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1344,Z1344⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R Z3237 u47 47),Z7194,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4580 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1499,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1499,Z1499⟩,⟨Z2665,Z6666,Z2665,Z2665⟩,⟨Z3548,(R Z7387 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3800,(R Z7601 u110 110),(R u4 Z155 4)⟩,⟨Z1098,(R (R Z5034 u79 79) u109 109),Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5864,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2859,Z6920,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R Z7783 u110 110),(R u4 Z346 4)⟩,⟨Z1224,(R (R Z5291 u109 109) u127 127),Z1224,Z1224⟩,⟨(R Z2056 u48 48),Z6194,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2956 57),(R Z7089 u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z599,(R (R (R Z4439 u32 32) u96 96) u109 109),Z599,Z599⟩,⟨Z1375,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1375,Z1375⟩,⟨(R Z2319 u47 47),Z6496,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4620 u107 107) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1544,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1544,Z1544⟩,⟨Z2699,(R Z6734 u74 74),Z2699,Z2699⟩,⟨Z3594,Z7434,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R Z7478 u64 64),(R u1 Z11 1)⟩,⟨Z969,Z4696,Z969,Z969⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5702 u124 124),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2739 117),Z6791,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,Z7667,(R u1 Z176 1)⟩,⟨Z1126,(R (R Z5123 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z2905,(R Z6967 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z396 1),(R Z4282 u109 109),(R Z7836 u64 64),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5374 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6306,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3074 u64 64),(R (R Z7133 u74 74) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z707,(R (R (R Z4465 u32 32) u96 96) u127 127),Z707,Z707⟩,⟨(R Z1415 u32 32),(R (R Z5588 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2507,Z6549,Z2507,Z2507⟩,⟨Z3441,(R Z7283 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7514,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z4931 u79 79) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1743,(R (R (R Z5790 u107 107) u109 109) u114 114),Z1743,Z1743⟩,⟨(R u53 Z2756 53),Z6831,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3885,Z7703,Z228⟩,⟨Z1162,(R Z5190 u124 124),Z1162,Z1162⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u57 Z2928 57),(R Z7021 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z505,(R Z4346 u114 114),Z505,Z505⟩,⟨Z1314,(R Z5414 u127 127),Z1314,Z1314⟩,⟨(R Z2183 u110 110),Z6370,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3182 u64 64),(R (R Z7168 u74 74) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4506,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1469,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1469,Z1469⟩,⟨Z2623,Z6610,Z2623,Z2623⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R Z7566 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1818,(R (R Z5826 u109 109) u114 114),Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z6883 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u39 39),(R (R Z4137 u32 32) u96 96),(R Z7744 u110 110),(R Z303 u39 39)⟩,⟨Z1192,(R (R Z5242 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u111 (R u103 Z2018 103) 111),(R Z6142 u74 74),(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u121 Z2944 121),(R Z7062 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4423 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1353,(R (R Z5480 u107 107) u127 127),Z1353,Z1353⟩,⟨Z2256,Z6453,Z2256,Z2256⟩,⟨Z3319,(R Z7198 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z864,(R (R Z4591 u107 107) u109 109),Z864,Z864⟩,⟨Z1509,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1509,Z1509⟩,⟨Z2671,(R Z6686 u64 64),Z2671,Z2671⟩,⟨Z3566,(R Z7397 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,(R Z7622 u64 64),(R u68 Z160 68)⟩,⟨Z1103,(R Z5065 u109 109),Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R Z5868 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),Z6926,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4216,(R (R Z7793 u64 64) u110 110),(R u4 Z353 4)⟩,⟨(R Z1233 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6210,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7101 u74 74),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z618,(R (R (R Z4447 u32 32) u96 96) u114 114),Z618,Z618⟩,⟨Z1384,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1384,Z1384⟩,⟨Z2354,Z6510,Z2354,Z2354⟩,⟨Z3380,Z7246,Z3380,Z3380⟩⟩,⟨⟨Z935,(R Z4636 u109 109),Z935,Z935⟩,⟨Z1553,Z5668,Z1553,Z1553⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6743 u74 74),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3602,(R Z7440 u110 110),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R Z7484 u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4722 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1692 65),(R (R Z5760 u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),Z6798,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3873,(R Z7677 u64 64),(R u1 Z187 1)⟩,⟨Z1130,Z5128,Z1130,Z1130⟩,⟨Z1936,(R Z6030 u74 74),Z1936,Z1936⟩,⟨Z2909,(R Z6981 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z427 65),Z4300,(R Z7844 u110 110),(R u65 Z427 65)⟩,⟨Z1289,Z5380,Z1289,Z1289⟩,⟨Z2137,Z6318,Z2137,Z2137⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7141 u74 74) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z713,Z4475,Z713,Z713⟩,⟨Z1422,(R (R Z5593 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6562,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R Z7292 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3735,Z7522,Z35⟩,⟨(R u68 Z1015 68),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u114 114),(R (R (R Z5804 u107 107) u114 114) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2760 53),Z6837,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3935,Z7710,(R Z254 u14 14)⟩,⟨Z1167,(R (R Z5209 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1974 u110 110),(R Z6098 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2932 121),Z7029,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z515,(R (R Z4371 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1335 u74 74),(R (R Z5431 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6386 u110 110),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3206,Z7180,Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z4558 u109 109),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1473,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1473,Z1473⟩,⟨Z2647,Z6630,Z2647,Z2647⟩,⟨Z3506,Z7351,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z7577 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z4994 u79 79) u109 109),Z1076,Z1076⟩,⟨(R u4 Z1828 4),(R (R Z5837 u109 109) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u103 Z323 103),Z4142,(R Z7758 u64 64),(R u103 Z323 103)⟩,⟨Z1205,(R (R (R Z5246 u32 32) u96 96) u127 127),Z1205,Z1205⟩,⟨Z2030,(R (R Z6156 u74 74) u110 110),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z7076 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4431 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1365,Z5504,Z1365,Z1365⟩,⟨(R Z2267 u48 48),Z6470,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3331,Z7220,Z3331,Z3331⟩⟩,⟨⟨Z887,(R (R Z4600 u107 107) u114 114),Z887,Z887⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2681,(R (R Z6698 u64 64) u110 110),Z2681,Z2681⟩,⟨Z3582,Z7412,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,Z7635,(R u68 Z164 68)⟩,⟨Z1110,Z5076,Z1110,Z1110⟩,⟨(R u68 Z1864 68),Z5914,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2885 u64 64),Z6935,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4240,(R Z7802 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z5342 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2070 112),Z6234,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3002 57),(R Z7111 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4452 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1389,Z5547,Z1389,Z1389⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6519 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3386,Z7255,Z3386,Z3386⟩⟩,⟨⟨Z942,(R (R Z4648 u109 109) u127 127),Z942,Z942⟩,⟨Z1567,(R Z5675 u107 107),Z1567,Z1567⟩,⟨(R u53 Z2722 53),Z6752,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3620,(R Z7449 u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7500 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z4730 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1706,(R Z5775 u114 114),Z1706,Z1706⟩,⟨(R u117 Z2748 117),Z6821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,Z7688,(R u65 Z207 65)⟩,⟨Z1137,(R Z5161 u107 107),Z1137,Z1137⟩,⟨Z1945,Z6050,Z1945,Z1945⟩,⟨(R u57 Z2916 57),Z6990,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4310 u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1300,(R (R Z5396 u109 109) u127 127),Z1300,Z1300⟩,⟨Z2149,(R Z6334 u110 110),Z2149,Z2149⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7152 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z722,(R Z4484 u109 109),Z722,Z722⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2573,(R Z6568 u64 64),Z2573,Z2573⟩,⟨Z3473,Z7301,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R Z7538 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4977 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1779,(R (R Z5810 u107 107) u127 127),Z1779,Z1779⟩,⟨(R u117 Z2781 117),(R Z6852 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7721,(R u78 Z268 78)⟩,⟨Z1176,(R Z5232 u124 124),Z1176,Z1176⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z6110 u74 74),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨(R u121 Z2936 121),(R Z7036 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4398 u114 114),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R Z1339 u74 74),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2210 u47 47),Z6409,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7187 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4572,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1495,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1495,Z1495⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩,⟨Z3534,(R Z7366 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3794,Z7586,(R u4 Z149 4)⟩,⟨Z1088,(R Z5019 u79 79),Z1088,Z1088⟩,⟨(R u4 Z1836 4),(R Z5858 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2836 117),Z6911,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4175,(R (R Z7765 u64 64) u110 110),(R u4 Z339 4)⟩,⟨Z1212,(R Z5283 u107 107),Z1212,Z1212⟩,⟨(R (R Z2052 u39 39) u48 48),Z6178,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u57 Z2952 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,(R Z5508 u127 127),Z1370,Z1370⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z6490 u64 64),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3352,Z7233,Z3352,Z3352⟩⟩,⟨⟨Z895,(R (R Z4610 u107 107) u124 124),Z895,Z895⟩,⟨(R u78 Z1534 78),(R (R Z5648 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2690,Z6720,Z2690,Z2690⟩,⟨Z3587,Z7428,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,Z7646,(R u68 Z168 68)⟩,⟨Z1116,(R Z5101 u127 127),Z1116,Z1116⟩,⟨(R u53 Z1888 53),Z5962,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2895,Z6941,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),Z4258,Z7810,(R u68 Z377 68)⟩,⟨(R u57 Z1254 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u57 Z3012 57),(R (R Z7117 u64 64) u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1393,(R (R Z5560 u109 109) u114 114),Z1393,Z1393⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z6532 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z954,(R Z4680 u114 114),Z954,Z954⟩,⟨Z1571,(R Z5685 u109 109),Z1571,Z1571⟩,⟨(R u53 Z2728 53),(R Z6760 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3639,(R Z7460 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7474,(R u1 Z8 1)⟩,⟨Z966,(R (R Z4690 u114 114) u127 127),Z966,Z966⟩,⟨(R (R Z1601 u96 96) u127 127),Z5698,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u53 Z2736 53),Z6787,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3858,Z7661,(R u68 Z173 68)⟩,⟨Z1123,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1123,Z1123⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5998,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2902,(R Z6958 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z389 1),Z4266,(R (R Z7829 u64 64) u110 110),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5357 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z6298,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3067,(R Z7126 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4462 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1404,(R Z5581 u124 124),Z1404,Z1404⟩,⟨(R u112 Z2499 112),Z6542,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3425,Z7278,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R Z7511 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z4925 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2753,(R Z6828 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3882,Z7699,(R u65 Z218 65)⟩,⟨Z1158,(R Z5179 u114 114),Z1158,Z1158⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u57 Z2922 57),(R Z7005 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4320 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1311,Z5408,Z1311,Z1311⟩,⟨Z2161,Z6358,Z2161,Z2161⟩,⟨(R Z3179 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4500,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1448,(R (R Z5613 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2585,(R Z6600 u64 64),Z2585,Z2585⟩,⟨Z3493,Z7337,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R Z7556 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z1797 103),(R (R (R Z5815 u107 107) u124 124) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2789 117),(R Z6873 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z289,(R Z4116 u79 79),(R Z7732 u64 64),Z289⟩,⟨Z1181,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1181,Z1181⟩,⟨(R u111 (R u103 Z2012 103) 111),(R Z6129 u74 74),(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u121 Z2941 121),(R (R Z7049 u74 74) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4416,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R Z5451 u124 124),Z1346,Z1346⟩,⟨Z2245,(R Z6434 u110 110),Z2245,Z2245⟩,⟨(R u112 Z3304 112),Z7195,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4586 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1500,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1500,Z1500⟩,⟨Z2666,(R Z6670 u64 64),Z2666,Z2666⟩,⟨Z3550,(R Z7388 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,Z7603,(R u4 Z156 4)⟩,⟨Z1100,(R Z5052 u79 79),Z1100,Z1100⟩,⟨(R u68 Z1853 68),(R Z5865 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2865,Z6921,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4202 u32 32) u96 96),(R Z7786 u64 64),(R u4 Z347 4)⟩,⟨(R Z1229 u96 96),(R (R Z5302 u114 114) u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6198,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u121 Z2978 121),(R (R Z7091 u74 74) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z612,(R (R (R Z4440 u32 32) u96 96) u109 109),Z612,Z612⟩,⟨Z1377,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1377,Z1377⟩,⟨Z2320,Z6501,Z2320,Z2320⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩,⟨⟨(R Z915 u114 114),(R Z4630 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u78 Z1545 78),(R Z5663 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6736 u74 74),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3595,Z7435,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7479 u110 110),(R u1 Z12 1)⟩,⟨Z970,(R Z4700 u124 124),Z970,Z970⟩,⟨(R u1 Z1663 1),(R Z5707 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R Z6792 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R Z7672 u64 64),(R u1 Z180 1)⟩,⟨Z1127,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨Z1928,(R Z6014 u110 110),Z1928,Z1928⟩,⟨Z2906,(R Z6970 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z398 1),(R Z4290 u114 114),(R Z7838 u110 110),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5376 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6309,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3075 u64 64),(R Z7135 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z708,(R (R (R Z4466 u32 32) u96 96) u127 127),Z708,Z708⟩,⟨Z1418,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1418,Z1418⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6550,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7286 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R Z7518 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4935 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1749,(R (R Z5794 u107 107) u109 109),Z1749,Z1749⟩,⟨(R u53 Z2757 53),Z6833,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,(R Z7704 u64 64),(R Z249 u14 14)⟩,⟨Z1163,(R (R Z5191 u124 124) u127 127),Z1163,Z1163⟩,⟨(R Z1971 u110 110),(R Z6086 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2929 57),(R Z7023 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z506,Z4354,Z506,Z506⟩,⟨Z1325,(R Z5415 u124 124),Z1325,Z1325⟩,⟨(R (R Z2184 u74 74) u110 110),Z6374,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3183,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4510 u127 127),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1470,(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109),Z1470,Z1470⟩,⟨Z2634,(R Z6614 u110 110),Z2634,Z2634⟩,⟨Z3500,Z7344,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,Z7567,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R (R Z5829 u109 109) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z6889 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4138 u32 32) u96 96),(R Z7747 u64 64),(R Z304 u39 39)⟩,⟨Z1195,(R (R Z5243 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z6146 u74 74),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u121 Z2945 121),(R (R Z7064 u74 74) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4424 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R (R Z5485 u109 109) u124 124),Z1358,Z1358⟩,⟨Z2258,Z6454,Z2258,Z2258⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩,⟨⟨Z879,(R (R Z4592 u107 107) u109 109),Z879,Z879⟩,⟨Z1518,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1518,Z1518⟩,⟨Z2677,(R Z6688 u64 64),Z2677,Z2677⟩,⟨Z3575,(R Z7407 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R (R Z7629 u64 64) u110 110),(R u68 Z161 68)⟩,⟨Z1105,Z5071,Z1105,Z1105⟩,⟨(R u68 Z1860 68),(R Z5869 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z6928 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4222 u109 109),(R Z7796 u64 64),(R u68 Z361 68)⟩,⟨(R Z1234 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6218 u110 110),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2999,(R (R Z7103 u74 74) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1386,(R (R Z5519 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2356,Z6513,Z2356,Z2356⟩,⟨Z3382,(R Z7247 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z938,(R (R Z4638 u109 109) u124 124),Z938,Z938⟩,⟨Z1564,(R Z5669 u124 124),Z1564,Z1564⟩,⟨(R Z2717 u124 124),(R (R Z6744 u74 74) u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3603,Z7442,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R (R Z7485 u64 64) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z4724 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1694 65),(R (R Z5762 u109 109) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2744 117),(R Z6802 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3874,(R Z7681 u64 64),(R u1 Z193 1)⟩,⟨Z1134,Z5153,Z1134,Z1134⟩,⟨Z1937,Z6034,Z1937,Z1937⟩,⟨Z2910,Z6982,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z428 65),(R Z4302 u124 124),(R (R Z7845 u64 64) u110 110),(R u65 Z428 65)⟩,⟨Z1290,(R Z5381 u127 127),Z1290,Z1290⟩,⟨Z2138,Z6322,Z2138,Z2138⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,(R Z4478 u107 107),Z716,Z716⟩,⟨Z1423,(R (R Z5594 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6565 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,Z7296,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R Z7527 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4958 u79 79) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1763 u114 114),(R (R Z5805 u107 107) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2761 53),(R Z6838 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z3939 u107 107),(R Z7711 u64 64),(R u78 Z256 78)⟩,⟨Z1169,(R (R Z5222 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z1975 u110 110),(R Z6100 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2933 121),(R Z7030 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,(R (R Z4372 u32 32) u96 96),Z517,Z517⟩,⟨Z1336,(R (R Z5433 u32 32) u96 96),Z1336,Z1336⟩,⟨(R (R Z2188 u74 74) u110 110),Z6394,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3207 u110 110),Z7181,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z811,(R Z4566 u114 114),Z811,Z811⟩,⟨Z1475,(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),Z1475,Z1475⟩,⟨Z2649,Z6634,Z2649,Z2649⟩,⟨Z3527,(R Z7352 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3786,Z7578,(R u4 Z144 4)⟩,⟨Z1079,(R Z5000 u79 79),Z1079,Z1079⟩,⟨(R u4 Z1831 4),(R Z5853 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2821 53),Z6906,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4166 u114 114),(R Z7759 u110 110),(R Z328 u79 79)⟩,⟨(R Z1206 u32 32),Z5256,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2042,(R Z6162 u74 74),Z2042,Z2042⟩,⟨(R u57 Z2949 57),(R Z7077 u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4432 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1366,(R Z5505 u127 127),Z1366,Z1366⟩,⟨(R Z2268 u48 48),Z6474,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3337,Z7225,Z3337,Z3337⟩⟩,⟨⟨Z888,(R Z4604 u107 107),Z888,Z888⟩,⟨Z1531,(R (R Z5645 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2683,(R Z6710 u64 64),Z2683,Z2683⟩,⟨Z3583,Z7421,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7639 u110 110),(R u68 Z165 68)⟩,⟨Z1113,Z5078,Z1113,Z1113⟩,⟨Z1865,Z5923,Z1865,Z1865⟩,⟨Z2890,Z6938,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z371 68),(R Z4243 u124 124),Z7803,(R u68 Z371 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2071 112),Z6246,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3003 57),(R Z7112 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4454 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1390,(R Z5555 u107 107),Z1390,Z1390⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6526,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3412,(R Z7256 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z943,(R Z4674 u114 114),Z943,Z943⟩,⟨Z1568,(R Z5678 u107 107),Z1568,Z1568⟩,⟨(R u53 Z2724 53),Z6753,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3633,(R Z7452 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z7501,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4731 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,(R (R Z5776 u114 114) u124 124),Z1712,Z1712⟩,⟨(R u117 Z2749 117),Z6823,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,Z7691,(R u65 Z208 65)⟩,⟨Z1146,(R Z5163 u107 107),Z1146,Z1146⟩,⟨Z1947,Z6054,Z1947,Z1947⟩,⟨(R u57 Z2917 57),(R Z6991 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4311 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,(R Z5403 u114 114),Z1302,Z1302⟩,⟨Z2151,(R Z6336 u110 110),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7156 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4490 u114 114),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z1444 u124 124),(R (R (R Z5608 u32 32) u96 96) u107 107),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2576,Z6570,Z2576,Z2576⟩,⟨Z3475,(R Z7303 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3743,(R Z7551 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1787 u39 39),(R (R Z5811 u107 107) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2782 117),Z6858,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4076 u79 79),(R Z7722 u64 64),(R u78 Z269 78)⟩,⟨Z1177,Z5233,Z1177,Z1177⟩,⟨(R u103 Z2007 103),(R Z6114 u74 74),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2937 121),(R Z7038 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4406,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1340 u74 74),(R (R Z5439 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2212 u47 47),Z6410,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3233 u64 64),Z7189,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4576,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1496,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1496,Z1496⟩,⟨Z2661,Z6654,Z2661,Z2661⟩,⟨Z3540,(R Z7369 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R Z7587 u64 64),(R u4 Z152 4)⟩,⟨Z1090,(R (R (R Z5026 u79 79) u107 107) u124 124),Z1090,Z1090⟩,⟨(R u4 Z1837 4),(R (R Z5860 u114 114) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6913 u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4176,(R Z7768 u64 64),(R u4 Z340 4)⟩,⟨Z1215,(R (R Z5284 u107 107) u127 127),Z1215,Z1215⟩,⟨(R Z2053 u39 39),Z6182,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2953 57),(R Z7083 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4436 u32 32) u96 96) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,(R (R Z5509 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2313,(R Z6492 u64 64),Z2313,Z2313⟩,⟨Z3353,(R Z7234 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z901,(R (R Z4612 u107 107) u124 124),Z901,Z901⟩,⟨Z1535,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1535,Z1535⟩,⟨Z2691,Z6725,Z2691,Z2691⟩,⟨Z3589,(R Z7430 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3839,(R Z7648 u110 110),(R u68 Z169 68)⟩,⟨Z1119,(R (R Z5102 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u53 Z1891 53),Z5970,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2896,(R Z6942 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4261 u32 32) u96 96),(R Z7811 u64 64),(R u68 Z378 68)⟩,⟨Z1256,(R (R Z5348 u32 32) u96 96),Z1256,Z1256⟩,⟨(R u57 Z2086 57),(R Z6278 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R Z7119 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1394,(R (R Z5574 u114 114) u124 124),Z1394,Z1394⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6533,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3418,Z7266,Z3418,Z3418⟩⟩,⟨⟨Z956,(R (R Z4682 u114 114) u124 124),Z956,Z956⟩,⟨Z1572,(R (R Z5686 u109 109) u127 127),Z1572,Z1572⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,(R Z7464 u110 110),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R Z7475 u110 110),(R u1 Z9 1)⟩,⟨Z967,(R (R Z4692 u114 114) u127 127),Z967,Z967⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z5699 u124 124),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2737 117),Z6788,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R Z7663 u110 110),(R u68 Z174 68)⟩,⟨Z1124,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1124,Z1124⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6002,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2903,Z6961,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z392 1),Z4268,(R Z7832 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5361,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6302,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3072,(R (R Z7127 u64 64) u74 74),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4463 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1409,Z5582,Z1409,Z1409⟩,⟨(R u112 Z2500 112),Z6545,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3427,(R Z7279 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,Z7512,(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R Z4928 u79 79) u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1734,(R Z5783 u124 124),Z1734,Z1734⟩,⟨(R u53 Z2754 53),Z6829,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,Z7700,(R u65 Z219 65)⟩,⟨Z1160,Z5183,Z1160,Z1160⟩,⟨Z1962,Z6074,Z1962,Z1962⟩,⟨(R u57 Z2926 57),(R Z7008 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4322,Z493,Z493⟩,⟨Z1312,(R Z5409 u124 124),Z1312,Z1312⟩,⟨Z2164,Z6361,Z2164,Z2164⟩,⟨(R Z3180 u64 64),(R Z7165 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4502 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1450,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1450,Z1450⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,⟨Z3495,(R Z7339 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R Z7562 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z1803 103),(R (R Z5823 u109 109) u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2805 u114 114),(R Z6877 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z295,(R (R Z4118 u79 79) u127 127),(R Z7737 u110 110),Z295⟩,⟨Z1182,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1182,Z1182⟩,⟨(R u103 Z2013 103),(R Z6130 u74 74),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2942 121),(R Z7051 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4421 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,Z5452,Z1347,Z1347⟩,⟨Z2250,Z6442,Z2250,Z2250⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),Z7196,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4587 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1505,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1505,Z1505⟩,⟨Z2667,(R Z6674 u110 110),Z2667,Z2667⟩,⟨Z3553,(R Z7393 u110 110),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,(R Z7604 u64 64),(R u4 Z157 4)⟩,⟨Z1101,(R (R Z5054 u79 79) u124 124),Z1101,Z1101⟩,⟨(R u68 Z1854 68),(R Z5866 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2872,Z6924,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4204 u32 32) u96 96),(R Z7790 u64 64),(R u4 Z351 4)⟩,⟨(R Z1230 u96 96),Z5308,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u103 Z2059 103),Z6202,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2979 121),(R Z7093 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z614,(R (R (R Z4445 u32 32) u96 96) u114 114),Z614,Z614⟩,⟨Z1379,(R (R Z5516 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2321 u47 47),Z6502,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3375,Z7243,Z3375,Z3375⟩⟩,⟨⟨(R Z916 u114 114),(R Z4632 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u78 Z1546 78),(R Z5666 u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6737 u74 74),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3596,Z7438,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3690,Z7481,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1666 1),(R (R Z5755 u107 107) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2741 117),Z6794,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3866,Z7673,(R u1 Z181 1)⟩,⟨Z1128,(R (R Z5125 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨Z2907,Z6976,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z404 1),(R Z4291 u114 114),(R (R Z7839 u64 64) u110 110),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),Z5377,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6310,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3077 u64 64),(R (R Z7136 u64 64) u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z710,(R (R (R Z4467 u32 32) u96 96) u127 127),Z710,Z710⟩,⟨(R Z1419 u32 32),(R (R (R Z5590 u32 32) u96 96) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6553 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,(R Z7288 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7520,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R Z4936 u79 79) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1760,(R (R (R Z5795 u107 107) u109 109) u127 127),Z1760,Z1760⟩,⟨(R u53 Z2758 53),Z6834,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3915,Z7706,(R Z250 u14 14)⟩,⟨Z1164,(R (R Z5195 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1972 u110 110),(R Z6088 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7026 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,(R (R Z4369 u32 32) u96 96),Z512,Z512⟩,⟨Z1327,(R Z5417 u127 127),Z1327,Z1327⟩,⟨(R (R Z2185 u74 74) u110 110),Z6378,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3199,(R (R Z7172 u64 64) u74 74),Z3199,Z3199⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4512 u127 127),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1471,(R (R (R (R Z5619 u32 32) u96 96) u107 107) u114 114),Z1471,Z1471⟩,⟨Z2635,Z6622,Z2635,Z2635⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3782,(R Z7574 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),(R Z5830 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),(R (R Z6897 u74 74) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z306 u39 39),(R (R Z4139 u32 32) u96 96),(R Z7753 u64 64),(R Z306 u39 39)⟩,⟨Z1198,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1198,Z1198⟩,⟨(R u111 (R u103 Z2023 103) 111),(R Z6150 u74 74),(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨Z2946,(R Z7066 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4429 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R Z5486 u109 109),Z1363,Z1363⟩,⟨(R Z2264 u48 48),Z6462,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3323,(R Z7201 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z882,(R (R Z4598 u107 107) u114 114),Z882,Z882⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2678,(R Z6694 u110 110),Z2678,Z2678⟩,⟨Z3577,Z7409,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R Z7632 u64 64),(R u68 Z162 68)⟩,⟨Z1107,(R Z5072 u127 127),Z1107,Z1107⟩,⟨(R u68 Z1862 68),(R Z5871 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),(R Z6931 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4236,Z7797,(R u68 Z365 68)⟩,⟨Z1235,Z5330,Z1235,Z1235⟩,⟨(R u112 Z2067 112),Z6226,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3000 57),(R Z7105 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4449 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1387,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1387,Z1387⟩,⟨Z2365,(R Z6517 u110 110),Z2365,Z2365⟩,⟨Z3384,Z7251,Z3384,Z3384⟩⟩,⟨⟨Z940,(R (R Z4640 u109 109) u124 124),Z940,Z940⟩,⟨Z1565,Z5670,Z1565,Z1565⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6746 u74 74),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3604,(R Z7443 u64 64),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7488 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z4727 u124 124) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1700 65),(R Z5764 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),(R Z6805 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R (R Z7684 u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1135,Z5155,Z1135,Z1135⟩,⟨Z1939,Z6042,Z1939,Z1939⟩,⟨Z2911,Z6983,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z430 65),(R Z4303 u124 124),(R Z7848 u64 64),(R u65 Z430 65)⟩,⟨Z1296,(R Z5386 u107 107),Z1296,Z1296⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7144 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z717,(R Z4480 u107 107),Z717,Z717⟩,⟨(R Z1441 u96 96),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6566 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,Z7299,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R Z7530 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4964 u79 79),Z1023,Z1023⟩,⟨(R Z1764 u114 114),(R (R (R Z5806 u107 107) u114 114) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2762 53),(R Z6844 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z3963 u124 124),(R Z7717 u64 64),(R u78 Z262 78)⟩,⟨Z1172,(R Z5229 u114 114),Z1172,Z1172⟩,⟨(R Z1976 u110 110),(R Z6102 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2934 121),(R Z7032 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4376,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1337 u74 74),(R (R (R Z5434 u32 32) u96 96) u107 107),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2193,(R Z6398 u64 64),Z2193,Z2193⟩,⟨(R Z3208 u110 110),Z7182,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4567 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1476,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1476,Z1476⟩,⟨Z2658,(R Z6638 u110 110),Z2658,Z2658⟩,⟨Z3530,(R Z7358 u110 110),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3787,Z7579,(R u4 Z145 4)⟩,⟨Z1082,(R (R Z5013 u79 79) u109 109),Z1082,Z1082⟩,⟨(R u4 Z1833 4),(R (R Z5854 u114 114) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2833 117),Z6909,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,Z4170,(R Z7762 u64 64),Z334⟩,⟨(R Z1207 u32 32),(R (R Z5277 u107 107) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2046,(R Z6164 u74 74),Z2046,Z2046⟩,⟨(R u57 Z2950 57),(R (R Z7078 u74 74) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R Z5506 u124 124),Z1367,Z1367⟩,⟨(R u112 Z2279 112),(R Z6478 u110 110),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,(R Z7226 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z891,(R Z4606 u107 107),Z891,Z891⟩,⟨(R u78 Z1532 78),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2684,Z6716,Z2684,Z2684⟩,⟨Z3585,(R Z7422 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,Z7641,(R u68 Z166 68)⟩,⟨Z1114,(R Z5080 u109 109),Z1114,Z1114⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨Z2892,Z6939,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z372 68),Z4248,Z7806,(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2073 112),Z6253,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3010 57),(R Z7113 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4455 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1391,(R Z5557 u107 107),Z1391,Z1391⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z6529 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3413,(R Z7261 u110 110),Z3413,Z3413⟩⟩,⟨⟨Z944,(R Z4676 u114 114),Z944,Z944⟩,⟨Z1569,(R (R Z5679 u107 107) u127 127),Z1569,Z1569⟩,⟨(R u53 Z2725 53),Z6756,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3635,(R Z7457 u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7504,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R Z4904 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1720,(R Z5777 u114 114),Z1720,Z1720⟩,⟨(R u117 Z2750 117),Z6824,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R Z7693 u110 110),(R u65 Z212 65)⟩,⟨Z1151,(R (R Z5164 u107 107) u127 127),Z1151,Z1151⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨(R u57 Z2918 57),Z6995,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4314,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1305,(R Z5404 u114 114),Z1305,Z1305⟩,⟨Z2154,Z6342,Z2154,Z2154⟩,⟨Z3158,(R Z7158 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z729 u47 47),Z4494,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5609 u32 32) u96 96) u109 109),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2581,Z6578,Z2581,Z2581⟩,⟨Z3488,Z7305,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3745,Z7552,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1788 u39 39),(R Z5812 u107 107),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2783 117),Z6861,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4092 u79 79) u109 109),(R Z7723 u110 110),(R u78 Z274 78)⟩,⟨Z1178,(R Z5234 u127 127),Z1178,Z1178⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z6118 u74 74),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R u121 Z2938 121),(R Z7041 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,(R Z4410 u124 124),Z546,Z546⟩,⟨Z1341,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1341,Z1341⟩,⟨Z2213,Z6418,Z2213,Z2213⟩,⟨(R (R Z3234 u47 47) u64 64),Z7190,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4578 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1497,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1497,Z1497⟩,⟨Z2662,(R Z6658 u110 110),Z2662,Z2662⟩,⟨Z3546,(R Z7379 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,(R Z7593 u110 110),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z5027 u79 79) u107 107),Z1093,Z1093⟩,⟨(R u4 Z1838 4),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),Z6915,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4178 u124 124),(R Z7775 u64 64),(R u4 Z341 4)⟩,⟨Z1218,(R (R Z5289 u109 109) u124 124),Z1218,Z1218⟩,⟨(R (R Z2054 u39 39) u48 48),Z6186,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u57 Z2954 57),(R Z7086 u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,(R (R Z5511 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2316 u47 47),Z6493,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z911,(R Z4616 u107 107),Z911,Z911⟩,⟨(R u78 Z1536 78),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2692,(R Z6727 u110 110),Z2692,Z2692⟩,⟨Z3591,Z7432,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R Z7651 u64 64),(R u68 Z170 68)⟩,⟨Z1120,(R (R Z5115 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5978,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2898,Z6944,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4262 u32 32) u96 96),(R (R Z7814 u64 64) u110 110),(R u68 Z379 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6280 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3014 57),(R Z7122 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R (R Z4459 u32 32) u96 96) u124 124),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1396,(R Z5575 u114 114),Z1396,Z1396⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6537,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3420,(R Z7268 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z958,(R (R Z4683 u114 114) u124 124),Z958,Z958⟩,⟨Z1573,(R Z5693 u114 114),Z1573,Z1573⟩,⟨(R u53 Z2731 53),Z6768,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,(R Z7467 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3675,Z7477,(R u1 Z10 1)⟩,⟨Z968,Z4695,Z968,Z968⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5700,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u117 Z2738 117),(R Z6789 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3860,(R Z7666 u64 64),Z175⟩,⟨Z1125,(R (R Z5122 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨Z2904,Z6964,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z395 1),Z4276,Z7835,(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R Z5362 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6305,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3073 u64 64),(R Z7128 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z706,(R (R Z4464 u32 32) u96 96),Z706,Z706⟩,⟨Z1410,(R Z5584 u124 124),Z1410,Z1410⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6546,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3428,(R Z7282 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,Z7513,(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R Z4929 u79 79) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,(R Z5786 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2755 53),Z6830,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3884,(R Z7701 u110 110),Z225⟩,⟨Z1161,(R Z5189 u127 127),Z1161,Z1161⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u57 Z2927 57),(R Z7015 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z500,(R Z4334 u107 107),Z500,Z500⟩,⟨Z1313,(R Z5412 u124 124),Z1313,Z1313⟩,⟨Z2176,Z6362,Z2176,Z2176⟩,⟨(R Z3181 u64 64),(R (R Z7166 u64 64) u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z4504 u124 124),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1459,(R (R Z5615 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2620,Z6606,Z2620,Z2620⟩,⟨Z3496,(R Z7342 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R (R Z7563 u64 64) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1815 u107 107),(R (R (R Z5825 u109 109) u114 114) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2806,(R (R Z6880 u64 64) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z302,(R (R Z4120 u79 79) u127 127),(R Z7740 u64 64),Z302⟩,⟨Z1186,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1186,Z1186⟩,⟨(R u111 (R u103 Z2014 103) 111),(R Z6138 u74 74),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u121 Z2943 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4422 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,(R (R Z5478 u107 107) u124 124),Z1349,Z1349⟩,⟨Z2252,Z6450,Z2252,Z2252⟩,⟨Z3317,Z7197,Z3317,Z3317⟩⟩,⟨⟨Z859,(R Z4588 u127 127),Z859,Z859⟩,⟨Z1507,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1507,Z1507⟩,⟨Z2668,Z6682,Z2668,Z2668⟩,⟨Z3563,(R (R Z7394 u64 64) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,(R Z7611 u64 64),(R u4 Z158 4)⟩,⟨Z1102,(R (R Z5060 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u68 Z1857 68),(R (R Z5867 u124 124) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,Z6925,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),Z4214,(R Z7792 u110 110),(R u4 Z352 4)⟩,⟨(R Z1232 u96 96),(R Z5312 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6206,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u121 Z2982 121),(R Z7097 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z615,(R (R (R Z4446 u32 32) u96 96) u114 114),Z615,Z615⟩,⟨Z1381,(R (R Z5517 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2353,Z6509,Z2353,Z2353⟩,⟨Z3376,(R Z7244 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z917,(R Z4634 u109 109),Z917,Z917⟩,⟨(R Z1548 u96 96),Z5667,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2715 u114 114),(R Z6742 u74 74),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3601,Z7439,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R Z7482 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1689 65),(R Z5759 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),Z6795,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3868,(R Z7674 u110 110),(R u1 Z186 1)⟩,⟨Z1129,(R (R (R Z5126 u32 32) u96 96) u127 127),Z1129,Z1129⟩,⟨Z1935,(R Z6026 u64 64),Z1935,Z1935⟩,⟨Z2908,(R Z6978 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R Z7842 u64 64),(R u65 Z424 65)⟩,⟨Z1288,(R Z5379 u124 124),Z1288,Z1288⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨(R Z3078 u64 64),(R Z7139 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z711,(R (R (R Z4468 u32 32) u96 96) u127 127),Z711,Z711⟩,⟨(R Z1420 u32 32),(R (R (R Z5592 u32 32) u96 96) u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6561,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3467,(R (R Z7289 u64 64) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1761 u114 114),(R (R Z5802 u107 107) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2759 53),(R Z6835 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3926,(R Z7708 u110 110),(R Z253 u14 14)⟩,⟨Z1165,Z5206,Z1165,Z1165⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R u121 Z2931 121),(R Z7027 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z514,(R (R Z4370 u32 32) u96 96),Z514,Z514⟩,⟨Z1329,(R (R Z5418 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2186 u74 74),Z6382,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3205 u110 110),Z7177,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4556 u107 107),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1472,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1472,Z1472⟩,⟨Z2646,(R Z6626 u64 64),Z2646,Z2646⟩,⟨Z3505,(R Z7349 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3783,Z7576,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R Z4992 u79 79),Z1070,Z1070⟩,⟨(R u4 Z1827 4),(R (R Z5835 u109 109) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),(R Z6899 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4140 u32 32) u96 96),(R Z7755 u110 110),(R u103 Z317 103)⟩,⟨(R Z1203 u32 32),(R (R Z5245 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2026 103),(R (R Z6154 u74 74) u110 110),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2947 57),(R Z7071 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4430 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R Z5495 u114 114),Z1364,Z1364⟩,⟨Z2266,Z6466,Z2266,Z2266⟩,⟨Z3327,(R Z7211 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z885,(R (R Z4599 u107 107) u114 114),Z885,Z885⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5643 u32 32) u96 96),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2680,(R (R Z6697 u64 64) u110 110),Z2680,Z2680⟩,⟨Z3581,(R Z7410 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,Z7634,(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5075 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u68 Z1863 68),(R (R Z5872 u124 124) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2884 u64 64),Z6934,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4238,Z7801,(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,(R Z6230 u64 64),Z2068,Z2068⟩,⟨(R u57 Z3001 57),(R (R Z7106 u64 64) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4450 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1388,Z5530,Z1388,Z1388⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6518 u110 110),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3385,(R Z7253 u110 110),Z3385,Z3385⟩⟩,⟨⟨Z941,(R Z4644 u109 109),Z941,Z941⟩,⟨Z1566,(R Z5671 u127 127),Z1566,Z1566⟩,⟨(R u53 Z2721 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,Z7447,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7499,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R Z4728 u124 124) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1703 65),(R Z5774 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2747 117),Z6818,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨Z1136,(R (R Z5157 u107 107) u109 109),Z1136,Z1136⟩,⟨Z1942,Z6046,Z1942,Z1942⟩,⟨(R u57 Z2914 57),(R Z6988 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4309 u127 127),(R (R Z7851 u64 64) u110 110),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z5389 u107 107) u127 127),Z1299,Z1299⟩,⟨Z2147,Z6330,Z2147,Z2147⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7151 u64 64) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R Z4482 u109 109),Z719,Z719⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5596 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6567 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3472,Z7300,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R Z7535 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R (R Z5808 u107 107) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2763 53),(R Z6847 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7719 u110 110),(R u78 Z263 78)⟩,⟨Z1175,Z5231,Z1175,Z1175⟩,⟨(R u103 Z2004 103),(R Z6106 u74 74),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2935 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4390 u109 109),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1338 u74 74),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨(R Z3209 u110 110),(R Z7184 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4568 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1487,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),Z1487,Z1487⟩,⟨Z2659,Z6646,Z2659,Z2659⟩,⟨Z3531,(R Z7361 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3789,(R Z7584 u110 110),(R u4 Z146 4)⟩,⟨Z1087,(R Z5017 u79 79),Z1087,Z1087⟩,⟨(R u4 Z1834 4),(R Z5855 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6910,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4174,(R Z7764 u110 110),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R (R Z5282 u107 107) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2051 u39 39) u48 48),Z6174,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u57 Z2951 57),(R Z7080 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4434 u32 32) u96 96) u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1368,(R (R Z5507 u124 124) u127 127),Z1368,Z1368⟩,⟨(R u112 Z2281 112),Z6486,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3351,Z7232,Z3351,Z3351⟩⟩,⟨⟨Z892,(R Z4608 u107 107),Z892,Z892⟩,⟨Z1533,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1533,Z1533⟩,⟨Z2689,Z6719,Z2689,Z2689⟩,⟨Z3586,Z7423,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R Z7642 u64 64),(R u68 Z167 68)⟩,⟨Z1115,(R (R Z5089 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u53 Z1879 53),(R Z5958 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2894,Z6940,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z373 68),Z4254,(R Z7807 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2076 112),Z6262,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3011 57),(R (R Z7114 u74 74) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4456 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1392,(R (R Z5558 u107 107) u127 127),Z1392,Z1392⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z6530 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3415,Z7263,Z3415,Z3415⟩⟩,⟨⟨Z952,(R Z4679 u114 114),Z952,Z952⟩,⟨Z1570,(R (R Z5681 u109 109) u114 114),Z1570,Z1570⟩,⟨(R u53 Z2726 53),Z6758,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,Z7459,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7508 u110 110),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1724,Z5779,Z1724,Z1724⟩,⟨(R u117 Z2751 117),(R Z6825 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,Z7695,(R u65 Z213 65)⟩,⟨Z1156,(R (R Z5166 u109 109) u114 114),Z1156,Z1156⟩,⟨Z1949,Z6061,Z1949,Z1949⟩,⟨(R u57 Z2920 57),(R Z6997 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z464,(R (R Z4318 u32 32) u96 96),Z464,Z464⟩,⟨Z1309,(R (R Z5405 u114 114) u124 124),Z1309,Z1309⟩,⟨Z2157,(R Z6346 u64 64),Z2157,Z2157⟩,⟨Z3177,(R (R Z7159 u74 74) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R Z731 u47 47),Z4496,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5611 u32 32) u96 96) u114 114),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2582,(R Z6588 u110 110),Z2582,Z2582⟩,⟨Z3489,(R Z7306 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,(R Z7553 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,(R (R Z5813 u107 107) u127 127),Z1789,Z1789⟩,⟨(R u117 Z2787 117),(R Z6862 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,(R Z4108 u79 79),(R Z7728 u110 110),Z277⟩,⟨Z1179,(R (R Z5235 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u103 Z2009 103),(R Z6122 u74 74),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2939 121),(R Z7047 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4413,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1343,(R (R Z5441 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2215 u47 47),Z6426,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7191,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4579 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1498,(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),Z1498,Z1498⟩,⟨Z2663,(R Z6660 u110 110),Z2663,Z2663⟩,⟨Z3547,(R Z7384 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R Z7596 u64 64),(R u4 Z154 4)⟩,⟨Z1097,(R (R (R Z5028 u79 79) u107 107) u127 127),Z1097,Z1097⟩,⟨(R u68 Z1848 68),(R (R Z5862 u114 114) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6916 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4194,(R Z7781 u64 64),(R u4 Z345 4)⟩,⟨Z1221,(R Z5290 u109 109),Z1221,Z1221⟩,⟨(R (R Z2055 u39 39) u48 48),Z6193,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2955 57),(R Z7087 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z595 u74 74),(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1374,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1374,Z1374⟩,⟨(R Z2318 u47 47),Z6494,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4619 u107 107) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u78 Z1543 78),(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2698,(R Z6730 u64 64),Z2698,Z2698⟩,⟨Z3593,(R Z7433 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R Z7656 u110 110),(R u68 Z171 68)⟩,⟨Z1121,(R (R Z5117 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u117 Z1903 117),Z5989,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2900,(R Z6945 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z384,(R (R Z4263 u32 32) u96 96),(R Z7817 u64 64),Z384⟩,⟨(R u121 Z1268 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6286,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),(R Z7123 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1398,(R (R Z5576 u114 114) u127 127),Z1398,Z1398⟩,⟨(R u112 Z2497 112),Z6538,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3422,(R Z7271 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z961,(R (R Z4684 u114 114) u124 124),Z961,Z961⟩,⟨Z1590,(R Z5694 u114 114),Z1590,Z1590⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,Z7468,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36127 ok36127)
