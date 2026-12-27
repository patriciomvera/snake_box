import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38564 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 7674638246268285353998) (lf 90117)) (node (lf 125906229502117) (lf 119858310889516) (lf 999895880608481328) (lf 125906229502117)) (node (lf 14564335817) (lf 1008918478931624012) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1135039055815180400) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7379454317793767374980) (lf 3375473) (lf 999880487445692436) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1144031964639707180) (lf 1153040265150922822) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 1035945574522470486) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177901) (lf 124804636835862) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 1089656) (lf 1153018271965249562) (lf 14161191059)) (node (lf 134702859460773) (lf 17047322700) (lf 134702859460773) (lf 134702859460773)) (node (lf 103972048106303450790821912) (lf 1080976068808933452) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131061) (lf 1044959920468590648) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684845205) (lf 125351037140999) (lf 8191327234213792120864) (lf 12684845205)) (node (lf 4094107681) (lf 918836590645182516) (lf 4094107681) (lf 4094107681)) (node (lf 53332689952801) (lf 131949449314388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3244369) (lf 7674728318260832927758) (lf 1335435)) (node (lf 1035927981128999046) (lf 9297969755648862617644) (lf 8560172056890246201400) (lf 1035927981128999046)) (node (lf 1679437) (lf 1035945574254035030) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 124803965747212) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217707533) (lf 3187075) (lf 6936696430122569564182) (lf 42334217707533)) (node (lf 62125695672361) (lf 1144052855360946220) (lf 1153049062452035672) (lf 62125695672361)) (node (lf 48933972369477) (lf 1080989267377651812) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129454063665) (lf 1022413883174158368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 139650056749063) (lf 1153043560733065242) (lf 810731505810817156)) (node (lf 1107986675685277862) (lf 16107044948) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584816600607743361050) (lf 1035947767908483150) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783927) (lf 1044959921273897028) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214780943) (lf 1008926172358901850) (lf 7231952429390097743908) (lf 2214780943)) (node (lf 55530505150531) (lf 98961684283444) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345441489) (lf 1144046261109653590) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260685) (lf 5682263785514463297550) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3277145) (lf 5682272796012252938260) (lf 122887)) (node (lf 11879653541) (lf 102266125090860) (lf 1153043562746331192) (lf 11879653541)) (node (lf 936861435992506508) (lf 1135033562149388390) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909387) (lf 1022435872199081998) (lf 909387) (lf 909387))) (node (node (lf 9664848006) (lf 100067101941804) (lf 828744800982728726) (lf 9664848006)) (node (lf 3557187603) (lf 1491028) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 981896874993287244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314353) (lf 1022424878559035428) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5972893719) (lf 17047175173) (lf 8560081971703559094304) (lf 5972893719)) (node (lf 833265998702641304) (lf 138553095848026) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555767885) (lf 131949449314382) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056379) (lf 1044959922616074328) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 8560081975002093977638) (lf 1318945)) (node (lf 1630279) (lf 963869284357554228) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 9298194960918998990938) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 8191029986742780477454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3514795) (lf 1153018271562596372) (lf 598057)) (node (lf 33538124898341) (lf 1080958476085739564) (lf 8560289152679581302844) (lf 33538124898341)) (node (lf 62127843434573) (lf 119859250413646) (lf 62127843434573) (lf 62127843434573)) (node (lf 1663147) (lf 1022425976996937748) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 1491079) (lf 1153043560464629782) (lf 14026940559)) (node (lf 33538930286613) (lf 15302344804) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007267) (lf 1022418282294476848) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 139651667558407) (lf 1153024869437767712) (lf 14564139161)) (node (lf 12685107381) (lf 16107110512) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 1135026961187029076) (lf 6376054863) (lf 6376054863)) (node (lf 141304358953183) (lf 6493974566855176880140) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8338730055520019054755) (lf 131949449314311) (lf 8191201142220318539824) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 1144040761269731380) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 1144046261780742240) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 7231844330904412749838) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 6936804512115580141582) (lf 155659)) (node (lf 8412526040113556504708) (lf 131952938975276) (lf 1153043562209460272) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 1135019268498227276) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1022398488668962828) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3482023) (lf 6493947550754970746902) (lf 2885787659)) (node (lf 130304007577741) (lf 8855419034664868462636) (lf 1153049061244076102) (lf 130304007577741)) (node (lf 8855446076609772716176) (lf 139652339548246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484301) (lf 1022405086678351898) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 102266662068276) (lf 1153022670011826202) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 15033172046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 1144052857508429900) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564565) (lf 1022431477239513148) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894349) (lf 9060679764) (lf 140748226527264) (lf 12684894349)) (node (lf 1597507) (lf 1008908583192756276) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 139654889177172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 1153022669072302092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3391829) (lf 1153030365788028942) (lf 1597603)) (node (lf 3825541159) (lf 981884785868357676) (lf 8191246182614638837816) (lf 3825541159)) (node (lf 51132458639373) (lf 1026940574022533210) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 1022398488803180558) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 720658409925640214) (lf 9887797121270128132100)) (node (lf 7583703057) (lf 12080234548) (lf 1153049062854688862) (lf 7583703057)) (node (lf 51132995510293) (lf 1135039059975962736) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488242360368) (lf 1022425977802244128) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 100615582834835) (lf 119858982346842) (lf 6936714450018637217824) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 119861129461846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 139652607197262) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295513) (lf 124807858061382) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6375612431) (lf 1135026961925505114) (lf 846766896073637924) (lf 6375612431)) (node (lf 97926090784102505085681668) (lf 1035926877187457076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564909264) (lf 8412724223781565628506) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244303) (lf 8191020979543525720078) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3391835) (lf 5903651739295679725588) (lf 1171591)) (node (lf 15637815465) (lf 918828887621337132) (lf 8191237177614407335996) (lf 15637815465)) (node (lf 1062963875027648652) (lf 139654889652348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 918828890909671468) (lf 8191201127926667378710) (lf 2214731791)) (node (lf 12148170915) (lf 15302312036) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1080976068271833164) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107210014896) (lf 124805576359972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825475609) (lf 112159246368844) (lf 7305739403486046912544) (lf 3825475609)) (node (lf 1126003273486450858) (lf 15033368672) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12839366271999406669900) (lf 139654889177166) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 14020088513050675216444) (lf 138004279394396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15100813457) (lf 125352379449351) (lf 1153024869840420902) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328477483077) (lf 1144046261378089050) (lf 64328477483077) (lf 64328477483077)) (node (lf 3162407) (lf 6493947546356924235790) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3457381) (lf 8560117993903508357140) (lf 1384583)) (node (lf 33538393350157) (lf 981879282807242796) (lf 8191246189211708604484) (lf 33538393350157)) (node (lf 101553310987325458780586000) (lf 131953878499406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389533805) (lf 1044959918052671508) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 13691297868) (lf 7231844337501482516506) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 16912957564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 8412724216084984234060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1022431476434206768) (lf 2023635) (lf 2023635))) (node (node (lf 6107127819) (lf 119855827861582) (lf 8560172043696106668064) (lf 6107127819)) (node (lf 12685058221) (lf 2080888) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 123153356161108) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153061709118619870) (lf 1153009474932572172) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 55528357437477) (lf 139654083960944) (lf 882802290162434096) (lf 55528357437477)) (node (lf 5973286981) (lf 1144052855897817140) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 9298194966416557129828) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 8191075022739054264334) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 828740402936217614) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 837768498280562732) (lf 7969840217733447778360) (lf 10847144904496058220550)) (node (lf 6107521091) (lf 125356540198990) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 1022407284762116108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3252619) (lf 7674539171474529533974) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 8855446056262632734764) (lf 999913472794525776) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 1080983769819512922) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 1022424877887946778) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801122323) (lf 98965106884660) (lf 8191291202118238208026) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 983118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 126450682986574) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980549813) (lf 1044959920737026108) (lf 16980549813) (lf 16980549813))) (node (node (lf 103364831690900) (lf 1008923973201428566) (lf 7674593222366639472676) (lf 103364831690900)) (node (lf 13356277955) (lf 918833285265195060) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 8855446079352376918102) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211529) (lf 7674737324360576057356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3539285) (lf 1153035863346249742) (lf 172037)) (node (lf 7046766629) (lf 918836590108311596) (lf 8191291218610912624696) (lf 7046766629)) (node (lf 114912724082885) (lf 139652607950938) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 1022407284896333838) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11611021453) (lf 3539325) (lf 8191093041535610290198) (lf 11611021453)) (node (lf 97318323159184) (lf 125356405981236) (lf 97318323159184) (lf 97318323159184)) (node (lf 102762974726246480931749908) (lf 112155823816780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363505) (lf 137999447457824) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 963853893275631750) (lf 12482887687) (lf 7674593220167616217120) (lf 963853893275631750)) (node (lf 66524279119913) (lf 14362280022) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 139653009899598) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 13872496543863466033208) (lf 1022435876628267088) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375563287) (lf 1026943869403299936) (lf 882795693092667428) (lf 6375563287)) (node (lf 125907571876035) (lf 963869282075836468) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397715736690848) (lf 1144037465284935770) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277077) (lf 6493929531958414721038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 139271) (lf 3277149) (lf 7674566191972782178324) (lf 139271)) (node (lf 11611234467) (lf 8855355984270085161004) (lf 936852082760745020) (lf 11611234467)) (node (lf 52232238784527) (lf 1008918479200059468) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 1022401787740766228) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 1026915279751708679) (lf 8191291199919214952470) (lf 3288473613)) (node (lf 12282388627) (lf 16912924796) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 8043744298613848326220) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818463007429755056) (lf 1022418281623388198) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805780631) (lf 1026932871938015239) (lf 8191183119025716002848) (lf 10805780631)) (node (lf 1126002723126591642) (lf 131956697071716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034767) (lf 1035945568885194836) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304224719037) (lf 6051171644292049518604) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422855203) (lf 139653278654564) (lf 7969822198936891752496) (lf 3422855203)) (node (lf 127008023044291) (lf 9298167918430513791028) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 8486529217773582450784) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 693632414114856974) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3408231) (lf 846758099980615700) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 1135001672419541036) (lf 1153035866970128452) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 117660227125332) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 1022408384944848918) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 14362386518) (lf 8191075029336124031002) (lf 1543675923)) (node (lf 101716973740181) (lf 117661435084876) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882133) (lf 8486529206778466173004) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 140752723509296) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 17046290439) (lf 8560181050895361425440) (lf 14698111115)) (node (lf 1135011022429913260) (lf 100067638362164) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139653010940118) (lf 1080989262411497556) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304359002337) (lf 6789194529629104635916) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274414891845003001860) (lf 139654889267324) (lf 7969930285327948841008) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 119859251167322) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1135032458745413732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 7674584203072756809742) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 846754801445732366) (lf 1597573)) (node (lf 127005875298467) (lf 7896017206044386557996) (lf 1153024871048380472) (lf 127005875298467)) (node (lf 13758980235) (lf 126456051843156) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 1022424876948422668) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3449251) (lf 8559982887014198624278) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 1035922480349102124) (lf 999917870841036888) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1080987068354396256) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 124804905271322) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980840614172431630340) (lf 1080962875541815348) (lf 1153040262198132762) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 14630469716) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189211) (lf 1035945568885194830) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 1022431477776384068) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813719) (lf 1026938371845161046) (lf 8191147092427720228900) (lf 2214813719)) (node (lf 14161600707) (lf 8412634130898297126964) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 1144039664039788630) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 1153040261258608652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3490135) (lf 140747018567694) (lf 1220741)) (node (lf 11342766245) (lf 981886984891613228) (lf 1153040264211398712) (lf 11342766245)) (node (lf 114912724033677) (lf 1035953270835429476) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992018976014504) (lf 1022420479036063758) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 123154228576263) (lf 1153018271696814102) (lf 1171471)) (node (lf 131953274978448) (lf 17047126068) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232775720983) (lf 112158239735884) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419347153) (lf 1022408385884373028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253401) (lf 123157785649248) (lf 7674638256163890004000) (lf 1253401)) (node (lf 101717107974313) (lf 125358956118106) (lf 101717107974313) (lf 101717107974313)) (node (lf 68725987057755) (lf 139653278367822) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 140752723771472) (lf 1007707) (lf 1007707))) (node (node (lf 188431) (lf 123154228772960) (lf 999889283538714660) (lf 188431)) (node (lf 8412634141899923931268) (lf 1035926877187506228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811075) (lf 9298185953719744233562) (lf 811075) (lf 811075)) (node (lf 3211543) (lf 7305586271203111387150) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3408225) (lf 8560009907512451268628) (lf 204817)) (node (lf 12550758539) (lf 94563637772332) (lf 8191327249606954909756) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1135019268766662732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859787) (lf 1022413882368851988) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 139649520541740) (lf 1153040261929697302) (lf 5436219409)) (node (lf 33538661834789) (lf 1523796) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804653068487) (lf 1144031966787190860) (lf 135804653068487) (lf 135804653068487)) (node (lf 679987) (lf 1022435873809694758) (lf 679987) (lf 679987))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 7969840204539308245024) (lf 12416393365)) (node (lf 8389107757) (lf 131956831289446) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1008926169741606996) (lf 6510338127) (lf 6510338127)) (node (lf 1153060609606975676) (lf 1153002877862707212) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11476967587) (lf 139653412601861) (lf 1153022671488221232) (lf 11476967587)) (node (lf 1035945575462789254) (lf 1026919679140855860) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 134705812644005) (lf 1035951067651424352) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277107) (lf 6051252710184853962766) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1646737) (lf 3309929) (lf 936830092528189460) (lf 1646737)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 1153049061109858372) (lf 97318390292621)) (node (lf 132505178579089) (lf 17047175252) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315497005) (lf 1022424877619511318) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422773267) (lf 15301927012) (lf 6789194537325686030362) (lf 3422773267)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 8855473095452583051340) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007157) (lf 1022431476971077688) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 123151745449989) (lf 8191291205416773091360) (lf 10805797013)) (node (lf 466993) (lf 1008906384169500724) (lf 466993) (lf 466993)) (node (lf 53332690051153) (lf 1080990361923141716) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304291885280) (lf 8191147079233580695564) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 125905692565667) (lf 112161729380396) (lf 1153035865627951152) (lf 125905692565667)) (node (lf 15638012103) (lf 131953879072880) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 1144046262183395430) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 7674593210272011567118) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 7969786151448175050766) (lf 90119)) (node (lf 6641602578041397330052) (lf 123156845821996) (lf 1044931877553274928) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 1026932877441138764) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1144052859924349040) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1138699) (lf 3408241) (lf 140747421220884) (lf 1138699)) (node (lf 130304007577765) (lf 8265123224305089069100) (lf 999907975236386886) (lf 130304007577765)) (node (lf 1080978823225868432) (lf 1080981570796257366) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980484325) (lf 1022439171270885398) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 16912523388) (lf 6936804518712649908250) (lf 10403111059)) (node (lf 134702859460757) (lf 688206) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297584074776) (lf 1144046260438564940) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 140752723574840) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684845197) (lf 125353386082388) (lf 1153040262600785952) (lf 12684845197)) (node (lf 4094042145) (lf 102266661617716) (lf 4094042145) (lf 4094042145)) (node (lf 53332555800657) (lf 139654083772500) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227907) (lf 7674674273965792755724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3260753) (lf 8191237152325639897102) (lf 1597579)) (node (lf 1384489) (lf 1144013272941756460) (lf 1153029269094957112) (lf 1384489)) (node (lf 51132727140421) (lf 117659958968406) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404901) (lf 1022439170599796748) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 7231844335302459260950) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 12215287860) (lf 1044957166320730204) (lf 3288702993)) (node (lf 51133264076869) (lf 125356808798308) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577312605488510992464) (lf 1022418281220735008) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 139650057429044) (lf 1153049058291286042) (lf 1237015)) (node (lf 1107986675685277846) (lf 983124) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825607806998102042) (lf 1080983764853276750) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 140752723673156) (lf 16577781975) (lf 16577781975))) (node (node (lf 270359) (lf 1026940570734198874) (lf 828752497564123172) (lf 270359)) (node (lf 55531042021443) (lf 981883680853704756) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 1135024762164019286) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 5903624714399380570126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3293529) (lf 5903633724897170210836) (lf 188423)) (node (lf 12416524453) (lf 1135009372222488620) (lf 1153049060304551992) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 139654084345968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 124804099964942) (lf 614443) (lf 614443))) (node (node (lf 9597698182) (lf 100067101958188) (lf 8191183113528157863958) (lf 9597698182)) (node (lf 1378130076700524562) (lf 14362787926) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 103367511432038389123694614) (lf 1008918473160163404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 1022425978070679588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 17047175301) (lf 1153018272367902752) (lf 2214797333)) (node (lf 101717040758936) (lf 17047437402) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725987057749) (lf 1135039055815114830) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 140752723837016) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 1080989262411497479) (lf 1153018272770555942) (lf 270361)) (node (lf 56630687899719) (lf 1144031965176578100) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 1144040763819868250) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 8559964868217642598414) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 7231952420594004721684) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 94566053691436) (lf 1153043563014766652) (lf 24741897609229)) (node (lf 62128917192783) (lf 123157785346126) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023323630321834) (lf 1022431474555158548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 1523845) (lf 1153049058022850582) (lf 10805715085)) (node (lf 31339638464533) (lf 15436562534) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 981896877006602316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007251) (lf 1022420481317765168) (lf 2007251) (lf 2007251))) (node (node (lf 7969822190145161576596) (lf 139651668041804) (lf 7305793446681575456800) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 138554572243056) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 139652607197268) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887647) (lf 6789122472035066576908) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 1135039056419192944) (lf 8560136023695180660784) (lf 1351717)) (node (lf 5973286983) (lf 1080962874669400116) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 139653010096224) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244349) (lf 7674566188674247294990) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 7231952417295469838350) (lf 548875)) (node (lf 8412526040113757855876) (lf 11543707692) (lf 1153049059767681072) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 139651668426828) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3506545) (lf 6789095455934860443670) (lf 9597722763)) (node (lf 103915460010125) (lf 981879284820557868) (lf 972891874896052304) (lf 103915460010125)) (node (lf 1728595) (lf 1008926175781453914) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 1022407285701640218) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 102266662084660) (lf 846761398515499034) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 15301640270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 117653516222542) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852564533) (lf 1022435875286089788) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684796045) (lf 138547525812308) (lf 8560289137286418513952) (lf 12684796045)) (node (lf 4765294659) (lf 1080966177230815284) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 8412697199984778100822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 8191201122429109239820) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 936826793993306126) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1008906383632629804) (lf 1153030368606601272) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 1080983769551077466) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 1022399588314824718) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270329483268) (lf 3441021) (lf 8191075027137100775446) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 12080283700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726248130400632900) (lf 139654084378736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 1022431475360464928) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118209782161559) (lf 123157517230176) (lf 7231862355198526914592) (lf 118209782161559)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 1026943867054456910) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 66527500640313) (lf 1022439174492110918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778273) (lf 139652607549530) (lf 8191201135623248773156) (lf 778273)) (node (lf 97926681079912863791333380) (lf 1080962874132250676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 8486511200076538052698) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178773) (lf 1153002877996924942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3440987) (lf 8191048004439824875540) (lf 1237127)) (node (lf 15637881001) (lf 8043699245025388494892) (lf 1153029269363392572) (lf 15637881001)) (node (lf 52232238784583) (lf 112162668920908) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056429) (lf 140752723230734) (lf 2056429) (lf 2056429))) (node (node (lf 3288473615) (lf 918828887084204039) (lf 1153024868766679062) (lf 3288473615)) (node (lf 12148170899) (lf 15436529766) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 112158239785036) (lf 135804653084887) (lf 135804653084887)) (node (lf 8892402629997261095088) (lf 1044959919126413348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972959257) (lf 112159246417996) (lf 7674674284960909033504) (lf 5972959257)) (node (lf 1126003273486450842) (lf 138553498501216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861204) (lf 981902372551442516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020088513050138345532) (lf 17181728860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 123156108083344) (lf 125353386246244) (lf 8191291208715307974694) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 1144034164199866420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1135026961187274842) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 6789095451536813932558) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3506533) (lf 1153022669609173012) (lf 1646727)) (node (lf 33538124849165) (lf 1008900880974118956) (lf 8560181070686570725444) (lf 33538124849165)) (node (lf 101553901283135817486237712) (lf 12483231822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 140752723279892) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 1089614) (lf 7674566195271317061658) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 2080954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1008918474770874444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1022435874480783408) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 138547391594574) (lf 1153029267484344352) (lf 12550627475)) (node (lf 139100905971885) (lf 17047715964) (lf 139100905971885) (lf 139100905971885)) (node (lf 123160269373654) (lf 1135030259721961556) (lf 123160269373654) (lf 123160269373654)) (node (lf 1153061709118554334) (lf 7674584201973245181964) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 55528894308389) (lf 17046741112) (lf 8191237171017337569328) (lf 55528894308389)) (node (lf 7047028805) (lf 112162669772876) (lf 7047028805) (lf 7047028805)) (node (lf 61029942616135) (lf 1144040764490956900) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473729) (lf 8560009904213916385294) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 8191183109130111352846) (lf 1138821)) (node (lf 1324114368224616454) (lf 7527082324569524437036) (lf 846777891189915704) (lf 1324114368224616454)) (node (lf 6107521035) (lf 12214796366) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642341) (lf 1022413881831981068) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 3375481) (lf 7969687076654419230742) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 9298167914032467279916) (lf 140751447752784) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 119859250659418) (lf 6107586579) (lf 6107586579)) (node (lf 7584211023) (lf 1022425977399590938) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801155093) (lf 1008905281503756340) (lf 8560226083593100328986) (lf 46732801155093)) (node (lf 101717107957911) (lf 16912449614) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008925627905540248) (lf 8053751886) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 140752723607612) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364831690892) (lf 1008923973335646294) (lf 6936768495413189017636) (lf 103364831690892)) (node (lf 13624713411) (lf 918833285667848244) (lf 13624713411) (lf 13624713411)) (node (lf 12986944727638820388896) (lf 1144037465016500310) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227913) (lf 1153030365653811212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3359063) (lf 8191327224318187470862) (lf 303109)) (node (lf 3825606697) (lf 102266124746796) (lf 1153035866164822072) (lf 3825606697)) (node (lf 114912724082829) (lf 1026943872557416544) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 1022408384407977998) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758505101) (lf 3383707) (lf 8191102048734865047574) (lf 13758505101)) (node (lf 131953275011240) (lf 131953475846196) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400518164) (lf 981896874993238092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 1022439171941974048) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026202252887867526) (lf 12483338324) (lf 6789194540624220913696) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 138552827412566) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956382669815962) (lf 1035953265466703950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543862660726840) (lf 124808529150032) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 221199) (lf 1035951068658057312) (lf 8560172045895129923620) (lf 221199)) (node (lf 125907840311491) (lf 981883680853753908) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214162190496) (lf 8486529214475047567450) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293461) (lf 6789077437138304417806) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204807) (lf 3342685) (lf 7969714097152671875092) (lf 204807)) (node (lf 12550774955) (lf 918828890037256236) (lf 8191291220809935880252) (lf 12550774955)) (node (lf 61028331806735) (lf 1026932877709574220) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056431) (lf 1022405086275698708) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 1080958476085460999) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 12550824099) (lf 2080950) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 8412679180088710447180) (lf 122609976631495) (lf 122609976631495)) (node (lf 974965) (lf 1022424878693253158) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 1026932874287022156) (lf 8560118000500578123808) (lf 12416393367)) (node (lf 1548349) (lf 15301804132) (lf 1548349) (lf 1548349)) (node (lf 6510338139) (lf 117655797940308) (lf 6510338139) (lf 6510338139)) (node (lf 141304224653501) (lf 6493893502061884063756) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3422871587) (lf 1080990363466727526) (lf 828759094633889840) (lf 3422871587)) (node (lf 963880284776317062) (lf 1144037462734798900) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307766132933) (lf 8855464099248444571744) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 8191048001141289992206) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1153024868632461332) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 139649520140332) (lf 8560262135479863541828) (lf 90673421238057828838834188)) (node (lf 132505178579145) (lf 131953878499412) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315693613) (lf 1022413882503069718) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 15301640197) (lf 8560009910810986151962) (lf 1812111379)) (node (lf 103915996995733) (lf 119860458373196) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 8855464088253328293964) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 140754334122032) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 117656670355540) (lf 1153030366995988512) (lf 14698373275)) (node (lf 499769) (lf 100067638411316) (lf 499769) (lf 499769)) (node (lf 139652943790294) (lf 125352379449428) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358904033) (lf 7231916387398939181068) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 95119098552483) (lf 98967589650476) (lf 936845485690978352) (lf 95119098552483)) (node (lf 13490512069) (lf 123157786050656) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 139653278531684) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359043) (lf 8191093037137563779086) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 8191201123528620867598) (lf 1204359)) (node (lf 819747502366670982) (lf 8043591158634331406380) (lf 7674728341350577111096) (lf 819747502366670982)) (node (lf 14698504387) (lf 12214796372) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738601) (lf 1022425976460066828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3473785) (lf 1153006177068728342) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1144040760732860460) (lf 1044953867785830488) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1135030263882940512) (lf 14698569923) (lf 14698569923)) (node (lf 17114718439) (lf 1044959918455324698) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981059645284720644) (lf 98964972961844) (lf 999883785980575770) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 15033172052) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 117655797940302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 1022435875822960708) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813711) (lf 1035945571099918422) (lf 8560081973902582349860) (lf 2214813711)) (node (lf 14161633475) (lf 8855355988668131672116) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 8855473100950141190230) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178765) (lf 140746884349964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3178841) (lf 8560289127390813863950) (lf 1351813)) (node (lf 11879653543) (lf 1008908582655885356) (lf 999900278654992440) (lf 11879653543)) (node (lf 130306155323533) (lf 125356540362852) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 1022424877082640398) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 11543814188) (lf 6936804516513626652694) (lf 9961593089371192508422)) (node (lf 1080961228892078224) (lf 1523894) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 1135019264605536332) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347121) (lf 1022413883442593828) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677910037) (lf 123157785346055) (lf 7969786161343779700768) (lf 1677910037)) (node (lf 101717107974297) (lf 126458467762266) (lf 101717107974297) (lf 101717107974297)) (node (lf 51133398294605) (lf 126451891093582) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072827) (lf 124809066020952) (lf 2072827) (lf 2072827))) (node (node (lf 6375530511) (lf 1135030260326170720) (lf 140748494962724) (lf 6375530511)) (node (lf 1026930679425286276) (lf 98964100251700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811043) (lf 1144039664308224090) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 7674521152677973508110) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3440993) (lf 6789140490831622602772) (lf 335889)) (node (lf 837764100167843978) (lf 963864884029276204) (lf 1153040264479834172) (lf 837764100167843978)) (node (lf 100949364644899552838074382) (lf 139651668459596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 1022418280415428628) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 139649519812615) (lf 999881586957320214) (lf 9731956877)) (node (lf 33538661834773) (lf 14362820694) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 8265123241897275113548) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 124805710577702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877013) (lf 112159246712908) (lf 846764697050382368) (lf 14563877013)) (node (lf 68723570810925) (lf 15436021862) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909938767) (lf 1026940568519524436) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153060609606910140) (lf 8191029985643268849676) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013838499) (lf 139653412855910) (lf 7674692308155511570480) (lf 12013838499)) (node (lf 1035945575395639430) (lf 1144039661758087220) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474179749) (lf 9298194964217533874272) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 6493974567954688507918) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3359083) (lf 8191291198819703324692) (lf 1384601)) (node (lf 95119232770189) (lf 8855401020266358947884) (lf 936857580318883910) (lf 95119232770189)) (node (lf 132506252353737) (lf 981902378993926230) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 1022425977131155478) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 15436128358) (lf 6936768489915630878746) (lf 10134659219)) (node (lf 134702591025317) (lf 131955086458956) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 1035940072535146572) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 1022435875017654328) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797005) (lf 123154228576340) (lf 8560226086891635212320) (lf 10805797005)) (node (lf 466977) (lf 100067638706228) (lf 466977) (lf 466977)) (node (lf 53332690051105) (lf 126451891093588) (lf 53332690051105) (lf 53332690051105)) (node (lf 1157564759124345056) (lf 8560081960708442816524) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229436579) (lf 11543363628) (lf 972874282710007856) (lf 125906229436579)) (node (lf 14027399365) (lf 17047175350) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1135033558257041510) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 1153012773601722382) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 8191147080333092323342) (lf 155655)) (node (lf 8412490009117514285188) (lf 125355869110316) (lf 140749300269104) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 1035940076695896140) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 139654889177208) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3441009) (lf 1153049057888632852) (lf 1006739467)) (node (lf 103915728511117) (lf 8412697176895033917484) (lf 140750776664134) (lf 103915728511117)) (node (lf 1080987069898653840) (lf 117660227403862) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 2080901) (lf 828747000005984282) (lf 12013723795)) (node (lf 134702322458773) (lf 14362001486) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297449857048) (lf 1135019264605880396) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566549) (lf 1022424880169648188) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805747853) (lf 126452897726548) (lf 999887084515459104) (lf 10805747853)) (node (lf 3825606689) (lf 102266661666868) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800609) (lf 138546787582036) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260675) (lf 8191183108030599725068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3342673) (lf 1153029266276384782) (lf 1335443)) (node (lf 2751782949) (lf 102266796605484) (lf 7674737348549831868472) (lf 2751782949)) (node (lf 44535388872717) (lf 1135024766056366166) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 1044959917515800588) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 7674566193072293806102) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 12483723316) (lf 140752387293276) (lf 7583703085)) (node (lf 51133264076821) (lf 139653279072356) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577312605488510992432) (lf 1022420480244023328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838675991) (lf 112162400936012) (lf 6493992592248802672672) (lf 5838675991)) (node (lf 9076626847213796245654) (lf 16912449620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 119854821228622) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781943) (lf 1022431477910601798) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612439) (lf 1035947769988956250) (lf 8560118002699601379364) (lf 6375612439)) (node (lf 55531042054213) (lf 1008905279020580916) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345441441) (lf 139652339007574) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326221) (lf 7674512145478718750734) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3342681) (lf 7969669061156398088212) (lf 319495)) (node (lf 15637749925) (lf 139650460385324) (lf 7969876248729490063420) (lf 15637749925)) (node (lf 1062963875027697804) (lf 138550679928952) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288176133264657432618) (lf 137998239498254) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 102266125197356) (lf 1153022669743390742) (lf 1187857)) (node (lf 12282405043) (lf 14631223386) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 1026932871938080844) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419117745) (lf 1022431475628900388) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410069) (lf 17047175175) (lf 6936804522011184791584) (lf 3825410069)) (node (lf 101716906541208) (lf 125359358771296) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725987057741) (lf 139654083772494) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050675347548) (lf 124809468690524) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 794657) (lf 1080989263955099748) (lf 8560118003799113007142) (lf 794657)) (node (lf 56630687948871) (lf 8265123228703135580212) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1080983765390327898) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1153003977508569102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3391845) (lf 7969822183543728963604) (lf 1187975)) (node (lf 33538393350181) (lf 139649520091180) (lf 1153049060572987452) (lf 33538393350181)) (node (lf 62128917192781) (lf 125356808634446) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1022435872601735188) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 1523719) (lf 6493974574551758274586) (lf 11879456909)) (node (lf 33538661720085) (lf 16107651184) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 9298140910026889052236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007219) (lf 1022424879364341808) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 117656804573262) (lf 7674728328156437577760) (lf 1269787)) (node (lf 12685107373) (lf 17047617648) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862875) (lf 1026943867054456916) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 7674566187574735667212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078338083) (lf 1135039056553410672) (lf 1153024870511509552) (lf 29140078338083)) (node (lf 7047028807) (lf 1144046258827952180) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1144052858850607200) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7969714093854136991758) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3375437) (lf 7305739393590442262542) (lf 286739)) (node (lf 1368103) (lf 138550008840236) (lf 7305757431078695960632) (lf 1368103)) (node (lf 6107553867) (lf 117659958689870) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3359091) (lf 7231817313704694988822) (lf 10403029131)) (node (lf 130303739076749) (lf 9298140892434703007788) (lf 8191327260602071187536) (lf 130303739076749)) (node (lf 5839167571) (lf 1026940574290968666) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 1022413882771505178) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 98964972666932) (lf 1153024869035114522) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 15435874382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 119852807913550) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 124807186972732) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701211852940) (lf 17046741076) (lf 1153043561135718432) (lf 846764701211852940)) (node (lf 5570601027) (lf 1135009372759359540) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517664) (lf 981902374564741206) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3383707) (lf 1153024868095590412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3473749) (lf 8191291195521168441358) (lf 1089541)) (node (lf 3288670245) (lf 1026920782142144556) (lf 7969930289725995352120) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 119858982223962) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 1022401787338113038) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11610988683) (lf 3473789) (lf 8560009908611962896406) (lf 11610988683)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 17047175288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 1022435873407041568) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 112162669371468) (lf 738678305993293856) (lf 118209782145171)) (node (lf 3825639449) (lf 126458199326806) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868826) (lf 1035951066443415630) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 13872496543863466164312) (lf 1044959921408114758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127759) (lf 139652607197191) (lf 1153024869706203172) (lf 1812127759)) (node (lf 97926681115941660810297348) (lf 98964100202548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909216) (lf 8855446081551400173658) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195157) (lf 5682272792713718054926) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3473755) (lf 6493974571253223391252) (lf 1368199)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1153030368875036732) (lf 1400875)) (node (lf 44535523106831) (lf 112162668970060) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 140754333843470) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 918828891043889196) (lf 8191237156723686408214) (lf 5435957263)) (node (lf 12550856883) (lf 16107618416) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 1135019264605585484) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107209818288) (lf 140752723410980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5973155865) (lf 963882479503720524) (lf 7969822190140798730272) (lf 5973155865)) (node (lf 1126003273486385306) (lf 17047486560) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1826911) (lf 1008923970718318676) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 1044959923018727518) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 1135032459483644004) (lf 6936804530807277813808) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 8412724202890844700724) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 139652607443034) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 7231817309306648477710) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187973) (lf 3539301) (lf 7231970434992514236436) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1080958476085788716) (lf 936856480807256132) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 138550948364366) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194605) (lf 1022405086409916438) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 638983) (lf 7969714100451206758426) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 13690847308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 124806381666352) (lf 2056419) (lf 2056419))) (node (node (lf 14698111123) (lf 138547525812302) (lf 7674737335355692335136) (lf 14698111123)) (node (lf 16980091061) (lf 102266796671028) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 139653009899604) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1148555360443678942) (lf 8191093036038052151308) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894341157) (lf 17046634503) (lf 1153029268558086192) (lf 55528894341157)) (node (lf 5973352521) (lf 12483739732) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 9298240002412830916708) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 1153009475066789902) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 8560117990604973473806) (lf 1204357)) (node (lf 100616656707747) (lf 810742496161595436) (lf 8191201146618365050936) (lf 100616656707747)) (node (lf 13758980291) (lf 17047142478) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 1022418279878557708) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3408249) (lf 693636812161368086) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1144037462197927980) (lf 1153043564356943952) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 139652607983706) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1022431474957811738) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 1008905281637974068) (lf 1153035864151556122) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 2080846) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 17046339662) (lf 123159866572952) (lf 123159866572952)) (node (lf 138554908639412) (lf 140754334220348) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 103364428988556) (lf 1026938371710943318) (lf 7231916400593078714404) (lf 103364428988556)) (node (lf 14161584323) (lf 8043699249423435006004) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 8486529212276024311894) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 8191291194421656813580) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3424599) (lf 1153040261392826382) (lf 565253)) (node (lf 7046832169) (lf 102266124795948) (lf 972878680756518968) (lf 7046832169)) (node (lf 112713566560397) (lf 1080987068085960800) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 1022413881966198798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13758734477) (lf 98964972404743) (lf 6936768487716607623190) (lf 13758734477)) (node (lf 1080961228892078224) (lf 12080578612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 1026932871938031692) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1044959918857977888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870386017198214) (lf 117660227510358) (lf 6936768493214165762080) (lf 963870386017198214)) (node (lf 8120639513) (lf 17047404630) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 1080989262411497550) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872496542763149099064) (lf 1022439175163199568) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375563279) (lf 1080987064797626464) (lf 8191291207615796346916) (lf 6375563279)) (node (lf 125907840344261) (lf 1008905279020630068) (lf 125907840344261) (lf 125907840344261)) (node (lf 827491) (lf 8855464095949909688410) (lf 827491) (lf 827491)) (node (lf 3326229) (lf 6936651389728249266190) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335879) (lf 3318163) (lf 720657310414012436) (lf 335879)) (node (lf 11611234443) (lf 9298077842039919706156) (lf 1153035866433257532) (lf 11611234443)) (node (lf 52232104501263) (lf 1080976073238118476) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 1022407285298987028) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 94566926450732) (lf 1153035863883120662) (lf 3288604689)) (node (lf 12550824083) (lf 13691732044) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 8486466156383682871372) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 1022425978204897318) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 1035940073541779532) (lf 1153022670414479392) (lf 14563877015)) (node (lf 4094074925) (lf 138553766936676) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 1135024762163740756) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153060609606975724) (lf 7674485122781442850828) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 87650737709102135901454371) (lf 126452897874022) (lf 8191183127821809025072) (lf 87650737709102135901454371)) (node (lf 1035937878814244998) (lf 8486529193584326639668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307766132901) (lf 1144039664710877280) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 8559982882616152113166) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253521) (lf 3457383) (lf 7674728321559367811092) (lf 1253521)) (node (lf 97318390292645) (lf 8043744281021662281772) (lf 1153040265016705092) (lf 97318390292645)) (node (lf 132506252353741) (lf 12483231828) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389501005) (lf 1022418280549646358) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 15301910628) (lf 1153009475872096282) (lf 3422724115)) (node (lf 103916265447589) (lf 123158993305676) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 1026932873280389196) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 1022420481854636088) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 117656804573268) (lf 7969930276531855818784) (lf 120409073868947)) (node (lf 499761) (lf 963870387895713844) (lf 499761) (lf 499761)) (node (lf 1843297) (lf 1135032458745249876) (lf 1843297) (lf 1843297)) (node (lf 141304224686305) (lf 7674638245168773726220) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125905424130211) (lf 12215222316) (lf 8191291214212866113584) (lf 125905424130211)) (node (lf 14027399367) (lf 125356809306212) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 1144052859119042660) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490115) (lf 1153011674090078222) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1153024868229808142) (lf 1597575)) (node (lf 1035920284480454790) (lf 8264952087519248678956) (lf 7969876246530466807864) (lf 1035920284480454790)) (node (lf 14698504331) (lf 17047142484) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 1022431474018287628) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 6493974572352735019030) (lf 7453250302387237781643)) (node (lf 1450033) (lf 1144046258291081260) (lf 140751984623704) (lf 1450033)) (node (lf 14698569875) (lf 139653010636896) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 1022407286104293408) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 98964099989511) (lf 140747823874074) (lf 12147925139)) (node (lf 135801968320663) (lf 15301640276) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 1135024762163740750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114783975) (lf 124807723843652) (lf 17114783975) (lf 17114783975))) (node (node (lf 270363) (lf 1080981567373705302) (lf 1153018272636338212) (lf 270363)) (node (lf 8338874188302428700867) (lf 9298077846437966217268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 1144040763551432790) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 1153049057351761932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3211609) (lf 1153043559927758862) (lf 1613957)) (node (lf 12416524455) (lf 1026922981165400108) (lf 1044936275599786040) (lf 12416524455)) (node (lf 130305886822541) (lf 139653279039588) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003))) (node (node (lf 79174434898054) (lf 810742499852582956) (lf 7305739397988488773654) (lf 79174434898054)) (node (lf 1466419) (lf 13691699276) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 139651667574860) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057660081) (lf 1022418281489170468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 123157785665632) (lf 792721501521838112) (lf 2214797335)) (node (lf 101717040857256) (lf 131956025983066) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725718605909) (lf 1135033558256894030) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089211) (lf 138003205554264) (lf 2089211) (lf 2089211))) (node (node (lf 778263) (lf 1135030260460388448) (lf 1153049058962374692) (lf 778263)) (node (lf 1026932878448541828) (lf 1135006070466052148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 8855473103149164445786) (lf 1876195) (lf 1876195)) (node (lf 3359011) (lf 7969669057857863204878) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598033) (lf 3473761) (lf 738671708923527188) (lf 598033)) (node (lf 1417261) (lf 981879282807193644) (lf 999902477678247996) (lf 1417261)) (node (lf 1712209) (lf 12482936910) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 1022420479438716948) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 139649520558124) (lf 140747555438614) (lf 10805715087)) (node (lf 29140480991253) (lf 14631256154) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 8412697194487219961932) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023669) (lf 1044959919260631078) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 1135019265344110668) (lf 8191201133424225517600) (lf 12416458905)) (node (lf 1423205656064065580) (lf 138553901154406) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6376087639) (lf 1035947767908483156) (lf 6376087639) (lf 6376087639)) (node (lf 1139548161054703804) (lf 1153003977374351372) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476983971) (lf 139653412601863) (lf 7969840213335401267248) (lf 11476983971)) (node (lf 1646665) (lf 8855473082258443518004) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 1080987063925211232) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473717) (lf 6789122473134578204686) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3457387) (lf 1153035863748902932) (lf 1646745)) (node (lf 103915460059277) (lf 963864886311043116) (lf 8560226107782356140102) (lf 103915460059277)) (node (lf 132506252353681) (lf 1008923976758198358) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 1022431474689376278) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 16107217008) (lf 7969786158045244817434) (lf 10403094675)) (node (lf 134702591025301) (lf 13691191372) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 9298194953222417596492) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131109) (lf 124806918537272) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894363) (lf 123151745449991) (lf 1153035864554209312) (lf 12684894363)) (node (lf 401441) (lf 1135007173736103988) (lf 401441) (lf 401441)) (node (lf 53332690018385) (lf 1135033558256894036) (lf 53332690018385) (lf 53332690018385)) (node (lf 141304291786976) (lf 1153018271025725452) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 99517413531813) (lf 11543412780) (lf 8191327243009885143088) (lf 99517413531813)) (node (lf 14564270277) (lf 112162400485452) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 139653412749414) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 6789194530728616263694) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 548871) (lf 3260743) (lf 1153018271159943182) (lf 548871)) (node (lf 8412526037914533249156) (lf 126455380754476) (lf 8560289146082511536176) (lf 8412526037914533249156)) (node (lf 1663051) (lf 1080976072969683020) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3457393) (lf 5903651740395191353366) (lf 1812045835)) (node (lf 130304812916909) (lf 8486484153190006341676) (lf 1153043563685855302) (lf 130304812916909)) (node (lf 1080987069898621072) (lf 1135024766324801622) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906676909) (lf 1044959918186889238) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 2080903) (lf 8191183115727181119514) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 14630469710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 139651667918924) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 1022425979681292348) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894357) (lf 8053751815) (lf 1044923081460252704) (lf 12684894357)) (node (lf 1441184869865881632) (lf 981886985428484148) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 53332555735073) (lf 17046634580) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 8560117989505461846028) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3375445) (lf 891790797719519246) (lf 1597587)) (node (lf 3288670247) (lf 918834391085056044) (lf 7969885253729721565240) (lf 3288670247)) (node (lf 51132727140365) (lf 1008926175513018458) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404873) (lf 140752723214348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 7969714098252183502870) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 112162266251316) (lf 140753058463836) (lf 7583703081)) (node (lf 48933972254741) (lf 131953878564976) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 1022424878290599968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 112162400952396) (lf 6789140497428692369440) (lf 10256777027746147745798)) (node (lf 1107986675685179542) (lf 2080852) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245001371) (lf 1135026961187029070) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577650871) (lf 1022435875957178438) (lf 16577650871) (lf 16577650871))) (node (node (lf 270351) (lf 1035947770123173978) (lf 1153022670682914852) (lf 270351)) (node (lf 55531042086981) (lf 1026919677798498356) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 1144052858179518550) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162383) (lf 666610816350584846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3359067) (lf 8191029990041315360788) (lf 581639)) (node (lf 12416589993) (lf 918828887218683948) (lf 882808887232200764) (lf 12416589993)) (node (lf 1062962225558880396) (lf 17047142520) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 1022439170734014478) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 102266125213740) (lf 846759199492243478) (lf 1140973581)) (node (lf 12550840499) (lf 15033876576) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1035940071327039564) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014928) (lf 1022435873675477028) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893717) (lf 17047175303) (lf 7231952427191074488352) (lf 5972893717)) (node (lf 103916399583387) (lf 131956428636256) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 138546787582030) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020088513050675347516) (lf 127558583386204) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15100813465) (lf 125353252028516) (lf 1153022670817132582) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 8412697181293080428596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971973) (lf 9298239996915272777818) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326245) (lf 5903651735997144842254) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253511) (lf 3424613) (lf 828743701471100948) (lf 1253511)) (node (lf 26941055082509) (lf 963864884029325356) (lf 7674737355146901635140) (lf 26941055082509)) (node (lf 62127843418129) (lf 126456320278606) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194661) (lf 124804502618132) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 1523847) (lf 6789122479731647971354) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1523832) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1144034165810479180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 1022425978875985968) (lf 2023651) (lf 2023651))) (node (node (lf 6107127827) (lf 119855693643854) (lf 8191237162221244547104) (lf 6107127827)) (node (lf 16980091067) (lf 16912449656) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 1035951066443415636) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153061709118619886) (lf 8560009903114404757516) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 55528894275619) (lf 139654083944560) (lf 7674728336952530599984) (lf 55528894275619)) (node (lf 5436416069) (lf 139650057306164) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1035953266674679908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 720654011879129102) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 7674674275065304383502) (lf 548883)) (node (lf 1324080283297005574) (lf 17047060524) (lf 7674692312553558081592) (lf 1324080283297005574)) (node (lf 5302214667) (lf 123157516910670) (lf 5302214667) (lf 5302214667)) (node (lf 57731273498665) (lf 1022405085738827788) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3424627) (lf 7305604289999667413014) (lf 11476770955)) (node (lf 130304812884109) (lf 1144034163662995500) (lf 1153040265822011472) (lf 130304812884109)) (node (lf 6107603027) (lf 1035947773545726042) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 1022420479841370138) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 98961684070407) (lf 8191246166121964421146) (lf 1220629)) (node (lf 9002857884217955877012) (lf 16107044942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687640) (lf 123151745450062) (lf 123159866687640) (lf 123159866687640)) (node (lf 16980549861) (lf 1022439173821022268) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971266199692) (lf 17046339591) (lf 1153049058693939232) (lf 87971266199692)) (node (lf 97322144410151951708749891) (lf 139650460450868) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 12986944728738600452128) (lf 1144034166481567830) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 1153029266142167052) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3490133) (lf 8560226076996030562318) (lf 106501)) (node (lf 3825541157) (lf 100067101835308) (lf 936849883737489464) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1135026965079621722) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461640) (lf 1022405085873045518) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758472331) (lf 3506557) (lf 1153009475603660822) (lf 13758472331)) (node (lf 132503030833297) (lf 123157382692916) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974708232082422267924) (lf 139654889685116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363537) (lf 124805307924512) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 819738705199775878) (lf 112162669387852) (lf 6494001599448057430048) (lf 819738705199775878)) (node (lf 8120639541) (lf 131955757547606) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331803290) (lf 123153356161102) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496543863466164280) (lf 140752723689542) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 221207) (lf 139652607565914) (lf 7674728330355460833316) (lf 221207)) (node (lf 97926681115943860034904068) (lf 139650056962100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564843680) (lf 9298167939321234718810) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227925) (lf 5903633721598635327502) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3490139) (lf 6789122476433113088020) (lf 1630343)) (node (lf 3020251171) (lf 8412634126500250615852) (lf 7969930291925018607676) (lf 3020251171)) (node (lf 61029271347279) (lf 981896881435787340) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941675) (lf 1022399588717477908) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 1008900883591462956) (lf 8191246163922941165590) (lf 2214731789)) (node (lf 12282388643) (lf 1491064) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 139651667624012) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464106941382832) (lf 1022413883576811558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10268893333) (lf 1008918475777507404) (lf 828750298540867616) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 126459138850916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 1026938369496236116) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088509751603462204) (lf 140753059471464) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2885984291) (lf 139653278638180) (lf 7674674293757002055728) (lf 2885984291)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 1144052858447954010) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 7969687072256372719630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3359079) (lf 7969840197942238478356) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 94566053740588) (lf 8191291225207982391364) (lf 90673421184014633310388236)) (node (lf 101553901350691461164236816) (lf 17047175246) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501029) (lf 1022407285433204758) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 1089620) (lf 720660608948895770) (lf 1204243)) (node (lf 101716973740197) (lf 13690896460) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1144037464345411660) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1044959919931719728) (lf 2056403) (lf 2056403))) (node (node (lf 12550627467) (lf 17046290437) (lf 7969885240535582031904) (lf 12550627467)) (node (lf 16980091053) (lf 918834391621926964) (lf 16980091053) (lf 16980091053)) (node (lf 139653010940122) (lf 1035953265466703956) (lf 139653010940122) (lf 139653010940122)) (node (lf 141304359002353) (lf 1153011673955860492) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88253503491431971867082756) (lf 139654889177095) (lf 1153030368069730352) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 117660227911766) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 1144046262049177700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 6789140487533087719438) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1153022669206519822) (lf 1335429)) (node (lf 127005875314855) (lf 810742496564248620) (lf 8560136028093227171896) (lf 127005875314855)) (node (lf 14698520779) (lf 125356540198996) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 1022420478901846028) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624270987) (lf 3424633) (lf 8191048005539336503318) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1144039661221216300) (lf 1153049061915164752) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1026943872825852000) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 1022435873004388378) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981044251920580612) (lf 1026919680013271092) (lf 8191327230915257237530) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 14362001492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1026938369496236110) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 1022425980218163268) (lf 8121147495) (lf 8121147495))) (node (node (lf 103364831641740) (lf 1026938369496236039) (lf 792723700545093668) (lf 103364831641740)) (node (lf 13624729795) (lf 8265060178308352278580) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490649) (lf 1026938370838528086) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293449) (lf 1153035863212032012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3473751) (lf 999877188910809102) (lf 1155205)) (node (lf 7046897705) (lf 963872586382098476) (lf 8191327247407931654200) (lf 7046897705)) (node (lf 130306155323589) (lf 1135030263614505056) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110232232) (lf 1022418280012775438) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7527046280383705464964) (lf 8926167047) (lf 8191147084731138834454) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 138550545711156) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 1035940071326990412) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856689) (lf 140752723378208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870385950048390) (lf 117660227526742) (lf 7231916398394055458848) (lf 963870385950048390)) (node (lf 11511308765289616048152) (lf 123159932829786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555817037) (lf 125352379449422) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024123) (lf 1044959922079203408) (lf 1024123) (lf 1024123))) (node (node (lf 778267) (lf 1080987064931844192) (lf 1153040262869221412) (lf 778267)) (node (lf 918844288368394372) (lf 1026919677798547508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843875) (lf 1026940569861783642) (lf 843875) (lf 843875)) (node (lf 3162391) (lf 7231799294908138962958) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598023) (lf 3375457) (lf 8191075026037589147668) (lf 598023)) (node (lf 12550758563) (lf 1144026467081486380) (lf 972880879779774524) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 112162669264972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 1022408384810631188) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 139649519812613) (lf 8191327228716233981974) (lf 5436088337)) (node (lf 1482805) (lf 1523790) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 963882478497087564) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 1022431475763118118) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1080976068271767559) (lf 7674692299359418548256) (lf 10805780629)) (node (lf 8389107765) (lf 17047519332) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 139652338729044) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 7674512144379207122956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11208532131) (lf 1135033558995271782) (lf 8560118009296671146032) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 8855464075059188760628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 8855473106447699329120) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162419) (lf 1153006176531857422) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1384593) (lf 3506535) (lf 1153029266679037972) (lf 1384593)) (node (lf 103915728511147) (lf 8265105209906579554348) (lf 140750642446404) (lf 103915728511147)) (node (lf 123709085556881) (lf 138550948364372) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389500973) (lf 1022420479572934678) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 15301640199) (lf 8191093043734633545754) (lf 1812127763)) (node (lf 103916265447573) (lf 125358016593996) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 1144039663368699980) (lf 66526426865737) (lf 66526426865737)) (node (lf 9224480056518695862450) (lf 1022424879901212728) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983751221386) (lf 119855827861588) (lf 936836689597956128) (lf 981886983751221386)) (node (lf 499745) (lf 981884786405228596) (lf 499745) (lf 499745)) (node (lf 53332690051161) (lf 139653278367828) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304291885296) (lf 792710506405560332) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413499043) (lf 12483657772) (lf 8560226095687728234544) (lf 99517413499043)) (node (lf 14564270279) (lf 126456320933990) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 9298240003512342544486) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7305658328797149446158) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 7305793436785970806798) (lf 1204363)) (node (lf 8486322021408760414342) (lf 8855247897879028072492) (lf 882806688208945208) (lf 8486322021408760414342)) (node (lf 981896882577490058) (lf 1008923976489762902) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 66528037642281) (lf 1022435872064864268) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3539321) (lf 6789122477532624715798) (lf 1155085)) (node (lf 3288703017) (lf 139649520435244) (lf 1153043564893814872) (lf 3288703017)) (node (lf 981902380672499858) (lf 1035953271103864932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856913489) (lf 1022408385615937568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957909) (lf 139650056749061) (lf 8560289133987883630618) (lf 12147957909)) (node (lf 828762948696850582) (lf 15435874388) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 139652338729038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783959) (lf 1022439174357893188) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612443) (lf 139652338728967) (lf 6936804524210208047140) (lf 6375612443)) (node (lf 1613893) (lf 1144026467618357300) (lf 1613893) (lf 1613893)) (node (lf 141302345490593) (lf 9298239994716249522262) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244301) (lf 5534689832924518449166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3227993) (lf 1153049057485979662) (lf 1105927)) (node (lf 15637749927) (lf 1080966176693944364) (lf 140749837140024) (lf 15637749927)) (node (lf 1062963875027697860) (lf 126456051990630) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 892971) (lf 1022431474152505358) (lf 892971) (lf 892971))) (node (node (lf 79174434898054) (lf 810742499986800684) (lf 7969822184643240591382) (lf 79174434898054)) (node (lf 3557187619) (lf 1491022) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 963882476215369804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419314385) (lf 1022420480512458788) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3825410071) (lf 12483338360) (lf 8191147090228696973344) (lf 3825410071)) (node (lf 101717040857240) (lf 14630715482) (lf 101717040857240) (lf 101717040857240)) (node (lf 68725718605901) (lf 139653412601934) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056411) (lf 1022439175700070488) (lf 2056411) (lf 2056411))) (node (node (lf 778255) (lf 139653009899527) (lf 6789194543922755797030) (lf 778255)) (node (lf 1026932878649892996) (lf 139650057011252) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 1035947769116541018) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 675618015605342222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3490145) (lf 1153011674492731412) (lf 598041)) (node (lf 26941055131685) (lf 1008900880974069804) (lf 140750105575484) (lf 26941055131685)) (node (lf 53331750412365) (lf 117660227125326) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056363) (lf 1022424877485293588) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 12080685108) (lf 8560289131788860375062) (lf 11879456911)) (node (lf 33538930286629) (lf 15033909344) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 8486484170782192386124) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056437) (lf 140752723427366) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 139651667558405) (lf 8560136014899087638560) (lf 14563942553)) (node (lf 103916399665325) (lf 17047535718) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087631) (lf 119854821228628) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953199) (lf 6051252709085342334988) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013854883) (lf 131949449314309) (lf 846773493143404592) (lf 12013854883)) (node (lf 4899528773) (lf 1035926878395613236) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 9298240000213807661152) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 6936696425724523053070) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646761) (lf 3285391) (lf 1153040261795479572) (lf 1646761)) (node (lf 103915728511141) (lf 9298122878036193493036) (lf 1153035867104346182) (lf 103915728511141)) (node (lf 1080987069898653896) (lf 1026938375267713110) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177933) (lf 1022435872735952918) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 983045) (lf 8191147086930162090010) (lf 12013707411)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 1144040762880344140) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 138001058070584) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094669) (lf 123154362794068) (lf 972865486616985632) (lf 10403094669)) (node (lf 4094107697) (lf 139650192015412) (lf 4094107697) (lf 4094107697)) (node (lf 53332690018337) (lf 139653412601940) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304157569248) (lf 6936804511016068513804) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 125906229469349) (lf 117659287601196) (lf 1153040263674527792) (lf 125906229469349)) (node (lf 15638012101) (lf 981896881167351884) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1144052859253260390) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 6936768483318561112078) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p38564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x500e920838523195006129836502f60a5a9ffc04b009a0ca27f0cfe1214606b48745361a1de42a40d68fe6914f4d84453492d925a151c49953fd8e0619bc3a3c7370e8d23161ac88c48fa322243e853fba35a41cc1719218a7f300dc01e847508914fde0e28eb6a7eb103495b48698b32072a3a4c7370e9109de13b86629033222440c47dd85ce21a444487dca7e7195c36653f187da4f3a9f7c2251db94f3e9e780629fb3018c9e780aa9ebf01b403882b09ea33d7c01b803b1ea2033c7ec4f5f806e00ec7af53ed8d321d9a7afc0c9018e3d7a9f5c6970c054fa692191a70b96488a893c03b007a449c8a985cb228d4f9e2a092cc908f211c45988570b1521ce995842a902f21cc44c8816a7cb0b3419053e38ade4f860e2918ca7bf2224434479391221e4c03153dd88da4ec69d88062a76f018c9db81eea7b71c0c33785b5061a0c2c0f183530b9e1d1c9ecc867113222aa9ebc15301011ede45087b6a78305749e047958f2a018a9eac83d0f5b228c3d653d387d214129e8c06301464f3e3ce8790a79714e49e553cd897a11544b24cdb9ab2151c66d53cb8a7e14f466153c9a792153c2a88d1ea79334c42ad8d929ac3363c2aa8d2899db35849e48ced0a7635aa9e4c5350a6e33326b0cdaf19ca15046b053c788fa0202447c899111e1b6a41fc891107d1e9e45087a6a66b1c6c25f93350bdd4f1640f879d91461e729e1c15f278303a404053bf81d602029dec0b1052d4eee29c8d5aa7730e7c25553b78f7e1e423cac795022e21fc3d8532180c64c8442053b580c611bc9d8d3b10f254ece41f93b1912220829d7c2af01011f0644887c0a75b273c4e88080a757058404053a9a56e1c1431e8744a74f0ca4190810302a604c29d2d3870a62198c24e849b04aa4e8e128802aa74303ac0e5807d090d0cfe1b2833ea73f0b541699352a73b1cf438e869b0ecd4e6e2c78485890a211a9ccc631272f03a40e553958c9e192c323887d90fa1d9a41ac8991069206e430881aa72703b40404875911221d29c8c8590b194e3e248854f0a354e360768489271701fc15d478d908e07143c688570b1d4e261b387410eb54d8645488588f0f229c3c3885926c120564598814a70f19643788530a70b0f142f7538381be02fa9c0c63126ff091c1a2535787fe020295ac74125620d3c95a82d305aa4d5a969c7410eb21d6c37292d2a6fb4c8403152b18e82198412b825925614dee24884c0a6f317ec31a487d8dd60d22322c87d0c894dde34c8764a6eb1c7c3b253558e821bd416982d526aa14ca9b8c74126e214b29b9c74102e614bc296866126e31bd41a8536f8f0e229a9b6c4610d4d4dae340936988ea11129b2c68d26c94d9e129836526cb02d414b53639166211a9b0c1c50b1d4b2e3a092ca90bf1a643b547898f12217a287c103026d142e27784c089d3142c03e850e856f092415842b3856e01dc15944e389d21ba427145f38b6e17ca9afc70517751d3e33a87050e9d4d763b78766a6b708fc11c85e0a6b316fc2e1821c90f71e3443d8644909f1e244274849915221229abc41d26ab106c015535388321054015535181360e6c085802aa69f0a94352534d8c1617c29a5c5c10b8600aa9a4c8ad1023222440853478d121d6a9a2c6a52687229c4548882a683123c29d851aa67f0a94353533d8d0a198a99dc5bd0e1e1a0c2f053398b7a1a1c97b5337913221ca99ac875111220da999c0e505714cc605a8298a65f0554097532d891a12fa329c6550ca614aa995c84711662032994c16106894c9e42388b311494c9606180c1003e01d4098532381f6048210dc04d04354c8643f8794a63f0b4437b810706454c761c883d48bef01342fb821c862300ec11c81d7040d0c1e18386e506214c6e026823b04354c6624a852c81ff040407f86f6a62f0b1c1a45315825e1c9c0985313858a0c8a988c3f509054c3e26284cb0ded4c369869133046e4502986c233046a454a985c10b0a4a127a984c03902b20202983c5fb07f24bb22fec5bf0bfa198a982c1d704094c0e1228634a5ff013c97f5301847608e414952fda5fa45a41f3917aa2c7458c1f083df22c9458e8b683e722c54bfe1cb83d2a5fb0fbc1f59164a5f74ab41ec92f987e60fd421f52f78e82094c33140018016000425383a8a5eb002c00084a907514bb602692eca5e7013411e8080a5e3149c33152ef882e198a976c21f00520f5a269c4d909a61bda975c04f07f20202974d18f0d4245f2973c5bf0e7a1c7437b52e582f205f418752e3830a062418747bf91461efa96fc23925bd4b860ae81caa5bf01340eb821e9003228440052dd88e2020296dc73b0d061c3c3ab52d98806020296bc0750a191216459885688ff11fc03c8484a55f4abc29952d588be163a960c5b50e1619cc96052d38c9e0d22968c2c7061d4b3e423848f074e1e3441384aaa59b13bc2c545df8b7a177a965c34b069a1b94327875ca5931c9c37b52c7853a09c2962c73f082e14c23f7c73b0d12105c3ae86e30a611e2e3c587eea5871c1c33b835b0e8d4b060f685d0a57f0ffc31b433f84a60d3219ec33f00f60cf295ec6fb0cea1d1a95dc4f30e324ae6380832f0e614ade39c848f0a7a146a95ac5310dea0d3a959c54109554ac629892af8936127401552ad872e0f6a955c7210ed918c603a807b057518be317807f0c61) (ReplayFast.packedGroup 6 0x512422f9439115d525645794798f124ea2a33c67109de1c242468541074e12ac215881110594ade37d871928ce13c495b83c1109651e430054938d361c741fb9491880a1802a47c69b0e3a181c300823f0c7152360e485b2a91704bc00f80c2a913405c81f872b2069521e11f821aa90b040c98a5483875252063fb8062a8ff13c425f547d910e1cb4a3dc833112551e641286090e5945ce8c19173097642ba1dac685076a177aa2cc68328b14d761d3935ca8ef4dbc44a5475820651ce0a9812ea8e3058428a546f849618caa36c6fd0c1a1cbaa35c253069d4e46125863690ef14e42778839911a4e4240dc361069d116e206849110e221dc424881b1072148c22d81ad098551a63c887cf041d519e24884f1256e12fc41a884aa8cb517428f54638126030aa30d18f23061cac8aa5403a8064822a2fc60d261719c4985535d8a764d7442a545da64e1d32446c84926de2232959c3a709de123438492b2a8b7049c3db8784a8b31c3c2ef545781264e0aa2ac093017d21be29b840b10dd514e29b9432a8a312142c6544f8b9a5136255944b905e21aaa24c545288f19d43a254458df6510e33a853f286a51069938744a87f0384060543d89ea14d42c5543b8336163aa1cc7890b154b362a192cca86f1a243aa5435892214fca19c40b0a3550c638786830ea94f6e7f681a31f894f069c7936310ae4ea60e2858ca74f090410553a5849218ca9c7c48f270b103428d535d8956202c4255341820604ba99ac6ff09ea1cb2998c40b0a3d4c962b184950a554c2e1d385cca5f719bc3a652af849218da7ecc0df018122ce1c883d6915313c4396485588162152451c02f1fb1228639b93da91331cfc9d240bd809202f244bc5b7266922469ff93a6911b1cdc9d448898e7e4aba443c71b270921f639e887c90ff013c97d4879848e4f02437c739271d219e025932490cb1a3499848618e7a4d7242ac739268100061f4800090a7131498545cd8b6a173208ac031022917be2db85ee83e300cc0f841ef806607ba1d5c03507550ea601a83a8875b00d41d640a7805e029a054c02f0151028e01780a2814b00bc05240ab805e02aa093c043024d046601881188177010405d4211808a0842107c045041d046e018811a875f00d41d74213808a084a08bc031022d0f2602383c88797011c1e543c7808e0f1a1e6c047079917c62db85f0905322a441448459152219236dc8b30db51e66459879883ab22cc0ea4833916621ba411c8b31065004643f80108ff721fc3fd47cd90fe1f323e1c87f0f851e8643f87a0900f21fc411480590fe201a3c1c8910f051fe644887f88f5f22443d747f1912220123efc7f10fbd1f4e3f887d2871f21841c7483990c220e2417c861105d204e43088128c8b2224322482b9112221a412c899112d1f6e44c87da9017226441547ff9132219a3f2c7e510a51fde3f287fe8feb1f9442247f38fca20923ecc7e510151f5e42a88788fab21543ea47cf90aa1f3a3e2c8550f891f2645187f68f2f22843cb478191421e023dec8a10f911b6e44686da871f1fd41c747998fe60e3a161c7d905851e5e3eb82c283ab1ef40ea40638f32018a3c8c79700c51e3e3c880628f0b1e3c03140118f0a00423c1c783002150be1d386710e1210bc04f8299285b078c2e8534d8d2216dc9a647458e6e1d123a6c7370e991d2e39b874aa57b1cdc95e451f8e72147a291c7390a45146e39c851a8a3b1ce428e45218e7214822e7c5b50b9d17462da85d0a8130124a04532f80964cba9f6c73d27d94e0e0249382a7d716fc9f553678d1a4d9a9fcc67f27f10cfe3a0833e90bf1cf442f53778e7a4dda9bac73d26e94c5602593148bef08ec2fb542b8472086a9adc5bd26b54c8e01c9322a63b013c98e450f8096143a9a3c73b268d4c6639f9318a62f1d0498b530584724c12983c23f260d0876026821c843f013410f43d7809e0f5a1edc04f07b50f5602783d487a7013c1e943d9809e0f62956c04f25591da639e87688ecf1cf43b3476b8e7a1daa3b2c73d0ec91db639e876ca5571cf49554221809a0882102c03b040914be39f852e8a5b1cfc29643518e820d42299c73f0a6514ae39f852a8a631cfc29847598e761d620f0c5c303c10e762e0839c8187012406146078b7e181a098c04b026104ce0258132826f012c09b4135809604d2060c049018102fe02480be816f00dc05b412180720482097c04b025d17862de85e08bcb16f42f246058b7e1812301c5bf0c0518062df8600840700ec101420b8076082a103c03b040d082601d8208877300f41dc43b7807a0eda1dec03d07790eee01e83ba877f00f41df43498e820d221a5c74106950d363a0834c869f1d041a752c38e6e4b0a2f1c5bd0bc5179e2de85e68ebb1cec3ae475b8e761d6a3abc73b0ead1d5639d8754a8170124a0554058e6e50129c3c73f270d4d6602693589edf09a41328f6e8f031e0400854298b321432a13c0d501b2452aa12c385231d508e0cd9006817b02f404a80970cc5508603181150f5a1e42a0fd03f0336448aa0ecb63054a2832a0dc3d70b820e6437b54198cb6096412b86f7282f125c24c802aa82b458492a858924b5504e32d8659013a4d2aa08d16124320e148f2540f8736107c00f849ea81b065c0c8808d016d502e0709409812e02faa03c67303da09b2a02c7391b9d)) (q (ReplayFast.packedGroup 6 0x54e63a09538aca7158c98c56518ede1d5ab0ec673065e07b4b0e564f8c161a449a7564d84820ac2b25c563295d5926b0c872cac8f1cb4a3d85eeac8b154c9d456438e5e59064128884ac7f0b341a4534f8cda4d3ab1ec42b08ba1b1ab1dc69926e958e6a5683b707221382b1bd3df109958d62e6842b2c67204c43556318aca1d92b17c245041558b61ff83beac570e7c21556298a724e1442788af0e95589e39e87212c4b0b1437b56238e4a1bdab10c56309c121164228882ac3f184cb0ec5cf2c321cbab0dc6130b9958664228894ac2f057cb0ac0eb0395584e165811d0615584630585cca9cb094ca72542d873e50b2b07c173092a4b12a81c6872a05546e3a0951a94e3150c382874494d3583cb088a690a7229c2b08c5350a862a32b07ca6b150614f4549560d85c607bab05c107020a1bda224c6470caa110a220c4490c9a1102b04c2d304ae0d3ab03c3df0716045caf283a8ac0b000c052434182a608f418a8340ac0700bc0698784ac03174c21b83b88beb17d41ea55ff8c9e1984222400180020292afec2f9024157ee20286350bce18dc33d8634abd71c4c2f347bb8fb21eea867c0470086433a3eac69b0ed90aae3c887d505555786af095eb27c157e62c4929eabef0ea43fb87a4abe757cc31b55eb8ab2576caf5557580fe55d2afac07f2be701ec286555180f65542af8c00d041d57beaf28116abd7155c58255e382be072aaf0d5ef2bc65784af555efabb615d427455e3abb615d4af794eb82be53acaf155efabc257baaf5d5eb0afa15e494e55efa52a4a7c2c192a4abdb0fe41ec55eba51e15dc94955e98c8e195422255e780fa072a09fc13f114557963fb87b4abc7057c28955e18aea577e34e93a0abbb1a8495455db8e3e1da2aecc07f00ee121a9a2c6692689575e1f28792abab03b424395d380fe0ae2ae8c6690e0e0d5c3a355cf8c9a198414955cd8d1610ee388875c864f10cc21d8662863f0c9c375831eab33051c07884bb024d036e06d95988213042437b55cb81c202faae4c1db040d1ece2ec82068f47176c31c405f80be017403081ef0f8a1ecc3d195c7822a002405155c586320c4c37b55c386361bdaae0c7c50f4556fe3e0879f014556f6aa98116ab77176c1dd55b981e6045aadbc4db07a556d63d68116ab67025405f55b18f8a1ecaad7c6870cc609ec2f055ad87220edaad5c5d7077556a604580db017d569e37986e7064956961208206a68b4d143a255a386160c3cad0c2430409567e38285430e91567607492e0a6af00f49ab559b8bb60efa521c3551485566604580b69b5736ac6b385391ab936ae2a1853d1b55565e4148894ab2b1c64279854f097d564e1ac8a36ab234964927858122b1563e36d8892ab1b4f642e6558b8196032489c558982b20bdc1a2558781ae03347ed5585844e084aac1c3ed1e6d56067558e7d034238faabfc159061d3b667938ed90bda3d023ebc4a5022d18863c887d70c4155f603b8075068955ee0a98342aaf344f48fd858923e555de04580beaaeb01f41a148b387e622caab9c1cd03dd55c61408204aadf037c1584a798cde19dc53c556d86b20d5c508556b807a00dc22155698e820b3496442eb84a60d320f2c2bf03ca0baaab3c48d095955960a88134aac7037406055618fb60ba2aa1c2cd0645142e27795430a15557e37d8748aabb0b34a9e953eaab70d2c1a686eb0cae1d9aaacc2cd0695555e277858caaab19c4a9155538f421ec2aa8c0750571553e205842eaa974df4aa5554d979e374c0f68a90aa9721042805549a8320d22053d3c5014d551e33a874aaa8b040c09855438b1a208c42b554184a60d941a4553f8e421d9aa9ec65706a154ee3458756aa730b3437b55378e224b42a9ac4050c7154ce0f6870b0b9d54c63828748aa5f1c443ab5395a9e24e543ab552d859e0872a95c7130ded54a606780aaaa4f07b41735525891e1472a91c3a70ba15486100830eaa3f0d8498b551d86c253f2a8dc2c728324c5aa8cc36504a61a3497b86f3069d545e12082b8aa2b50641a754ef8ed21dac37594eeaa271c8c37b55118e26177aa7fc7070cee53faa87c08b0055543633b8744aa1713c4260550989e212aaa83c67528b954160a7812eaa0708042f055018e46180aa7fc35b0e9953f6163834aa9f704dc2878105069553e636d88a4a9ef01fc03d85148a17123428554498df65122a7ac661052d53ce0aa8134a9e31b74372876729df195c1a454ed82be1454a75c079039553a6993851ea9cf05741a154e584022192a71c7891139538603a8488a9bf0b1c185546b86ca51aaa6ed0d7034240caa6dc151025d51fe246947ea9b31eb43c754d78402535634385e6a9a701d428a54d18c7a1d12a67c3630eb953360b992b4a997105ca5454c982e64b12a63c68b298b0dbc3ae54c3891a12aaa60c253069152fe16386f6a97b1c142778749114e1632a5dd3b108d552e619782e8a96f19bc3818744a96b514443754b3812a030aa58c253262d52be20b852aa95b0e541db54ab8e3a1a6c3b254a98d1a02d422254a78cee0d643a354a58e1a223aa51c7f1104152861e084bea93f0e9c3388709091a12ac416882727be208c2e684bf293318241e08600a6b748ac25d90c48c0b1804302864726b6526410d549d83b6080aa4dc82f115d52660eb85e0a92f0e441e954398a8a) (q (ReplayFast.packedGroup 6 0x35ba4c1c5bd0b7e26244c1860d13095ba6170814502295b9e2008514adcb20ac4264d738b7e5b946b983a71a0233ee3058cfaadcb184c3068cf9074e35e2b63d6c71e420f9c79b53efad964fbc76556e385ca55cab70c6c10c5d5b7e0a581431cc95b7618a821eadb700ec01b8298adb3033cb6bc08701455b562de85c32b495b4e0ad8514ada303640658e3ead9f0b945db56cdad9a397416f8e54ad9b0b841718ebeaaff0cf4abf8342ad9708c41158eb8ad9300d40198ec0ad8f0fbc1f58f18a76f07349db56c1ad821e3ab62c0cf01ae3872b61c7930f1e1e7cae3c7ad2b8d5b063d6811a9aa735446a956bf81be0ae2b5ec2f91e7d5aee79b85891e815ae635082aaad6f5adc77782271db95ade11a822b1d9d5a5e1fb9696ad6b398425d8e4ead6701f403f8344ad633cccb57c6a11dd95ab622584b71a1535ee2d387549ae716f42df8d8117c735cc3058d7a97bf332c663860d1989077e25b81de97b32f7c5ec860b17c52f765eb860d17b95aae2de85bf049618d403e83449e7f16f42e18f3e9baf5aac6e886131bad5aae30686111ba55aa62e58ea6ad4f054cb524d518b7a16fc6a8860d1a9d5a9637386f10b7e17041ea84e6ad4712a45db56a19e9e3d0c3958f02aaf75a7c757957b1d595a7eb4f85890b0e3ceab4fcf330b0a3cc2b4ec5bd0b860914103544f8ce20e9ca27569b9e46129c7a156998b7a17041dd56978b7e170426483d6ad2b3d0c79c85891d6d570e1fd83b8aaf7160c755490f8072243aa81cecb1cd20b8c780537987f60eea990cf01070a3bba983cebd0b963bda812ceaf1dfa0e147764ffb82c20204123824305293fd607384809e7f090c1034e838e16172c1734e4d9d463a741718e5293933adc78183851de1261e7958f3f09763a0a4c0c23b0439243e07e808d269522de3b79376916703b4243480586de17fe387875c89bf05c40b6802a89af1c4ca81434187f22722029c04300a63f12182d32109fd077e1f6857d08960f1ca5184688267201442040578d0e177a029c0451ff6011c81481df00a60c5480b80570e26135c81a830507f20fcc81f813320490c1638980451ff6011c814891d204a272481f81338e5626044c38ff5094e0c147d54057808e40a402b84d72069015e9918fab008a3fec0298315202e077c02390290266129c81283f300ad04ce0228ffb121e0b8c7fa83110bb240fc395898680af4c8c7d581df008e40a41c880571239014e0ef8047205204cc2679035116639347d58053204a0e4448e871300af175c2ff903e80a739347d588b3008e40a409984cf206a136c81e84b5008a3fec25388b700a6243c02b84df0b8a0c447fa82e30682405a02bc04b0afe15f47f6903102a203ac04092f30472405c1718ff480a7129c81e84b5000e0014029805705ae04643d887b50ff61fd41d484ff084215d42bf857d1fda40c4976c0eb090139364598047205204cc267903503be01147fd9323060a0bf43898ff5202e24748128981207e272611f937893031cac2e589c8923b0e441dd48b3808e40a409984cf206a136c81e84b5008a3fec1e783f907ea0fcc96f903f206240947fa857d0b96137c251903889bf001c029805709fe0eb417dc7fb108104ce0228ffb008e40a4983903f09be40d417d807d00fe0fcc099902501f63eac25389870e560d0c80b42fb89be40d40239029008a3fec983903f026e077c01380fb1f5617fc38983bb204a129c4c389810e56172c80b82fb1fe917fe0ef80451ff60d0480b872b130e247425382e3204a3fd42ee83ba89bf011c81481550635077e023902903be135e0aa84cf06370fdc28841df83be3fb40a880451ff6011c8148e4d1c960c6c26b85ff2c1604ba26bc0451ff6011c8148e4d1c96536c0138025020a087c26b807f07ad0c6e0ef8fed02a201147fd804720523934725831d06360c5498f84d70261077e0228ffb008e40a47268e4b03be135c45984df062a0dec80b44df808e40a472581df1c9a01147fd85ff2c1604dc26bc4d709be1bda0efc0451ff64bb418d81df2b8655ec80b55c3870a4c6c80352ed847608f48038385202d265e3d68114916740d40228ffb008e40a47268e4b1166409497692df260e3fd42f2903f0b9626044cb84f113914bb6976831d062a4c7c09852ed80fa01ec1eb92ed07320c74ae15693847a087ab48d3152b8604ba991c14f26455a3e0eb8202ab2b1244aca568d85a6095c1a454878c0e521c300568b88ca118c57656898d0a0ecc2f356878d1a0a62b0dc6fd2c353e2e7c591ab04ce4782b42c0e501da110ab41c67f08f2038c222568181ba5152b3fc6bd0d66198ab3ec4170a5d4d5637a93549113198412b8259111158d61d39634acf7092c0ae8344acf31dbcb1d55078a7213d441c46d1a86a14fca8346cf8da2191c36756778cfe11d436348878b6e221ab3ac1b91fbd59ce0a881308a4b1bd429292b106a159c69938520acdf1d149939384acdb1214a1e566ba94e4d0c9a756698e8a51dc396543b8e4254e222cc463081a1a4c33485390e8a22b445288af10324d8c3c484592876147ab33c5ef0e5a0f0427684e0accb15a43b65663ac821a8ab30d13906f2452ab2fc3f507b151f634985b70c2251f2b2ec1530269596e456882b0d454d56299841d26a9596624a84e0a56b149495a56578d0e0a5ab2ac6130e59) (ReplayFast.packedGroup 6 0x5196205853f28c9590eb2186a4a78f11ec9e349858c262612a8ac7412a2955263a09548afa31974bea42fb87d20beab94c0d32e5114060a38500ae3f0f7cb8f40a9844a02a2048c159012120e629a8838ac531544b14561d8e165872ad7c5bd2b5d116e2af845aa97b150ca5e54198e825062a0dc04f28355a261b49688a9871c14a6157918cd25e42109c22b042556d69ac95b4abf7092cafd55f3880a57ca22cc55908b121de2a78876a6bb1c249ae54878d36521abd7c67d2fa15e261f897aea77f012c9df570f86de5e22b7bc1452e1d54ae2de952aadc70894b71560d82b25bdaa72c143022d51b6117960c911b0d84a7247998a7a22322ddc71728d916e62dc879883ab16ec0ea57dd87fa14421c7c5b9071d20163428804af8f0394be3575d848a5d72b00c4032c0117d61fc85f488770db421d578786c65e1a3d9c2450f655cae0af972a85df090c17757db829e5cc2b8dc5952e351e8e12287a2ae330ffcb8c52ed8b464bb2ab9c2252ae5586e333961aaddb1924b7655fd82b257f2443c695110d56de1fa95b6ab570ffcad55571848255c2ac5c0cd2b15561e06c958690c31a644304853872a214abecc72127d956ce06f95b280a70104029491d87e62472bebc3fd2d311f5638e87d4a9af1c4ca6b542b83ae50aa98ec3f326394c1601d9304a90f1c74a4357d58212026c0bb57a58342069480942cb85965e92be9d353273e05ac1a753d582ca51aa9d1c14727a9226605a85bd082e2264223866302da05c41d993a2afa30dbc3b7875aaf9f0dbc3ad57cd8c560ed2b44c71304022194b44825504a200ac165811d061d54be1b785fe86d70daca9757cb880a14529d5c24727555f261dc8023016d5f1e120828105755f161208202af3b160cbce57c387da03643c257c188021442bdfc6890eb95d761ff975c826712dc2be97bf026613fabdfc4b708960f1abdec07f00f20a04ab88021016d5eee02181410f255446101951104095ee603f807905615ede00580baaf6b0384a2a559b87fe566abd9c2472aa20d0a3ebc0f3028e1f5abd8c6810d955ebe0a6872b0a09001e01a87f90f26001c1d448518f422142bd6c42109015eaea47862eaf53191c32b8292a5b3092496c57a78136026433157a5859200aabd1c02904095e86070848082eb05d4015579f8cea102c29f842aa77f05449df579d87ce128c21182fb85f60ea2bcdc71f27d952fe3a094beaf330d5c19793fd28ee51b2bcbd46b25ee5e560b7816b2695530e2a394c2af2710242155791854a529c9a186a6af1f0fd41ea578daf1a347c2af8d8eaf1b15842ae8d28af171a6c58645ff8d0617fabc4d5410d161b943ae5787a62e1c44327875caf0b14bc29884950ae15e0e0a897830262127429556118cce5842bc1c1512f035c0caa28530aeff12542b4852aa8fb1c6c278947caefb19fc12486c326ae10fabbdc6970c01464e0f69192912f0f143068896aef3136c0985729ae4e112cb945777a6fa21042815775804e0f4abb9c5cb1a9d2f0639582e3178104260858108aee3109cbb6c0852ed95dbe03d807703955db606380a4aed709ec3315769806a0f9c9be576787ee0202bb2c59d03955d8e21080a4842717b4109542987ee057c2649428a79f021c06993cf2e7d5d862cb84e8aebf100c34386b50c71588e00f80be8537057c28a42918522193c14d47bb824e1eec1e555b5804a086c10e82d12c45140628095b510795d762ed863485f70bec27f575b87ea0f4abacc16106855d5e0b0972caeab0ffc1dd575387f20f5aba8c0dd017d5d3e1018057040d5d360b0974b880a1442ba4c3f907a55d1e1118344932f265c401552b858a54aaba2c027071204c425a83c6ae870e441f983b6ae830ff4286573f81a61094052573d847e0c82b9dc0d3084e5ce604380a4ae53208440f87f10f3a5ca41f083c6ae6f092c040573582be03740e55733ac1604c2b98c0fb02615cbe3908768ae5b092c1a2572b8802168c289572980160292aebc0472bad006e00a801b01015c9e1f0844b08d1571e3ce95c6801f003c00484292bee0292b92c42901495c8e03a80790a294bb620092ecae430e4c1dc571f808e0e2ca4142ef85de081a17ec24b0c69024609082f105fa1bda047c08f0122198ab8ec4cd2e2d5c6e2008155099a1432b8cc5db077156ee1ff95baad1f08e4b47479580621e52b8bc1552a895c5601b80e30101029e1f380cd084a0214053846aae2710042d08488ab9b1bec3a353cb86d65732676c3950779336e9e58ced19b6150c2a28cc0a7974f2c676571181e6570625496068867039c2198091016d02a605495c12ae55c3e07982e302291e8e1ff87a28bb31764188570d82aa13340985469839a0114a3442118f9e0842b85c07900ee0eecb84c029040d5c1e0799705828e12949eac11727aa13fab81c4d5020e04c2b80c103265d5bfe01180bea5af01e496b41f1844a07340f856fd8496090c2f056fb890e1204b7cc67f088d525e1f99496adef0bf41a252d981da4b62b7ac03507d24df272bce570bda3982b79c4bb1d0d4c06980821c9deb5bcc77183851de95bce1c083831dc15bc6049934aaddb196cb7656cd80960134ad34e5bad9a3af477a82e51cb55bbe0648e3eaddb0a64b6a8296add71a8475554c59ca6051c7564d6f8f5620041e449898d161b84a6249858c22)))) (q (q (ReplayFast.packedGroup 6 0x1184bc9589da896174234fc3a70e1216d4205853b0cd64f7c408864526161a7c215589b86f644f2be6c7132f99626633985ccb12f0da405a95ff26c958ceb19954eb12b0cec08f812b02c5624e40584b0b123125437b554f8a76553ac47c12b0a12058a168c2d1005522a637f88a8b01b60349a751f78dfe47daa84c48d2a11620e3499882b11b0e9cb0d55eb87761102257d5eb073e12bac45c6890875457e1bf838522bd12be37f85e1061a182408784ae91531c6445458899f06108c7c0561f80fa565e03d8638895f565c25747dd8cda07b4309961f0b9e1b5c3ee58878cce184c35158858dfe0e9cb0d944b0961620e23086a2aa571a4c3098667074e1184b0d8845908a1a8a0fac1f52a562baac40c10f032961fe318982883fb02d490e81fcafdf0b24bf7587d8d361c74301587b81fa0482c3cc3fd076d60ce29d983288b70f1422d8886b0ef1594bfe587586d21a3405a88652db6064c0ca820103ee169c08e94a9088210549a9921f80d60eea90ec369038e047cc1f5065a43a419490f5687881a14820fec68d0cae57a4b4396db03fa4b72c39d18b1fd606ec85657ef84a25fbac38c64d0cc20a62c37c03b006e0a42c36d5eb30ce1782a95c1f530d9535ea6b84d72a560e54c33586d8ee22ba2a85c7192a1561ae23883bab0d3535c26b986787fe0edac32c02702ed54863899520a5df19fc9775863b0763522c30c53b305d617e0a9972cb0bb01ec03a82b0b0b7039405b585982fe0a620fac1f50ee61dd45b5585789e2369ac2ac6790c89614e12382b0b0a305fc17c8290b09f429c0dd8fe4b09b461425291809fbf3f7c85081bb22b9612e1c1984287270e4c20f521da43e1294254921cb0930b34aa058479fce42a40dd9184b08b0e04c21d843219206a47da5843834a068480d5841af4a6102832d06309464192c20d151213e06ec7ee57a5af4a430c0d48fb2b07f02d40cb583da086415c0dd8fa2a9630d7ca5851eba40247f425191ea8a47123c2af840d0a454db6349936cb077157c42a583980ee01d41a14c458c221a925becb7d188960de296852f0dea19841a7583586aa0cbc8e64e019c0237b66f6860d1bed10f63098dfa886b10d421e8662b05f1c241d3982f3067123cc19542fa7be2044a17561f8cce587ac19c40b0a415c2e43282412f8e0ae4b8580ed0881609e29d9826b0631b6c431582fac6e1742c16c655087d60ae1c983bcb053091c1a158278e12199c309848f074e102c2e696370a4160961cf843eb047065c072940cac5758ac2ef582187260edac09c0630fe611a28fbc71909e21cc25aed813141d07d65ae81f50ee247da0facb5d03ea094c1a486e516d66076345875c83eb2d740fa981d23ed607e0ad8120b03b5a34bc3820905662ae45b28a0f16ae0a948c9c3552325606e11e821ca92301fc28852078a220c6ca484b5d83ea0d9cc0d836515a20d84166941d05662d9c5b1981d0faa4aac3178b5d0cae18441a8920702fa06ac8a0581d96ce167c2cb8567166613c4bf6913b2afa03040d39002b0370d9c3bb564f8cce182cb2788452a6522064198880b03305540985813854a2d92bf6d81306f20dec89d5227afda14aa85fd237217e12f491358178c2237aac0ac09b011a111290fd23520ce129c90f5813a3a20df48a641f5ae7a07d2c08c48f0a41565eacb872cb01f03b415d439b8736127a9b8d3710cc214bab9ec3670bfd07d60fa91f7a3ee5f7c56851f78eee47dc5689539ac7e195c95551f78eee167c2cb8567283a0acc5b38b3309e247741bb913a83eb0d940fa4a2189e248d20facad10eee07d410cc56526e507d63bb872116c62d9c159941d03ea167c2cb859b0ace288410c8b3309e243f40ce913a94ff19b413842198d0a0b349ff889114fe05ac0c18b5d04321104222803d26a528865898b3315fe13c423091f083eb1ddc39082cd16c62d9c159941d0faa1db432b835106c205bc0b5818316ba0b343bb87210eda195c1a886470faa1bfc38b8a7f03ea1b8c25a87770e421db434787d50aea184451085f10bde08341e0832109c25acc2d093911ef647dc9039203257f109cb944a21a66e21d4442889b269e1cbc1978a2083eb0b349ff85bd2a724afc24b803b2d1e00ac190832903ea054c1a24a7f9122083453f8dc71c02350c6cf87170be71a542f94a7f8d225cf437f86110e2e17c499b8875110a226c9a7872d09e229fab9ecdcb1a8e368c38d85f3878a116c2f94b7d865e2df295fc5e10bce0ffc95f93912e796036b20872ca8fb037c15d53558dfe51f2444c88926aa0d42c05c8750be560269a7887b1101601e34086ccb00b054c0985803a8c6030c04a834eb00319bc38185ceafff1a0423a80b510ca11140fb9352affb5fe426f852d0a5e127420e802aaff708640f057f98936106c29557f7882e02d43468446afe7094c163886503ee5fcabfac03b00e200e40378343060d5fce129936710ca1a3412082b900760194be99796a9d3102c29f94e9296d5fc6abf8308a90f00a41cc9486afdf07dc0f057ed8de2198abf5c2c728d550b623a80b52bfe1104a168864a5bb11dc96e57e9afd21bd429557e98a5e14ac371849b061207dc26f57e78d02094c14957e58cfa218436e8756afc7092c31c57e1aa7e195cb1f57df84a658fab25c4952c955f56166834eab4b1a34b4395a5052d) (q (ReplayFast.packedGroup 6 0x529c455882511521824309861117ea2fdc34285df292e181228ec565295e1bd424586e32ff212be34684172fee52a4464803d08e21c6427898a10776242c10084ae842b19a410a88ad06e6573210ac1df042a14722f8c1d704391476195832f0a3a23342cf85970ace0acc59484f12fd916de34886110e2e17c228ec51d042b159446141df865e0cac334870503be08542db88ad115621d4415882511ca159446098a491cb077c56e42158cd21c144728565124e22b4ae6874506a6151c496892f17d62e04bfe97e92fde07dc10a98712b9e02c415c49278e7a4f7c55d872115aa2a94c468c6691cb19a439e8705189e2e1c5f885470e421d14a6b88ad0c3b32349ef988c83bf19a430e81df115a086447248c18d22184438b85ef269e1cb445483c109da23044ff492586c25332472c82b0cd228045798b07054a4db2466c82b11ca1a44308934f1401187610c861c91831c7cb2c461d8cd2094c30e88ad10560cbca588b9517460de49b6451da9622ab2208c1d303ea1c14208851d118223342b2964b124a22ac41291f731521f5464049258e0a529c4fb48cd8e0a28e4a5388ab104a47dcc548c7b3156323a460c51d15ba1594a57849d11922304b2091f6918319a4bfc84170d1a1cf44608ae30d36489c12a825111ce238c01548c9ac9624dc49a98a091831a4430886a308ba52a228ec7050a3a159c2b288c11192529c50048c18aca159c12994b11182232645588251191230633495cd2ba20d4cb1f8b768a3b19a4382851d118222ac41298a926e62392460d5cd294e230228ec6690e0a1f54466964b0a3a0d4c3a388ab104a47dcc548b2c919b1f5438288cd11562094c548b3a91cb2cec34d92ab1589233612986692b9a57441a9963f12522ddc0fe97f2918705ccb3e451d84a652bc37a83488823074c0fa84110a3a165c2cd85670aca31ec6278c6109e2151c230928a8a3b1c1428e98a93149104633488c30ace1594464889526de1044129861c919347dc59448c38cd21c1446481df11562094c5488cd0faa2b2c9558a070d1e5e2c230979091830d4ca9c8a291182230ca6641df8e0a1d142a381de919b1f5457c48c98e0a19a4129861d11562094c5487d530922b2a3e6c6870bc5187638295cd0e8a0d4c2a3963f17fe249449394cc8b6f1c143a294a70a8e28c228ec6690e0a22549b787450a8e2b52208c7050e8a529c2a38a4a858705ccb2941dfab9a529c1a988c9119a533452541d383ea19a438285750a7a123c3a288ad115622943e8882b10164d8c5fe84210db60b0c0e981df06660cd428e854d271e146c49884111465147619a83330e0a14f424786690e8a22ac40586db114a4d8c41288ad105621d43e888e513ee1044c57852088230a941ac86430c82103453f9791269e034c30e981283bf074c0fa87050cd214f43a288a526c622ac41291f73152317cc5241d385862ff421081f50e0a19a429e8745114a4d8c4558825115a21d424785750f9a077c0e984110a9a167c2cb851b0c820de49a2872b06f645fa208c1653165077e38286690a7a1d1445293631156202c456882b0fa2123c290851d0c861904208840d0a9a077cbc592ab13ea0d641528a7f2f224d3c06986130c3a1cac23485b7095562d634285de8f9b07d438286690a7a1d1445293631156209424791f731521f340b298b30a9a159c9c78b04b16762c43ea8aca8f9b148428e840d0a9a5e2c95587d50eda1c7c61042c385861f32c57c1d33149303607981148f9b07d438286690a7a1d1445293630f9a4e3c56b47cd8abe2b5a36dc031006a12c22dbc8210ff20eaa161c1f50e0a19a429e8745114a4d8c2478253315e0594bf585b7065e0b0c2a6938f06a20b345b842c3b1620b0c5b845b782ca094c38286690a7a1d144529363115620948fb85b70a9a159c9c78351059a30322dbc1650e0a19a429e8745114a4d8c24798b1157e0b0e2af938483a71cdc2db86910c221c5c2f898a90db6074c197833301f2083c3e682c2b15f2ff4346842103ea1c14334853d0e8a22949b1848f0a4214742038641082210342a698af03bf19a43a288ab104a22b441588750c221c5c2f793450d461cb415481deb15f5e2c95592f70b7e2b2ac54c6110e2e1cbac52c7d515c5628e34285e298bf15342b3938f18bd319ea6b8ae097fb07d438286690a7a1d14458878b3146319cc528bfd2ada62a45c08a31065e0a940ce838697fb05940fa87050cd214f43a288a526c662bc5fe82cd06a2195c955854d271e2bb25fec7050cd214f43a288a526c622b4415848f17fa289c3499385269e15343ea8611180962c6166953d255562bec5481f4b14b1c14334853d0e8a22949b188ad1056123cc1985210a3a1904206854d0faa291cc578cb698cf628cc5298ad18cd62be308934e98cf2aec56a87050cd214f43a288a526c622b441588550a9a27dc95587d50d1e5e449a784610c22319ac56c1652a39629638286690a7a1d144529363091e60cc290851d081a15346258361056654e41b08a2706b20a948ef58a3b1466294c548ad4b157159c3ea58a98e0a19a429e8745114a4d8cc53c1b710a962960b2833eb1471c14334853d0e8a22949b1848f306614842068c4b04a60d94b1f8bfcb143105c34680b52fee52a42cd847708e252bcbfe97f907761b8c12881f9052a178412482b8b13f) (ReplayFast.packedGroup 6 0x2dbc5138c030e220b1ca6f866d0c260c2408781e3095a512c2e74a298a6a123c27a83670dfe289c601866d0c261cd444d889527be20a42e79533095a078c5b7810f2a6d26de44e87892c8926d61aa87dc8c3b16f45f541f58efe0d9c0fa85ff0c3924ae0e2913a8c3b187461584650cd628a461482a5311a184c3ff88850d5518762a084f5314107d64db89b503ea309c3bf83670c3a30d427886ff125658ac5158c330fba2de230ec61d18692faea5f82c7092e5454c36816f03f6505a4dbd73d0efd26d63bf83670bfe1dfc1b381f517d613c45fc8a911b5a26dc6e989b51b2219e41aa83a70e3e2f3c38882c72a2a0594c19982f109a09ac408954e97f32fe44958c2697f328ac1aa8b7892571c4416397f51866609c4958c1f02ca1c7ca8a4beb83ea30d4613861d891e30cc244c6ff31490d763bf873d0d160dbcb43973115be13d45f5872106ba3154627848f2c8a216c2448c530e1e535c9dc832f17011226309866730210d765f587210efe0d74b438adf09ea5cc41b7868b0e7a1874a6b8489065e62845c344898efe1c3c27a97312772216c24484652c8a3242244c48929a518765f5877f2d0e2b7c27a973106de26246508bf906560cbc30e8c8d170e1c4416296270616122c087988497f32fac3bf835d2d0e2b7c27a973106de262437f846529a61224388962709162fe464698a5874e5134c464bf995be5cc430e4489aafa5acca388489249d187627a861d2c892faeb438beb0efe0d74b438adf09ea0dbc9e5833d2f16534c2328bf8b143154cc3ad645090b121442a54d3a422483cb89840129a55ffe9b188572c89440e90a9103033e06d48a290092fd3037405e562b865e2de21aec77f06de1a2c3a1873d2d0e5cc4bf487212ffe1c3ca6b835d18a2313c5c084f52c5561ae2a8938e86bb097456f84f506ba32445c5962b865e1f8e9dc87af90b659121aec4f50dfe1194b15880b27720cbc19a8381170e0d742c9848f0fc6216425687af109204540799832a6db4db463157ffae625ffc6288c55189e314c27a848f0c26199cb2298118dfe217442d93df101620942e784ad0e6a078c171810f06560c1c5c057ff95be13d46508adf2e62119427a861d038a164a30ec85d0c3a123c42c88490aa6514ab15c4650cd6203c42d88850b260e0c35386ab0c821824b1557f3b076318a9dcc6ff1016209439a87310c121b549dc85de99433284648855326bb123c9ae57e9ad0e2aeabc5c32f16d951c6b599470ae635cc42a0853b19155cc66288535189d5a1eb87877e83eb150429d8c2683a7074c0fa877316d10196032802aacb31274962565388ea532aa85c48d2a15487e23a89438cfe104620b844484e322ac40584aa83eb09c40e9877303ea1c142088aeb120e24145078173299a529cb29836111562cd4b43882523ed104613881d30ee62bac4838905082124d639684a30b9912660968499021924b627888a9125324a425549278c1a33fa447c80b0e0a1cdc2da930b074e223c39484aa84e309c40e98773168509c649a827103a61dcc0fa853d0e0a24b45c783570e9222949b18926925b074c3b981f50cfe11d4382892d148a529c4529363085a31ba496c947128614f405a96892bfe3294c3a921f296d09c61388934911b1c9ca0c427183ea14f40e9867f08ea1dcc3829659059a22344968749243e556423a867f0e0a14f43a4921f28d622b43e88a0f06a219dc12682592bfe027c0c480b304e202fc1be90efa1de06cc7f3568795720cbc5b4492d86a65f7c496488d891e07d429e81d30cfe11d4210869d0e0a15d416b8361111a1d2492888ab1016487c498910b0cc20964aff843f01660e7c05f84ab096240641f6814701e6033423781150f5e208290fc8a526c622ac405848f0a7a1c140b285211412101c2a68445087e05ec1cf85ab09da12aa446d659059a07d40e9877306b22234a358a0e911b0d640b58a0f06c24fe423a8253016a52a444697ff0882105490f565983a61dcc569522782a64dfa49ac1d30ee62c040fa81d30ee6311438286750e8a22949b18935168532061ab8b7e98cf230c65e4c5fa64e52da622c5470a7a339a5fec44530d6111a5fbc6590ded2fc61f8977697df156c9fa4b2db136474a57cc5cb075529fe01b8039031d282629e9524926f14f4c084935b14e60ca498c2c7103524be1d39792925b0d5c1ac8a22925318241cf85de924f230c637490b952e182c54d48e5828a12b2466d4b114ad074e0fa874303a61dda464c1ad206d231e22585ee918b013402786068f9b1f3447a48c18d223112216c53d1185074e0e9842d15c9181603f821c885b074c0fa842d0432181446088a5167a14f49b18b0f1187157c9c748c18e0a529c3a4853d151118161ac8a08885b074c1b297df1599085633a840b0859074e0fa81d3042a2b9a28ec1650a4112be9e28468842b086410a441186ca533210acb3f0cd21c1429e848f0e8a22949b182150a9a4e3c5884215a6c62b3cc5881652d0e2c420efd833033e21520e9c1f50cd21c140e9841106560cbc0ef82150a3a22b4ae694a706a62b742b2964b295e5fe437186f50dd212bc302956d118a231c184830b2ffa047cb9885b783ae0c92257c565295e1bd424586e3095d147643a8add0aca592ca5786e30dea1ba428e86050faa0c8410685b715c518163828a2517de))) (q (ReplayFast.packedGroup 6 0x31f419e4b37aba62b7c163834b02ca52c41388cdb0dfe2cdcb1ed833109e22bc4dd8b4aac070d8456f55d384e22bd2acbc77d0cfa1d72ab5ccef0bfe484c6ea96b3074e0efc923554d867a48faa8cc671074e102c34c867d116e153442a884d27be2044a8c930aaa6f19f43ad55198c1258f2a6bc76f03e9534e9b1983aa8b330a45a35451a1064a74253927696f32de41ab8c36a89713a491c53b9858e05cc1a5533f8cda4cfa9b6c72527d54c4e8c190d90332446294dc4172f0909c61388b4ca3a736c42af8d3097a3474c5e883551525474e1ab83591439374e0c18444991f496c92584a720e52fce1ff9698979b1c9c1904b6d89ca138c24b83d4925708ec15847ef836a4072138c271191e2db46e98bcd12562fcc1b381730fdd2f36274962b067a1dfc5e64b6d925609c48e986890e42105c5b68adf059a4ffc6ef51d38efe2b7c0b9955c9bbf0d9ca664dd3925636b620b977e991f323c4954d918e3e15a43b44ca180f2574a64fc52b0dd21db2495c92b158d2abe3449388925709c40fa8c9712562d2ca188aae925709c44958dde992f2d1c33486ff18fa14f464b874498fb326c6504c0f8a7a5104216499386c25f824c8c473077524562b5929e84e31a641388915181e13a439e8c9f2fb20cf4b158f0324724bbc2788991132631f40b992b0993f323c48a4c0f8ad24dd25e6d239171313c460f491584e2245434c856b0ed5280e931901d0376432a48ac2712f35244ea1f901c84e31dbc1388b4a919f188c36542718cfe1a6464f8271082e2b7c5b68173258a5464b3e88cf0a4909c664f82710cfe1a6437f8c0f14060d4c1ab8bc51712244c48a8a1d0a7a094c05a94b710ca5bb45e681f92fa64bda501ca030e91303e1388c9f1b22309c29e8c0e9b231bfc650853d1b5a1d2465088a526c6230c6c84dad86a60d5c5c497df1439364663182cd2a82297a650ca833092322a64fc2710cfe1a6437f94a71156209464d84172efe2db456f8173258a327cb3e962b0a4a47dc4c94c9f8e420b3495593ff0a49326e37f94a7192f22949b18b37085a2c22138c271191f2b7c61ac1732a392db6039803d006e01b4b7d956a84e3323c1388a038a7a2cda138c271166e323c34c86ff192e280ca5388a526c62db437f8c35294d325e6478a030dfe529c607c8a526c6230c6074c8f8ede2d2a619c8550a9a4aaa5b6d2ab06c21534aac8165141126eea5387450cea293249ec71f0a9a1db249cc4f124ad09c61388b3729621dbc5b686810d3226ec49e89392d1230cc61ac8a526c610b463149bb937626f427b8c9a96db14f45a5479782462db227bc369058e094cbcb886503ee5f4a138c369191e09c427c84f70ede336c1b482d70e7a30d439097df29ae1e5a49dc3fb077d1e5e24786ff1936314449d8c97186619d41d388ad11564f7c408880b111e4c2ca91979f2a9e12c40e880f50f2e186cb0142718ede336c1b48271191f309cbef8c8a84e3123c1b4876f0e7a1bfc61a87212fbe535c6288c9718660e9c1384c35a9622fca619cc9b296e325a615c58723e130a61528a0297eb0df48fd4b6d86564c4a512c5350aa2514460147dd8a6a5144a9241f583a61dfc0fa87dd12572b345a38ae509ea0d9caac81652a7215345158b3c8fbb1dfc344843b0fba1c3c40285ff06ce2db427a86ff144a0cbc5fa82a509120acc49591d123a614d464794930a2a057c0e2913292575bf4a38834502ba24aa5fac4f5147214d43f14b6d8fba1dfc2ff836715bd2d1608497a702ed28965c38ab117051f763bf87dd144a2d12558c4630aa259b46014a2589ea1a2421d8b6d1562289429a8b38944b0cbc344843b144a1844344843b144a18245fa836715c12fd65fa82b3140a0a941aa91de97eb1c84344843b016a28b464f869b17f2180c48e831130e2111a5b6c4f50d1210ec37f861316da0cbc4da8a250a6a2b745168a0096db13d4344843b16da14d45564b6d8d1210ec3098b6d056627cc15291fb1856480a5b6c689087628b45524b458fba2abc3bf4a25944a5acca3897e325352abe344843b155e2d1437f8b6d136b0cbc4da4b6d95be280c516c3672fbd289661992348fbb2b1c562877f0d1210ec37f8a2d0eba0d4c1b3836f2f162db45fa87dd144928b63bf868908761d4419e853509ea2a8c197923524260d5461a8bf5185228b261ac613186748f4615d7cb080a565a614d36704a65c2a0fac1d303e9301e1b685fe980714d4c354bff858a047c19d830a97f31a6c3004af389ea5912513c3fd077d21762a08af289131a44308871730190d762a084f50dfe6234309848927be1b5444d872c83eb1dfc37f835d03ea5cc45138c5118aa313c51884f5091e591442e885b1056202c255839f17f24d3c3498c4a97f31824309945918a52bce22f855115e5289e1ae81f515ba289c27a835d03ea5cc4c504af3908e2152513c35d03ea322c51d8c99054a5fcc335884d10564db20fac77f06ce07d4aac81652a7215345138af515e62fae27a8a2b8a6a5ffca924a2782ca0d9c51385ff09ea15345158b3d0a826282515c54109ea11942c5885d10b24f7c424988d30662ce2513c16506ce17fc5134a29807a00ec2f34a27944e2a446d68dd30cf214ecc1797872a99289e59b9827168907d63bf836703ea30042ff8c0717fe13d41b386ff091e14d4514832b065e) (q (ReplayFast.packedGroup 6 0x650637186dd0aca14ac32a876cb27f18443058df0b27b098c217593b90aa58dcaaa593998064d8c42b99378a6a5912c9ac1a7207164ce1fb83d6aaaf155caab52d5838a156496a59318e0e11629dec681277964be07482bab25b007c098592b812605dab9bc4032e6d64a681e81a121c1649e19787010e5d4f9e22f855527cd649623186690b16229c3a259238ab6510ac90c539296d647e36586cf0cfa1de2c8ec1dd04354ede11293b6b2370ff401e804901be4eaac8cc2d506a104660a380f30231645e07282bab22b4c2c1d39632b22717b491559119502592c547590f83a61de2c86d4c918dd04ce1f18132b21760049ec94b6a58f027c96358f38cfe63ca99dc0f10f290b9e173933ab213102c3225907a6765a3c301570b8b7a5c2a57cc3eb15f14bbe39f92ee919f19ec46755558e12555260fc705183d4c2e384930aaff70b3cbfd55338ce654cabf2c76f2fc964162029390b01b1dc4c0642ef83b60bbaa34c03328d1640e03b8638b20319cc30695332c3358642dd58ff8ce261bac06c56531fe1d54c0686dd0caa58c2c7fc5650c8e1934b1898fd8dd214aac7dc64726e922de36e88b6b1f3100424057cf8d165f3a5fcc71d17f163de23a8445088257a420a97552ced63d623a985d0d9d63ce23a86ccb1e3159caed582d88ea62842d481c7305963be2b294aeb1bb01f4c6e58ed8d3259daa50c71d29562fe42a694a0b1d718443068bd6b17b0db4c5e58e98ee250c2c70c80b104a24b2c6cd8d9296d28a63418a2898671c441b68c32b0df0e9cc704899b0de1cfc44c58e78c46178a83bc4a320ed639603a8480b1c71834a2f96192669636630698d8b1c3117cbc958df8cce590630996552c82636ac6ec0750905598e34886112cc5636e34984630d456366a3b933492531a0c38784f50dfe202c4128928b1af1dccc6b5663acc64cd2494c9292669563e2da958f2ca9635e2b3963aa8f351e444e58d58a9a4ea2c69c1c50b216346c688a88b10f1a4c231988696db138c1fa8b6cb1a30dac5e458cf87e20c12c66d3d90e89632e33e87750eb563266ac84f31a95631e1c883b8b18b13cc6aa58c3a47e48cc2c39154b183118c35348cf8d2e233ac5fc5390a8a292ac5ec7110eb11f1e3fa87c6acab1bf4b2a4cb588c6119465a58bb88ca2e42c16c5110cfe11d420283fd305a59da1b5c68b06d55366279858a8233536408c58b98c22221ac5bc4f504e162ce06c878eb15f056c0c758ab850605842d642838b5a5f042d7427584ea0a0c33158a785f2065abe1c6a50d465f0c39658a581fa607a1e7c6270e461a5c1e78600b14311d42d758938782115ac46c0af08321112c42c68526a66214015565784a6595ac42c3b3087d24b637f892cb0e3094c158586d821e0c1aa89c5bf2a256036c068754b0d71a0436456658d2e5992acbc6ff074e586a44cd5971131596609b850f2cb1615634b9498b05f19a43a254f98b6a53e4a5b5827807a00dc2235561aac222aaa89c4952a25604620b97bf301b1b8c295580b8dba2182bf9d60b026d20dec058836afc756a4bda8444accb19ecb3257d988061202b0dc6132c92586abc5c40930a9517e37f945eaeff18442f757318e220d8ca8d570b8b7e18bc7a7492d891a24b2b7ec6970e4a5262b43c76f2fb159b60bd84448eaf1c441b68756accb188c364563d8cae0a5a2efc67b0bbd58ae3408294ac070ecc1ce55d38d020a5aacbc65726c95346424936f29a224daab5d68d043937463098dd0a9331c64278848d106a209425f94991151548e3bf939c927b06440cb808d02ed0ad611d82b484e32b7c138893d259705cc19f4ba5974a2e5a64dc17328d5307e2a3944685a30b3c1684c01a4b649943959218979f58b41df83fb0d9512ce33884b2974b2f3c2308ba497131c7c2b488b694ff1c7c37b4a218cfa1dbc3aa42e783c60b9a138cb4d127a2b7c0b98b8906ce0d8453f8c9b2c560cf413884e9183e30045104c9b993624f253fcadf127a05cc166872127fe0d440b98a7f256130de3b79430980330042a38c3694ff01b403781cb14fd2de63b48b790ed9440e24a85690a5619546134c9b8ad24c625c4cb8915be24f40b992ca97132b7c49e8b8927722f425c4cc9b15be24f45c4877927720cf4b1592189713440c2748c9b2a460cf4b158b892421548e56f8c351279440e56f893d02e6326c39f84950ad214cc32686610caa1964498833d2c56440a6d7c6610a61326e49e8adf02e6556264bc03b00720c3a619c75d0c9a5dfa613c71f2cc92de634c877e966f1a6495544b386560e9c37f87ff1016548c98581e30e560c1c08784b2927b2d3459b8adf06ce2cdc56f836512792a4e1a889bb8dd61db249ed5d3166e580c1388cdb15260cf4b15923f03ea1a6461382710dfe24f44dd8c36927b58ac45588a5104a4d8c8fb8855127a307a549d5d304e2336c37f8b7919362a4ca238c97114a1a649b18c329937326c5a54b799b5e326c5414b37aba62b7c59b8b792b2e36c463e86e517a60cbc29d848f04e21bfc2ff956b1baa0d541d38671152a51ac0b29833305e212c1729892ab2f2cdc56f94d727292de65bc8b370e2231f6acb875896f32cdc38894d70eb12cdeae98adf04e2336c59b8c7d2c7a0cf4b158b79242558f613886ff2ab25f7c0b2963c98fb09c466d8b371b5e2f1419783572426) (ReplayFast.packedGroup 6 0x312ab19ccd10a86185427a81fd19cb52546c04cd198121c4462c4c098e2233446848ccd0d3633940e98c0899cb1c4430a8cd11a1230d466698b704e233943ea854d038a62b43ee4c09aa7e3022b18c1d32c61334638886e319a2579c6ee8cdb2c4335e49ce55e7999e24c4622556783a61d926e2c8a7296d33460fe8cd1199e1f54a5b88a526c6153461a8cc1315a371428f4cd18c2a07f436e8c3516021a6c3ea854d296e22ac45288af29324d8c3c4951d02ca2824668856704e262dc9d454c39262312a602d4351809526e29e94b6a86b0e9c60f949b29854fd63069646a59b4f6460f426d84e6034413652b78c3608bcc00521da43a16842d1918ca43b4a542d29178984b3104c2a8c24912f13c424688969bbb1b8c4984daf926a52da543c665294e2a1a498c1731b5e24c26ecc6e30dba58826e2c40d196136fe0d390369b17137c9624d818cde29c2697c4ef2acd185630a8b6893bf157c67549958c8664f230acd2f16922c8c30a89df03fa150ca5b88af0f12265434c81c52aae2cfc6138b30932b2c4469781fd13be19bc37c8b23132a2d226b4c5390a7a35a26a0c53d0a7e332a697c6151a2f1b74680c77327d933ae9fa853d28b9264e3b9899299a711d42d94ca780f2579a5aac48f074e14ec2584a85874e58ccaaa48378f861f82261c837098529e631792a8949f13bc6d148738cce14d41d3840b10aa119443946158c2a2c423c3c8a72aad18560fe89df0cde1be43c38d810c2a303c6e246158f0e329c30a86e329911e1e5b486150f0e277a4f0c48f0a7a59ba3c3c1fd0cde1be43718b2313c219bc2ac85430f0d278660789e0947b182c44349e1969263bc59f478788c61e1c538445b8e36116a4efc71116cd18563888b670c2a2c8a40acca1101b03b424147c78f124b52329c55d286918564ef87c70c2a2da40fe87130ca6150c4068ce3074e119493b893b252520362a194b7115e1e24456881127be15d4337847f101a32e42ac8463252a4b342b48cd6901b0e9c232930b30de49c4304860b123a2fe469d46538f8e07f43378b690ca633ac2a383a71a5e627c34984610812203c40687ff102a4c2c304860b147a3762329c61516d227842a3865319c527865b487c70c2a07f433789e11a4a338c349846108120e9cbc9880f101a1ffc40a930b0c12182c6df8a3da9562fe42a6989293c3194c5b447c78c2a07f43378b691a0237142a387c7115a20444ef8d4130de194c6ee49df8e2213da3e3c547296e07f230ac1fd0cde2da416b86f9091e14f430a89df13c234041d387c7109a212c42793df1022202c457955526165e7caa784b109561d341f8823101a6051c13596c28f8f10b46a0461583fa23e430a885514120594a8e8c568c2b14f40fe94b7115a4f7c21682d70df215342ae8553147a18540e98cea8c2b22ac40588ad10224f7c29e848f0cde1cdc1d3869f2aaa4c2caa784b10956073c30b861504c6051c0f787c70a0528f6a558cb91a76182c98549a38a8e4c2c9ec874c918f231c3514995891e14d42a8966e91f314f462f41fd83fa1c4c5a944f783a61dfa0fec71309ee2c7200ed4cb2fee48742388477007a24741dd801d03fa0204303823f0c011996346994889ef23e4ca58a3d04e213dc0e994aa8c7b0fe4122863889ef28f413886dd11f2652c34d88c516aa1c4c37c854d0ace159431e85470a7a33746c58c8d1346526445594a7150a1a3427b463db29628f413885650ace153436e88f90d3623145aa87130df218f46c58c8d134652644558c1f2a1a1d1466e8a850cca13da31eca3d04e2652c2b3854d0dba23e434d88c516aa1c4c37c848f0c7a31fc4ca8d172cde199433a8a7909ee334a31ec6f90dba4adca4c863d11561d1251ec71316aa23e4ca58a4f31aa28f4ca854398cd229c251ec54d09ea150c34d86f90dba319464694390ad2314c63f949910b622ac2c5950d08ba532c51e5951b1aa293c27a8b550e261be43718c8d18ca1564a1c94af18a565160e285590b19635627a8b55038a6512527ca4f0a9a154cc6a87131671293e27a8b550a861c4c37c8a4f038a20e42c6885926de5434a588a84949f071427a8b550a861c4c37c858d10b24dbc60f950d149d653ec19994da64e307aca5c71316ad534629e94d0b29307f427b4a4f8dca1b8c5274c9b8a9a52ba527cc9b2992293aca3c6570ed965162a98838b1ab1b94371836102e60d3c3308532a8f351dc60f4b2b816a1a34c7b49938d3258c247cc71311f209c45ab81d30e262b244c98ae08ca71b8c36e85650ca658c247cc71316ae1c4c5a784f516aa150c2ba87130e221be436e87172cd223e45a8869916f213d42a186f90a9a2cac19594790e612cae2a685430dca1b74191812331aa2ce46138b2b038a142ac6ac54d09ea071441c4af7899a13a247ccb550e2623e4457878909ea150c57b4c11b1aa2de257bc1c50b1a156460848f98df22d542a184f52cd21c4c60f87452a1a1d2433283532fea2d4447c8af7140a2b8434c84f6acd31c5c33486112cd16506c2e93968f2f1be436e8835104a13043cb873096ab1c4c3888b54b0131a4c58a4d7983a660225f1cd711b0218346bc4985930a2f8ac04c77316421c4c58e98090c262c8ac04cb030ee66504ca187370e262c642068b210cd21a4c56c94b12a3e093458e89fd0b6a6022ca1c7111649))))) (q (q (q (ReplayFast.packedGroup 6 0x29c44578789087e117464d430181f218540fe86f9060209c4b23866f2b1a29c2181c78931a50c0613081dd0cc2195c33f80f90c2a07f438886f908ea592c222830103a6369cc7988a904f2226c55093df31310c06b2580f90c2a07f437c86e3112d09860ee86610cae19fc07c861503fa1c4437c82611b9e26bc33783010b9a1ffc9ef88ab113629c44548271321e363c23a993d088a63cc059977d0a12071c66943018e2209846e781dd0cc219fc07c861503fa1be41cf830306022762181c39f1b9e0d4c18193fd115e1e244978271316e58ca497c6610cfe0c0623a843e84c30774330867f01f218540fe87110df20c04497847504c260944ee42618e2209846a449dd8cde5634a4d492f86a6123c1388361195e19bcb148c6e86030c040ee861503fa1be42af864504c209c4447d8b73271098638881fd0e26074c130867316562a82130c7110cc209844268523315a32ba130c4750cfe03e40fe86f904c1191633789e086030774330867f01f218540fe87110df2352433789d9293611d44568261a7be60942e641dd8cfe03e430a81fd0df21b9437186e10dbe1b74180888f2c8e0774694853d293622b445588a510ea20949b188a91a3e098449b8a09080e19042a686630d2e24bc229c7172ccd09860b2834f18dd07760fe96470cde1be4180888f0dca07741a78c0f192907760b281fd2c8e19bc37c87110c2a03e4180888f13ba11d4a02867f0b6a077444d889527be4dbca6898010b9a50b4a5b93fd073e12a4547990f087e110413084072b5205fc322907d08a63eaa0eec6f90e2207f430a80f90602223c4ee96470e26305443187ff26c622ac216990f1656077260ac66f08ea60042e681e3073e11040bf817b060e0cac39a84ed321e334a4eec271316e27646a499391b9d223e18086e101f218540fe87110df24bbc3478697111e2dac4ecd8b704e219bc5388543115a22ac9ef880b104a600499a873503c61b54195986d0959223e07c861503fa1c4437c86e32c9652bc290854d073e223c44bc66f0b9a4f7c44d88a929923222447cd491bfe225c6d345218cfe11d447c4499b16e64da180c71106020d8465743018df207f407c867f0cde0d4c9fe88ad27be17341cf888f08ea23e418185750d3a4fe4180843e860714f41b08c94860307f433780f90df20d4c9fe88ad27be17341cf84412b5222ac412830308421854180866f0b9a0e94c0080330e5a1cbc27c84a7256e41e47d38041019a4ed2180c6550c2a03e40fe835327fa22ac41288a9114a4d8c337830306021b9436e86d50e2e24bc46289d9080e305468f8d292ff614849a981650931276636e8655118a1be437288c32f2630c4bfd935303061262497cd3f1186370a47cc417087d223e0fe80f906a64ff4457878911562094370861504e262dc2a193350e2e223c9778697328a34fa447c61503fa0d4c9fe98b704e2150c45787892c65164e966930a8aa332bca4d8c9484c719940eed4a7151d03e637c82d703fa1854b23855103ba23e46048b270a7e19bc39b861b0c3216d424783a7183e653c45688ab114a4f7c408880b26c65554447979f2a9e2d5425586db10aa03e40698087028e164c08a87b10f4225c4051844f04c65e2a47cc61b0c1a186416b8cff13ba27646bf8593874e123c29d866f183e653c45688ab27be2044405888f2f3e553c5aa84ab01f2034c0a394208aa307f430a860d0aa234fcb2381fd0c2a18340ee855119fe24bc6bf45518aa2164cb2381dd181224bc69445939bba591c0ee8c09125e31ba2a8c6e31ac624c463c41dd83fa591c33786150c1a182438881dd18be23e42a88d631b861a5cc9e82710a8629c445787890ef2164a2a8c8f90cfe07f430a860d0c121c4c36e99491afe1a5c9f58601123a154423a86cb0882039405a892a9b8b198421f455183fa1854304964718be23e4ca4860d1afe1a5cca5867f2cee1b1c6b68d1508ba14e42a88dc50b1d652647c81fd0c2a1834ca4869716bd652630a860918be23e4b23853d03fa526c45787893292164aca5c7110ef1164e33f96770d8e09c4c5b845d0b256526388990eb27b074cb3b48f983fa18543098d832c8e07746e48d450a7a230c30a81fd0c2607746e4964711f2360a62fcc5f0c2a63540e28d6cb1ab07141384c5f83fa1854b23861318be360c0ee8dc9293622949b19893885a351262fcc5f0c121c4c36e867f0d2e4fac23a86010d9608ec48e844101ca02d41584c5f83ba591c0fe86150c1a370c6bf853d18be230c69f41dd8c2a07f430681dd0dc6532457141dd8c2a07f430986dd0c120774300869716c9077630a81fd0c261b8c0ee8d8aa8ff1c64a3f4d8ba99232aa0eec713123a105c33f843f0dba18249f584170dbe19fc2fe81dd009e591c371845d08ea624c1e898d5131a362ac6ac1fd0cde18543718271316e150c53888af0f12326e64d858ab1271b8c23a84170ae214aaa4fc557293d61be2af8dceb0ab037c49556478e222daa497c71303fa19bc2a394b7115a20444978421074e1c44c879646af275e344f08d8eac8f49dc48e83bd077e4a140118079089a02fc81c5633838a59142c696318ab234a2604ccd11812316a668c6dd0d36302430a96332c8e09c46689631189d3346b238cd1181207f429e949b114a4d8c4618c4aac8f302462656339812313460496330ab2) (ReplayFast.packedGroup 6 0x4912322c1d10c2a077413885550df207f4278825f0e221b743cb881b10b6191430a98d503b9206e25a8c248c8b18540ee827103a212d427487970df207f4278825f0dc64f9c322867f082e4b14bf1850f1036221e7f281b9214d1e5e30a81dd04e207140e8861503ba09c42aa84b509d21be40fe84f104be123438c87130dc6221c3cb885b27ce1644322845d0cfe105c298843f2fc624747f2844d22dd221e0e8861503ba09c42aa84f1091a1c6440d879710b5206e0e885550df207f430a81dd09e2097c37193e70b22191422e867f082e59b496247c5803a345c3c8c6f903fa18540ee81d109e2097c00e87110dc61b743c882710f8a54ac32298ef16811f162788dc70b26159434d95668f2307f430a81dd03a213c438c871131be371c4f189e5124a32a2322c711181233f22c9cdf704be350a2a8c01d19a2337a27cc699184d103e80b90c503424552180c045276d074630a81dd03a209c40e986dd003a18540ee81d104e21da42b38565165207f4180801d0c2a07740e882710dba1da42b3854d0df219145824301803a18540ee81d104e21b743b485670e222cca0e8c7110602103c0e88b33003a1b7434c876d0a9a18540ee84f5094207f20e8c5750602103c30a81dd003a07f438881d11066548c27c41d183ba18540fe87111b3e074468e44f983ba18540fe8d9b03a23462250c54319c9103e2a884a1003a18540ee84f50aea07f438884f9081e1dfc6c8440f9a4e37042078dc689f3128400e87110d3213e22a8c4a1003a1c4434d84f9984e2d02250c1fd0c2a07746c088af0f12150c00e84f50aea1c4436e8c10881f1c5cc6f440d874a18642e641d18ab213d430981d08603154c180430389ea64e2180c1dd0c2a13d4c9c830303ba18540fe82d70df20c0429a84f5091e202c25583a5095a20949ae866f2936541c3cc88a5028621644419363287a549428d80d701e6190408a87b1100e11ac30986a5070a1cd2180c61503ba13d4388830114550c0e0ee853503fa1c4442588ab180654946c0830182ca547463641dd83ba2b62131d4ab14f1097e38c83c50d2a4fd20eecddd03ba00746bc801d06c253c20eecb1903ba650c29c8b1a83bb650c0ee81fd296e22949b18361158255640b2851f081a2c0a0eec5530abe343a00ec01d164d074633398db08c603e6181888a803b1c445b581fd03a2526c9fe86150cde29c413894b706a61c4437c801d188a26bc4d582630aa100760fe80f90b260744a5b86e3112e1b8c0fe81d10c2a19bc538827103ba03e42c9949b27fa097c1a987130df21b74b2594a7321a53245228c89003a4d54571425f8dc6340c6c58dc883a3077407c861511562294457882526c61e24454830103a2206c6f098b70a864ea42ac8d4483a3602418081fd0cde03e445693df0c2a22ac41288a9300220ac45287370b6a1a94351829d08ba103cc6d827103a214f4250887b04be625cc8844a1881e07f433788ad105603e4351845d0df24f7c2e6839f0602074430a88ab104a14f4c6d82711152101c21f868d269e64420e8c615115a20ac07c81fd0cde103cc6d82710d4a1a8c06c93df300208b40e886d506021be42e683a5073e00cc4558825115222949b1880b0e6e16d416b84f909421e443e2888710f610345a181fd0cde03e4351845d11f22394346991091cb03e49a74887845a097c0e781ee8943267cb2588c31359103e30a81d10daa0c0407c88ab104a22a440588ad10564f7c0fe82d70df2128427c89710cde1a9435180d9300208b42e683a50066164c3c9882108d213d420744f989f2239439a44a18c2a14f42a182711a3e592c694440f8cde1a9435180d9300208b42e683a50066164cbb487930f221ec441087c508d24d3c2a181ef095a003408a41d1860207f433780f90df222b49ef85cd07460e94c0080330c2a22ac412882b114a164c39b85b505ae24d4396872f266a13e425092b729f207444978887268a1a8c06c8c0f13b21cb427c98b711521cdc4ee840f2c96267a607d80103a24adc01980050f221f149a781ee93bb1cb427c93630e6e103c21689ac881f1a8c06c80332f861e443c087c5081e07bc12f887a93b311a44b893b0925f185445588250df203e439698b7060222a4452936303ba206a443c1dd01f21be430a88ab104a1cb4c5b8301115222949b1980910373684b2598931b910c060fe866f01f21be445693df0b9a0e94c0088ab104a20ac43a859303ba18546818c0919fe1c5c348934d0e5a1a94351822509f20364a3441dd81f207f4180859303fa0c0433781dd01f2185437c8c0919fe1c5c41982711036218c44988a51b5d20ce38b854331b1206e419861503ba302467f8717103607f418080f90df21b8c4438cd9112e52dc45588250e5a13b46ec83c10bde1a5465e4897abce316a443c8871979206e18081dd01f207f462294b7115a22949ef93632616339c2168cbc8603077407c81fd0e221b94684930b10c64d8c18088971b9e60cc0b2881b195d225e37189310e2232ba180c7110c2a1be40fe80f903ba3424130827126164f7c44d88a91b4e198418093251b9d0c060ee871103fa03e4684930b10c64d8cc314261a6164f7c44d84f50a824cd436a944e83bb1c44371826103ba5324657425b83b2096a0eec61504c20c041cf8521316e09c40fe81dd0cc219fc371866f0a86)) (q (ReplayFast.packedGroup 6 0x37526f6d3211d69378e2df8f4f1bc33784309860b1bf937862de85bf1bc1367e2de85bf0eee3d3c7668d9f1e46172c6f0d8171be5367eb4c83fb00f201fc79c82bb0d423bc26cdcd571a2a156c6b14d61921626243bb8d611b365b3401c80fb2696196c3248d9f015a061c14c4d9f93121ddc781837b1d6d366e32d86490b7e170cad389810526062c14a4d618de61b8418685bd0b7e3d3c7668f031cd60b8c5f0490b8b7a242c37386f306220c82485c03b2d9a1bcc2de85c30dc2242c1858d9b048255c410289891b3e03ecb5f941302f21ddc6b04d9f8cb619242df85c31b3d366e37986e112160c2c32d85bd0c92170c6cd82051bbb0a5c0c28dd89b371bcc370890b2c262ffc373807f00ee08e41928d9b1bb33bd47528ea306fe3a826cdc5bf0b82072c09883d51b361b9c378859f0b4a13826cdcf131e060dfc778490b8ef616f42df8d9b1b8e0da47a78ef1054a242a6e3c5bd0b8609fc6d7c24104093696b588f469adf3ad4b758ea09ac33c4c78183811d6d32ae1b083088ef71dec5f28cab0b7a37bc2df8df90c921b845b0860d299e35ba3bdccab1ac21dec16b85bd1bde170c4c48a9d04120d540f683671d7d35862de85bf0c5e35826cfd3012b4d366e1b687769ac316f46f785bf1ac237e23bdc77b1b17074c6c14d819d92172c78e4d798cb216f432485c107f6268e22283bc801319bc0a180cf0f264df4451879f0f62268c051800929c935be3bb970a9adb040cb784d6196c218347a74d4385c20b8c8d44d27ae46348620084869a2f32a45a44cfd8e4e32f2673c40311152f865f38bdb0c1a2f82672c64f0cae1b22668c01d192e546a65ec5670ed116c631b9905080616c2654c2711ad9326e0749852993310049e38514990709c45a44c6d8cee5732634d3272b3d317e8c492930b024a92612d189253a16249494c119822481260acbbf1afe29cc6c1964f1aed30461be918892f709c44bd4c0f8b0e16149474c09854a23f25fbd5610e992cce2a9851e96530b449644ac18cea1bec308965b288d2a1e9489037089a4a0a53cd03921ba06848c44a718df659a252ed295250e113481e4a2b878a158494349e980d6019c28649e783da0cbc8d349e58d361c7446249e380ce01ac2884851894a0294428854893bb1c5cc7149ad8096013c2754889935a27740b9854d13ce27a444449dd935a32aa4ecc04f092a1cfc37b95130b824d2c03983d4935b26b42a69372935b26b4641856118d126b62a6871f18d226b42ac8c98935b1da40e98c72935703eca8249a7809e5d9a4d2c6610c9e609a4cfc54131fd265e0be896d838a46024b5c1532a89259e3be97ce926b491c83884a724ad1ea603187930fb21ea4bdb83c883fb07dc0fe492f8a7e511a492c3f507ad23e639f8bf70a65239624794a4912f02bc223488b8b7e16f431a4833803a206e1b68c7c8f8b19a43a347918a7e1d32389c67d0ead1c463038603072e5d22322c24504090b4e169825706a118f61848615847a55fa2f4c01d061e0c2c12194e68b27432c0d0901c8aab099c7074551811a00aa285c73f31211286c5b8de309de3692206c01d007600e4186425fa79235820fec1fb03bb4c140e8c6070c7a180a07ac67b31c1007616b86f903fa18540e881dd0e321234278825f0e720074337853d293653e445688ab114a4f7c4058835104a4d8c20684ab095a1cc439683a301ea051430684a0897f1dcc9bb44a197de12342ae84bf132e0f22092c56b0ec9007630a81dd003a07f438987110dba049425086131bda1a6c27b876689431c440ee861503a21c6437c84f10e5a224c41188951092097c2ae937b035e148c589412585ae1be40fe861503a2077412f801d09421dcc13885510a6a153c278848d0e3259140e2885b0fba142c4058835104a059c09284ab095a565439683a3074a04543068d6e8aa314d42a784f12781128600e86dd27d9097e12f8551094218540ee81d109e21c640fe87110df2164c2f49435196e20cc2aa82708bd334f465d860d2c92517a2c9c61503ba07442788719003a07f438886dd0d363344acb94351a86264c1388541293d128630a81dd003a1b8cc77827103a213c40fe855709421c444b6896b124a31b22aac61503ba07442788719003a07f438886f90dba264c2aa9597286a164a2aac6e32985154612f87111a4e1b7400e86450d3623142f4825f0c2a07740e884f103fa1be433794350aa21e440e994ab0a9a259ca4c88ab0e8e529c1a985548f231a6c1388d811156155ca4c46458c2a07740e884f103fa1c4432282710f2237046d58d810aae52523c8c6450c2a0774138825f03fa1c444198d268c8b097c3888d211a4e18540e887190df2077427881fd0c1a1cb444a936f04be19bca1a874706a6259c4b48cb3294e155652e866518c1097e30a81dd03a213c42468719003a07f437c86e30dba19142aa827104be50d42b08791106a209425f872d2caa0f043048bf90f8a15446de877331d91f164c998ef19f11e460fe861503ba0744322855504e2007437186dd0f22159429586552acd1e460ee81fd0df218540e888ab09e2097c3c88ae30df207f430a81dd03a213c4322855504e2097c33789a7134a50d42a8874706a62a1a3c8c1fd0c2a07740e886450aaa09c4b10801c8aab13c42aa84a08c8b1c443c887c50c8a2d023cbd06f0952) (q (ReplayFast.packedGroup 6 0x35e475f8e171e0a3c242128a5704ce3b8c6f1d6e11e2535e61ac8a44988b38947658f1104d629124b1c40d00ca23644ed86590de21bcc2de86490b7e1704370830f12c631143bc990f0b42165c222852b1ac60ef46f08ccf0a7e57ec7a34c458b7e1b8462295fb1e9d31162de85bf07fa0bf47a7496392c626be6bc969892c70d4c206832b0b7a16fc4b18779321e37842ddcd771afe361c2dd93fc92c7019446c840d0672276c4b18ce71e9d258e32c864908863ce47138f23135e258a5afd6950b66345a5abc06511b2196c3248369053126beb4d8e6a91b310344ed877b0dce196c37986491e7e5aac46c82951bc64dfc0a9832891b30dc4657956d1e210196206832b0b7a16fc0328b570ce62dac5af8b6906b226ba032c65b0de6236403281c1081a196c3248c4506be629c14c4dddac326002622c3652dd926beae685bba8ee16ea4b1c425199d23767078ea104ce3a72032c8dd04ba103432d86f3135e0d3c0b5816f00ca258cc298e0f1d4a09a4750496382d605bc032825d081a1dec37986e119364b844b19283188a4b92032c5c30b8201b403249af8cb61bcc4d789f182fa0d424b1c25d12c526be206836113b626ba46ec65b0de623741b288d991b20d424d7d6ab1d69258e97098532cf64a0a46ec8dd081a0574379865b069e276c3bd86590c9205cc46c8299052e5b6c62293972f2a3d1c9b589f1135e14fc4b148dd8de6196c1a7840d13b6192475a8c450532236646e88d92f2931162de85bf00765e5403582fc8aab081417a8296881b37f42068ddd2d9a276c3bd86f30b7a1b84622830d0aaa00dc60a90251d7a49145f48a23179602d429f8b9ea48b16f44ed8ddd1bfa10346ec89c90de61b843bd96cd188a0c3475e924506ca4c86c878c78a48b16f42df8a9715362a8454f8fab8e2e5e6275ecab916d64b0c45693df2a662d5a2aacddd0ef6276cb668dfd081a31144e4865b0c920a547d58ebd0aaa0dec7504fab8de61b841868a231c9a071454a81d314e531166ec86590cb6192401c818b182a409414a8c4515424914547853f26d2295a622d025139219643248ebd0aaa3bbc70986bf088a3ba42138d09188a333a2aac3850aaa3a72206cdfd13b61dec2068fab1d6a1b0475b4faba6420e0478086c11e0537d6202888a881b1dec9a68ddd2d9a1b9c37986e11bea0dc4206830d030204740c58fab28254d3e11d93589beb3d7c83c8ddd2d9a276c2de85bf06c24d3c9d482b12ade01e4072941301f618d46fa53a984924c8c6facecb0b7a540c5118df517b54d3eb6686e70de65e54190806d125537f62df85c31bfa26049a753219e221b047894dfd8ef637f4990934e9bfb1b9c37983210ef21dec6fe9282a6f708fc10e534f8de61b9c190534580f201dc44553218ca216f432485bf0d9a1b24201823f0c694c067768ec904ce388275ecee11d7a099c70a4ddd93b61dec6ee96d52d3a194432493209bbb1b9c3798ddd04824c026eec6f30dc24d1418589db0cb616f432485c3269e3774322534f9e023bbc1bf8f10a68b276c3bd86510b7a19242e18dc706d21914990c6c90ef24c8475a92838ca2192436485a70d95491e2d19616a48b2a54547853920493ae675d85cb1dc937d60f68ab89bd716f42e1803b04824ebc1024cab8b7e170426783d697c33ae42e58ed293b7276c4f5c5bd16ad276e2df8b5f1bd627ac83c85bf13b65b34304877b0ca21bcc32486e125062f84b6a8dc704820c2c0a793c7248e1b1a5f0ccab0b7e37d46f586f30b7a1b8492283091d7e0d5c5f05245995637d46f589eb250616fc4ed96cd0ef6196437985bd0c9217043709345269a0dc4186818b248a2ff47648c1518894d166f585bf13b65b3432d86f32f2a0d42655cdeb0c1a5b3437986e103c64d1465585bf13b6194432c86f30b7a19245f081ed2f2e2a7a9a6c6e70de60ab4980d35906414a0e3068b491bd627ac83c8779250607140a88eb6a5074e5c9fb49eba5061dea4edc9db0c1a27aa493c9271a0d4b261338e18a5071824324865125061b226f5c6090ef6194432485bf1bd61b2492392c8a59b2a7c3068a9aa5931824324877b0ca237ac36485bd259137ae6fa92cd1bd616fc3bd86090c921944363865b0b7a4c04789835717c2547c57193458c1a32b2980cdc71d9a172c7918edf87f65a626f5c77b0c12192432892cd0d8e091c2de85bf0b8637ac9808f2f0bda087476f53018b7a27444e780ed048e1b9c37986ed0b7e1b841fa93ad27565a9ca0d52cd8b7a4a0c964d90f1aed4ade2de89d1139e194432c86f30c925e5c65252838b7e491ec8792459afe18346c3516faf2a0d3a6fac5bd0b7e37d46ff860d1c0941e62df85c31302569a7d5d855064137e6b548e9c9bc7196c3248295055a4d626cfcecb04ce38926b0cc151b75225e32c8649112d30562e185c11bf1242ec6685cc8ef7378c3bd85bd1b3e074c6bb8fab0ef6378c6cf87771312074c6b0890b065616fc33386fd182a35fc34887172c853eae3bd8de31b3e074c6c34de38efa378a7d3ce59094e3b9277ac6490dc206243ae4ef1ad5e3d1a6f1c5bd0b7e18bc6f1877a921716f42df862f121537f611f93589bc3074c6c4490b8ef6242c6cfd70b1ac316fc6f04c15854a29ca485c77d03a619243bd890b1ac2367c370875d0b7a16fc1b68c149bf3137c9c34df7838a) (ReplayFast.packedGroup 6 0x8a4158825d1dde20de19b883703dd4c1e760832b0de61b8472f830d260d4d0e760832b0de61b840ab81511cbe0c34ad3930785c62dea966c0e904923c8c36082b8a59308a402285bd0b860904ab896d51c320b5c19b87e11e4600bc07482b90d821b1478c96c701a64df267bc3dd19ee0f9495bccab1e2d491637986e11b8e0c2cb6a4eef85ae5b5476082e31ddd45be7848f210e563e9e78d85a51e453c262de85bf2dc23c8a777c2df1cbe061c7824ee39c7655dc70c4ed783123c12766c0d31c323af40668e3a9d7b19643248eb9887e036a738c3851dc939aea0d8f169caf032406a8e349c2f08fc6734dfd8c1a182c5b04de39bc606640cd8e2a95a71a949a187c480cb0194569421f8b7e170c11d821e9bef057c9cb4ded83a62c9a6f1ce6d035a38ba6eec0390b86170404980fd00553766c878d869bab39c474385ed1cf5367e72b8e689af335e47924d9b9ac23aa26bdcd7b07e20fbc7984d7bab063d026bccf370bda3b5a6b0ce9f0bda3ad267fc421077933de1f583f11e3531162df85c32d252e3e2df85c107a92a5e78b85cb1d8527ae76384a71ca9276e70c8e1f094e38224e8c5a10a291dee7a78f230b963b32206cdf91d6909867d38eea8233196c379916e80cb019432486e10eaa1dec032826113b6103454b8119131f1014be5807b111504662068261152e1dec35f8065131216f42e186450b825d54b64877b04c2276c68b840d0cb21924370875d087610fcb4f83672d5627440be81871dea2e3c7648eed1e663c7477e8e991e76399c11680d907ce27ac171898f02312e3e5c78e1d1e323cc421484a3199d2e3e2c18e1f1e36109c4f58cce93a340944e88eaa952f1944324877b0d9601944ed8a971e822da4c5b8b26952f100428a816102be37b2130c40d00ca26243bd86590b7a19244a38b8f0eea1b043628d1719ee2a7c54b8a730dfa098427a8c4514ad33de76585bd19fe33dc6f981ed17cd33de68b85bd19ee35dc5ed84f5065e3d04a388f0099ef07b467b4cff8c9210ea67bc6fd0cb219245df826109ea2e7c622cf412fae10fa5c7c92700c92d7e202896296af1c2413049eb8b7e27ac1d38d0714ae33fc5cf87172c3927ae2de8ca493b71dd432886490dc227246bd86cc93a31b9c37985830af23ab47598405111601ec11f8513099a0c924e4c6510c921b2436689c9139f092c67349638492222a493c6490dc21d52206c0651312249c20682b1124e1b9c379824704760c824a3c5bd0b8636ba493c92700ca1924370875d06ce32b2493c9270c1a16fc03286490dc21d741b38ae2924f251c49385bd00ca1dec30486490ca21b243ba8dd50dc21d740c489631bee3aba4b1c5bd13a2273c60a8dbb0a6a35da4a3c5bd00ca1dec30486490ca21b243ba840d1312170c102820900f6090c0e5836d1bb1249e2de80650ef6182432486510d921dd46ea86cb0cb2249c22385bd0ca21924304877b0d96019436487751baa249c2399698924f16f42e08cf72b86249c7088ec108523b22493c9890b7a2a5c4e889cf124e388429b8d60924f099c77284291dd9103603289890ef619442de86490b7e170c03c8077040a18d420689270d96039c23e847901d6251c54b8dd5038a23724a3c5bd0b8201e41dc85c3131201dc10285bf259a37e475c8383070a4c1cabe894706da3afa4a3c5cb2591249e03c85bf0b7a01dc2e180651312081432c864901ca03b44f596992d0a249c6c088d90b96108c76248d99c32109c78c440d80f216fc2de80770c6a01944c4877b0ca219244b188d9152e103407480ed1d6a1b1c3ba89471ba9103632886490819258e03c85bf0b7a01dc31a806513121dec3288649153e258c206c6cb081a3bba4b1c0790b7e16f403b863500ca1dec328864901d203b475a86c70eea251c5a448d980f216fc2de80770c6a01943bd86510c92236407480ed1d6a1b1c3ba8ca9128f01e42df85bd00ee18d4b9196ba91b31bf403c85bf0b7a01dc31a806513121dec32886490d963bbc23e8479081a295c54a826114e516ee75082651d4910362de85c300ee039c1028d9e80cb16ec46c806513b63d3a032c5bb00ca10343bd85bd0b7e170c12596ab0c6a339c20289472ae25b8437986e125c62d7a4a3c24b19ce194432486cd11b337843bc45bb80ca10344ed877b0b762362491c357171d16ee19585bd0b7e251c12596ab0c6a339cac4806b1246378c32886490b761b324a3c6e70ca21bc437986490b7e1704370894700fe01a4123890f0d961b243bc990f0b42166c1ea88f909c2366c7a6494782b2196c3799589068a3c44491894702fe0d3a491c0370cb61bcc487834f1af202b408e934a91b32364491835313b6103419585bb1e9d248e032803713b61dec32886f30b7a19242e186e11e220d5c1ac8923061e55c436486cb1dde1de42d383831d69248e32886590de619245c789232f2e288a46cc40d0496019419585bd0b7e23641a9863519ce10142dd818916bd16ee2de85bf321e16ea46cc40d00ca276c3bd824b0656194437985bd0c9216fc2e186e12d56339c18781e32ae21b34c878d771afe37746c3406596ae170c2de840d00ca236419c8963040a078c19589db0b7e4adc5718ddd19592d5e0328cae92c7103403288d90672276c2de85bf16ae258cac48c450c6a339c1ff8caf0cb2192422185bd0b7e)))) (q (q (ReplayFast.packedGroup 6 0x104065937d070a3a9c79180eb0b4e072c0af81510f710cde055810f0de61b84109830d248a3b941858ef70b7a170c07083851d4e3c8c2d381cb06d201ec102421381563bdc19b8ea71ce2017c74880f301563bdc0a28213022a1ec43e1810f248a3b042df85c31e461b144c082b31da60974ab9433781563bdc0a280eb07860cdc769821f20f2054441b81ca87871f2c760805f1d2203cc0558ef7028a084c08a87b10f423b941e18e1904ce0c021e1cee501563bdc0c483c28f97017c74880f301563bdc0a28213022a1ec43d0810f0b7a170c92282091dca09741808e1905160f0e1bf8f048603021c06880a28427017c74880ab1dee083c0a2810f006216f42df85c30b820b8c1708ec11e0a4914103969d04120a2c772807f1e42097470c80d12dae1e7caeb87ca80bf02ac77b805f1d4e084c170817d1e09084e055810f0cb21bcc32485c30b821b841098e1907863b0418683011e0a5bb413588bf117a137c78e84471436285c29d8a128787017c75382130156043c32d85bd0c92170c92283c3041205f414b43c381561bcc08786e106160c0602f8dea8427017c0bd8ea680bf017c0648b7a80bf02ac77b8145006216fc2e18381070a3c8c7828ee50d8a371c0c189811d82386476982e3039a0acc12e805f0601083e2de85bf044608dc1198f211dca1b0c201863281570f0c77280ab06fa3a9a055c3c31dca084c055820f0f3a05f40bd8f051c3209a40688c9a906f169c79143c38426083c3d685bd0b860f0c70c8037011a55c40c18ec11e0a0b940bd8ea70286045407780f12696012c73c43c38156083c3ce8e6b106e38ec04283c3014520de73588370426083c3d680491bee024c75c8ea70286571c08a825d01de3d7c9a54eb98de61b840ae92e526fd39ae05580ed0426031ca2a8e3a906f084c16b8f3f1d820b947828837019e37ae0be8ea6906f02ac109820f0f3a20dc64dc0a3010a2deebda8e3a906f02ac1e1c25d0785084e107879d1d22084c70c8b7b106e3b925bdc0d119365b5a41bc8371d4e02ac0ae8e91041e1eb49cb8f1d0b461f5c78d48379d22084c70c80ab041e1e74b6c825d19363b941e1c24701da0aec3628f2284273a4410983c31dca20dc76b80f3041e1eb408a82d705ca3cfc760483782ba02ac0738037041e1efc0a3813b1e3639e420092f3277e3b4c1218ec103123c1413296e2878702ac01b80f3041e1eb412383c3022a051c09d8f1b1cf210049df43c38b8616f4ab88ec105ca3b5a109cea71d2256a46f540ab841e1efc01888371da6011467b8b7b1dca089c0558ea702863c6410983c305560e0c12e8c9b1e0a386432c8649087e060c06d8e911bd7066c71d40ab96f63b9410787bf106e3b4c67b87ad0f3a196432480ab1c3205ec7488ef51e3a10fc9c387d71f4e336a055c09f19363af40554c9b8b7a170c12e82672b423b025bdc20f0f7e20dc7698cf70f3a2dec71d8c9b1c3202147358ea7014609744a38deb1d8139ae5bd81a71c75326e5bd8e3b1936060c748818903363a9a64dc5c30b7a55c476088371da6083c3df87ad1e0a0b94b71825d1cd6023474880f3022a050c64d8ea69cd71964324843f30b52dee10787bf106e3b4c67b87ad009237dc7608b7b1d4e050c735803701164d2c0778eb91e0a0b9408a4eb98cb219241428eb89cd720dc769820f0f7e33dc6fb8b7b1d4e1e7470c8e6b04ba54a475ec8d91e3939ae06f98529bef0124123820f0f3a16f42e1803b1e7e0814ab882d704ba3864ae396d702763a446b68e7896f7083c3df88371da63b045bd8e191bd737ac782826b2dc537ae70c820f0f7e20dc7698cf70f3a05f47488f1d11b25ce25bdc1891d7a2dec7824cf79e3216f42e180d9019a034c06b8ee51c76386475381892ae23af47828ec116f70974b7143c387ba0f0a107c20f106f08f49ac47cb87aa3c5a3dcc3dd0dce1bcc37685bf0dc23c6c1f196a51cd50f0e2de85bf05fa5b1a109c5bd0b7e1a74350862f1e41083e76986e70ca20f0c107876d00c9083e3e585bd0b7e083c0a181471d4e3c6ca148f1704263c8420282fc841f1f2c01885bd0b8620dc3dc8f21041e07347608f3f04860814a5885bf0b822b8c2f68f17145f136c1ed47b98f72054c02580450f9628bc76081cd041d28be12585bd0b8600ec0408ce707ba3c643c780d301b23864ab88ee4906f089c1158ee51e123c823dcc153009616f42df80790f720894113822b1d823b947908deb28dd1ee60628079008a16f42df878f19ee0bf479043c39da601143e587b900621b9c37986ed0b7e1b8473c813b01e2049c25a88371dca089c5bd8f1f1d9a28bc03c80c528361e3c78b83c32b0928be6fb8a2f1c7606847534ecd827603c409384b50dce1bcc37685bf0dc201f40b0941b1e36566478b4df7945e3a9c0cc94551d2128be51781ca96f712d42df85c1097212f478d99331e2d28be2cc859d1e363c641f698b2906f20dc7ec8e3a906f06840dd8ea71e3e057407481cb0b3e3c8a3f0c04504561e3a19bc3371e1245bc790872b1bee3c6a19bcf2325924b34790934d145e083496492cd26863c8476081cd2d9203a4114832b008a1b9c3798325039633dc2d38f191dde0cdc41b87e104ba3b349be4a2f9d820cac37985bd0b7e1b8461f8c3b260e37f41568a2f03da2dec0c38308a69b4b2476081cd01d2) (q (ReplayFast.packedGroup 6 0x19242df85c30b821b841dc931d0c1e5a641de97552fae01fc1fd8b0d0106261c5d6859f17fa59dc5d494a90312081418796b32d42396c5ec4bad994e017a586cf37089a3cb24d1c3690409183e2df931d1d52113470c43b980be16f41dc860f123a3aa2307c05f1dbe017c2de85c12eaa2ea458686590de2196c37985bd0b7e375c7968e6113463774210817b031214c4749834f18ca2b8c01883ef019a0104305860f297604ec0a38e7b1e4e06d479585991bb52c362de891d1e490ee602f83b91c323b7c5868ba9830a268a586cbf31dbe0f042df8ba9175a39ac6bc8b0c9cd7087c18a81b91cf92eb679b86510b7a19242df86cb16162c343058b0e97533be45d483791dd12ea677c8e631e6e1bcc2de85bf0dc24914762830d05c62ea45d3860d1759397e09d933a9ca303ac0da81ad1c46382c2ce8e3b82a2072a6f5c5bd0b7e37aa70ccedf1d5537ae36193a4988b0c5462243b987723abc1dc8deb00bd37de79d84bb1d0137ae22e8deb1345329e65396989bd7196432d86f30b7a170c370817b031206141a78f0d1cce3774a5495a30b7a170c1048df71d910ee632c845d07c20334020805f0c9206cc1dc89a302f606147288ddd311a52a46f596989bef0b945c14deb807a16f42e185c100d601fc1ff83fd0056081474d8e9701de3a2c0a384a504621e524d1c6590b7a19242e089a287733a246f580cd08ba19642de86490b82111470783b9010a109c05283fd0f4a3ab43f9858308d137ae41b81b91cd937762de85c10779376e266856a9baf16f448e4da9894a5ab2655c59f1e71322e7a28f29097a3a02517c083130f3cd42268f2a92171c0c337890a924b261c49284b7097239ea492cf27097a39fa46cc1512a8920de02581030aa10cde2d38f4a8107114422a8f2480bf017c72f8c8b1d22020c0bc8ea681070cdc78f8083035238ea19bcc8b1d22020c71d8925066e1664b8e8ea7034239e2041c0831cf2012402f8e5f1bba20da041ca2f1e32012402f8e5f124a3c7419b8575007203ec3dc934b1e3e020c0458e1911b2034c05287a50fe65c9c78b8c9b87ee32aa517c925066e168479148379d2220dc0cc8ea6924b20dc7538a2f1d2224940cd943f1c7528be49288371d4e0cdc02f8e5f042638ec0d48f1f0b363c8a492cf1b106e3a9c78e83370aea017c72f85bf0b823c642d583ed01ae322c748821302fe38ec70c88d92eda1e943f98469089a249478b8a2f1cf1322e41b819d1d4d20de78e833700be397c32c86f10cb61bcc324818502f2061c29884471d220d3c41b88d91e46167c78f8519189d20de41b833780be397c64580fb029e326c19b8dab00723c7460a8da89b571b9c378804b009e139a19bcc9b066e1334645ce7919163c7402f8e5f0cb21bc40bc85310601295652a98bf14990c0632c86490dc20c026d4c0390c924d2c09088970876336a67bcdab1bb635f429a8dc0917f22fc5a44c9b80be397cbed8e7919364e1c0bc8c8a9937017c72f8f1d0cb219243708c9b1d4e0c060c281870601326e02f8e5f2fb6249473c4c8b924a3a9a180c44706012e3e024950e96f71004289492580be397c0cc81a11d22084c71d48bf8b7a16fc6eb47cb81f64d2a3dcc0fb2e190f0e35f862e866f3c7c78e83371d22146432c86f10a56017c72f85bd0c92170c37083c3131210ec3ae8209030e3b04753857b0f710f0e32c86490786111c78e86f10a56336a3dccda9178a07b454143c39e3e3c7419b8e910a321964378852b00be397c32d86f3030a062c753834f0af6322a19bc05f1cbe0cdc0bf8e18866f017c72f86590de214ac78e86490dc2027c223818106031d7466d421380923772107c5bf0b822492055c4ff316e140a02fc05f01563bdc0878233045e3b949228ec080bf017c78c80ab1dee05141078e7901e20c0470c8337022a1ec410987c301b233dc7728ed320f2087a19bc0ab1dee16f42e182d705c60b847608f0505160822180c20f1cf203c4021805f1e3202ac77b8145021e00c42de85c301a6084c08a82d705c63b04922969d04123b9479096c70785084e07880431e3202ac77b8145006216fc2e087ab0f621edc9be83dd07c23c5c1eb84b5024d083e02f8f1901563bdc0a280310096083c10987b1066e0c0471d80410f1e1e743dc8ec105c65bdc08a8e9101de1f2c2a8c5c30b8200dc2a847b980be3c6419b8031041e02ac77b8145060238ec020878f0f3a084c3d8804b0b86170401d87b905ae045407780f300563a4404687cb9c323af4bb647b98156043c9228ee500823bdc0a280310b7a170cb4e82091e420f0e12e96b88603017c78c833704261ec4107804b01563bdc0a280310b7a170c1e18ee50f723b0401d8d6d1d2203cc08a82d705c20c44b4e82091e0a3b4c790825d05161f8470c879d06011ee610987b107863b9402f8f19066e083c02580ab1dee051401882e32dee04547488005001a35b43c780370f7e386413381ee878702ac77b810f248a3b04b7b94571d210cde06280cd01a63b8a109c05f1e321f0c10980d919ee3b949a78ed28427017c78c820f01563bdc0a2803126fa0114769821300fe4d62109c03100be3c6410780ab1dee05149be8047171e3c5a107c3dd07da0f8495b8f1a80bf02ac77b8145021e00c437986e1041e017c74880f304260b5c1868115248a1ec477283371c76) (ReplayFast.packedGroup 6 0x139c2728e3f19563aaa41dc21301a21ff4019886913b636546f3883b1cda167449289d91d01379e01985bf1d5a3bac2ce8deb269e249479d8ed9085233526cac033073e2dee32c8649088d20ee2ba80d10ffa016402e80330b7a16fc5bd8ea11d5237ac9a7838b0976366c1e58cd51b2a20041d3883b09fd2dee019859d0b4e24944ec8f4a93b721a410980d300660e7c32c8649088639f47928f3109763cc40198f3313b310a42518cbe90d316fc2e083da84271ff470788691c3627644ed8e1d019a084c70349db8b463542109ce0b10d2386c4ec8b7b0ffa383c10985a51c4d084e019839f1c46382c37386f10b7e170470f84e509725d4c71281b11c1a084c4ed8d5296f71ff470780c50b3a38740668e0728aa2dec7064d51841e2eb61fa96a493b321a470d85bf0b820f6c4348e1b1c161ff47078033073e1b9c32c86f30c921b845bd8e0d02fa111c710875d19b605b40b889d896f703140d680c11c0d21a67058869018a06c40dd8e0d28aa381a434c86900660e2c70587fd1c1e01641cf8e2316f6387406c8e131aa22eb42ba85991c42276c70f842309760bea6a8ce0900660e7c37986e102ba057c9228e1520f2276c708830d17830b8c5b94bad8ffa2be47074b7b9c461ff47078b7b1c0e21a402c805d018a16745d684212bc6382c70480f100660e7c4ed9606975b16747058e0901e20f04019839f0dce1bc4bd092ed0806276c70f84e71c4a12ec6a8850096f7388c4348e0b0ffa383c06280cd01963874709859d16f6072c6f58e251c121bcc370807d02ba057cb5292451c2a0c3470f8bc11c212dee0668e1d1c461ff4707859d096a12ec70f815f16f521a670587fd1c1e21a425e84bb1c46387c2cc87fd1c1e055c57cc0c5039521a6019838b1c162be470e80cd1c0e084c70688690362388a434c7fd1c1e055c02c80c500663884bce88691c3d2be63fe8e0f15f2381c0bc8e511c192be63fe8e0f1c16031457c4ba9809200e4019839f0dce1964378859d2df630542008d7a95f3084c706815703625d9471147fd8ffa033c0648e07287e5b123fec7fd17520314abb47fd8b862eb42df89810192391c3fe8e3f1c7a00cc5d68deb1c92170c2de95711c62172c0628e330bda2be41238e4b0d8a0ae257cce411c9216f42df8e370e56379a3fec0c91c8e38fc71e8033175a37ac72485c30b7a55c471885cb006e03142df84010ffa395c71985ed13824eac83c8c388ffb100401980c91c8e38fc71e838b175a37ac72485c30b7a55c47188037018a1b9c0258155010208ec71985ed1cc21ff457c84211fea120cb8d84bf00c939860e6805b0421395e026821f275641e25f0c033073e2a5c2f68be09c8f022c9c18bac9c7f16fc2e0978e9c33067c74d4deb880637aa1e3c38b078d2eb672b95a9175915561118235046e08c42aa8ee0878716f42df83c29bef16f42e18223045a081c7644ddd9c7a5a5c723405faaa65ce2019c05f2fae00ca6edc5bd0b865adcab893ee8aab196c2de86490b863aec2aa8f3e9baf068c7434da99e8208c47634d7b89ce15aa653c2470571319612593568aa312949d1970701de154474d4bf38b7a16fc309861113811f2e02587ca97b30fb423493b309fd00ce02f85bd0b825d5402f8edf00652eb606a80cf1c25020e25d83048067020c02f969f1af631945f98ca71752375c6ed8e411c622f640a580330462018c3f98e3f18ca2eb42de85c12d3201e41f983bd084211bc234869d057636a26edc1a70105375e0418ca7034e39226d4c6a11c6a11347734d79808e011476a4cff9bee3ca2653c05f0cb216f432485c1077a56a42224c6580fe5a625f9c6590b7a170c2e0820529520ef25ecc0471bae38f25dac1491df52ea606b96ee91bb359c3068d648f832d241388bb487733d04b798f2c8107017c1dc80828c1f169c054c6c50efd024e04580930329020e054860f0106017c72187c11c521b9c3788ca70b4e16942cf8e3f1bae390472384e11b5238f23e0cedf175102a6041805f0b7a170471797551dbe3ad45ec8e9d046200cc024803d0b7e170c75583ef18ca5f5c75680a91d4235bc5f980d919fe1f04bdd8e6d01f64d2c04588dd1af208f4b6e4d799d3e55cc6b6c2d7264533fe06c88211d5e5f5c75685bd0b82160c67f846e81533aac05480d31c1e022c9c140a997b24d3c06f8c65042602a4abb8e0e81533a7c0228e891d6a3aac1f78e9d046200cc2de85c1010e02a43c7879d2ec60ef2054ce89010e3a7cbeb8ead029a05047518e6d1bba108499182d705ee02a41358ea498cb3ad475583ef1ca656a470780d318ca35b40a281471d46646c7564d6d97b23a749a78e9f008a3ad411880330b7a17043c7879d28ae3a2467f973898cb3aacad48e0f01a6394c75a83ef17b23a741188033009200f4328865b0c9235bc36588dd052a234c6328d6d1cda04ec2de85c119fe228a632c8d31c1e394c74496d70f3e1e4c0a397d71d592fce7518eb50e562fca5ecceb517b23a8c11b8edf1d560fbc2de85c30b825f5c756814d0e562fccab889471c1e09741de891d01a61084754804711452fce32886491ade1b2c5b04bd99dbe16f42e18243040a2eb632c94a91bb9183e041860e935f092c984460f8c1e017a4c3c6510b7a19242df862f12c61b32307ce4b077356a44d7408380be194432c86f30b7a))) (q (ReplayFast.packedGroup 6 0xad2206c261219e121c33d840d0baa434402290b30c0a0984243867b260a42c42758f5b084a232c4a882670b9642dc35b90de8bab0114859860504c2121c33d9305216213ac7ad90cf07ea1af435a98c7216e437c86682670b962342243c0411f82433c24390d101c24c42243c4eb1eb6433c2ea90df043e255c24386328bab183c30284eb1eb609840208fc1008a42cc11f85d30baa433485884251196099ca3e90b68c6713ac7ad90cf12ae1094ad690cc8c1f18142758f5b008a42cc86793050b7642c486f821f1386255c2e58487318e4332302c4eb1eb6098402290b3219e1a3434086870b76437c30283f5090e434410f89568c0b098434386810d1a01047e090cf318e433430290d101c2120a302d0cf008a42cc13086810d0e16ec86f868d09d63d6c10f842512ad16ee11f83f90bf618ca275c0412b523f02243c3f507e6434421290cc881b43341f998c684c301047e0826101ba42ac06f837d216d09860208fc1008a42cc8678e8504c1087e10f86a1216d098605f80230042025404b85fd0c0a0f5210fc69d008a42cc0208fc104765afa10ad46d2b625bda109c54d2bc10846338963480b30164937844d24d1016622a845124cd00363fe80330de21bcc2de85c30dc2003402c8e6d030a05ec0c48e811c9e043473b84a9042638ac06582111ce63a1cab88e6f25c6172cb67421180b203340658e7d1bd639ca02dceed0196390a02cc00d0ffa031402d818500b23aac06695771c5d01663fe800d00b601640c28deb0de605fc32d818b069e16fc9a78e3f1b362b8a02cc00d00b605fc3fe81851d1203dc379865b03160d3c37886590a621924370875d1d5e016402e80330dce16f42df85c31d42032c06c8e2f1d56084c71f811d1d520e2c10884a31d5a0854b5e831104125a7419293651ac2310461c8c050f75085632486e10eba3abc32d82931d3a16ec53485a11d6d084632d864904220a4c74e85bb1469084637386f30b7a16fcb5e83112d3a0c946cd8c1880b700343fe803300b605ec0c18e531d5e12a41088ea1019656a471742118ffa3a94729800d00660e7c37985bd0b861b84ab882151d3a0c3c10f8e2e80b700343fe86f10de60434109840d0de21bcc086805b001a00dc02c80c50cb216f42e186e103123bd42988211019a032c27585a308020984ab88deb1cae4b8c24381ad1d31121e019839f0b7e33dc66d8421112e4d2c0278d9f009e00cc07884a92c0e244478382e51d8509860d68e8c84231bcc32d8189069e1bc432c853100663bd410980590b7a170c7148e431c5a03c425482112ae238d4b6885a319b61084b0381b11bb9084601982131c8612a40c48e390de61b84971860f1c61016e00680330cb61bcc2de85c30dc2016cab8821504c2121c0c492e3069e08447208e291c7238c4253860f85ca2e12108c6f3001a016c10a8261090e062437886590a621b842e185bd2ae24b8c77a8033019a13ac6f582111e8239947638f0b1e76172c17296a289d706b474a42118b8600342de95710066027c4ed820f1bd608447338e552d6a39a42519772842300cc1cf85bd094e08447968f071d862a5cb67421181e212ec10844878ffa10366f18e8884c3170c2de957100660e7c37087fd0de605ec0c18ead1ca63a747178ea5061e129c10fc2e5019a2edc7558deb0819085600680c50de21bcc10994550219016e37886e1001a027c3fe86f30c92016c7508ead1ca6032c06c80f11c5e3aac71f821313b63aa4086816d0976060c3ae821080b7003432c86f10de605ec77a8531021a084c02d82151c8212ec10f4215896a03340658ee91dd6083c25d8ee680b7017410a821f019a032c77489db00b5087e71a8e3d1aa25b4210ac6f1001a027c02e86e70782139c02d80cb1c5203c472080d90421084e01b85c30b822e3a108c05900ba00cc2de84a72c0e353c9d185011aaa352c29b86710dfa1d149a4821480b700cc1cf8eeb1cb2098477680f12746355429c8d4a801b084c068848710d2276c107800d1dce39cc77584bb00660e7c32c8649088e2764776400da69e087c4348deb090e276c10784eb0ffa016402e805b018a00cc30792e11d5a3a7c6cd8ea9071612ec1e587bb10120034108460f843e13ac3fe80c525c239b210fc8691bd6121c4ed820f09d6084c06387fd018a16fc83c821f1076183c73f8e871cea37544a3483b93d63a8a307d079043e37ac37089db041e1924492883b15f25a8430781870eb92be62de85bf187630fc6118be1077127ae2df8ead1d6a366c4a3c72b187d24964a38989248a41e410f8deb13b6083c2df860f2d4230fc6118ed9097624945d48e3c93b71b9c3788bad09cd20ee01985bd0b7e2be44f589db1db220ec7a04af98de61b8418685bd0b7e305c60c8b7317c2540a4edc033094e62dcb5a8c2290d3121c275821301a2034c3fe80c500661bcc3708eab1dd23cc49708ef920f2072c0ab8e63248a0c342538bc11d89121e243821301a61ff4755815f09d62be241dc5cb1871121e06284eb2bc61004275821301a21ff40628ea1090e1b1475b44eb8426034406987fd00660e7c32c86490b7e20ec27588690b46083c2ca8e6d1d423aa47578eb31bd64d3c25e84291b36111c66a486981a61ff443444eb90d21b9c37885951c7e13aa434ceab0b4a3ce241dc21301a61ff437386f11076) (q (ReplayFast.packedGroup 6 0x1cdca7c48a1803a22824c6c01d25c525eec5b98c892e71bf4b0d49338e0226d248dc36930a11a7e39c869e922f0de4c4d49118cb25f42486c0352e3d24266b98032920b19acc4f4115800a101412493c2802f03c408a4003884a001c3cf80a50006002c00b4903872a5d52480d7032d21176600e85d891fb0c54a3948fb91f646340df8fec91f706ac0d3903c91eb45841bd921891e30ca41908107300923be86e81ad207123ae0cd8fbe91d323a429c8535131523a64bb85431351238e2a083a724d9237e25480f10276581a469c1a703463f02468c58322f122f642a9637261505d6002825702e908560e68214861b007418648bb899a53ca45cd57d039522d606e92e09033054cb8195c5025e04d426e960a902f0fa425180068f9b0014b9b46399f123e743958f988c6b172c2538bb68c670e2c1ef83ac8c3300bc063878488af17bc40b84568c1f0c7ca9683228b9b57fcaf48441052a176cbd844198df61c1c9af440d87ce0fbc93543358cce1c64279964086671c642799654856b1194437854f26c6215ca6c42ab803a0d7c184407386fa0de48aa407187d20ea2037d8b7190613bc642406d88ca118463140598d1600f6148829703b2081a01dc00500964f5a01cc7050a7a517449b403780461064c469379088d006631386c6802f00d421283e72905004e32386570531001647188d3002623a400b860913b6001447e88f50c26240200bc06d00e2001415c801311be0ad401b803b120623f447588e90e0e1a4cb3588bb0d1a269414a401391d6001447e869311be0ad4481870708c2004cbc888ba8027001447e84610d260ad44818675081201b403984210906241446f8017007601c4009854d0072016445688191056115c35183c10c1200645fc821d11f617b48c84039807a237c01d91af007241d4171806f2435004e48287d50025016633a87070e8e1d142148332803300ec01e86090b961f32009c00511fa118434982b5120619d446f870700da01cc2108483002602fc01c8037002e006401d803d00e208741ea88fb00b20cd415584551f2a41ec8da91cb08521032155c00511fa118434982b5120619d446f870700da01cc2108483002602fc01c803b1fe23e941558ff9081b0b943a685ed2cb50cd615a8903006e3e442148ac1120101be037807106890cce01c803700763d5c1728f6a855700dc01e902108523d52016c1a70372427200ac2e32249001646f80051209002639093e4800b01c40378345066624041ab87070d3a01c4039832f002a171433793fd115a22ac45893df0fb620943c583350c1218d439795333002173439a86d70e3207ac1f482e9028e129c206939d0d821afc002838700de01b40168013017e072c7ee942700820aaa002c147005a001401b802d1ee23e0c06a858911720c12002c0cf0012000c00280a32aa65392206d8d711e10cd600a832f007600f419a877327d10cd6197801506ae4ff445588250fb622b49ef870700de01b401c8037005a004c01d803d017e072c8938335234a3e1c9109069202a54cc39a81eb00820fa40044335865e00e401b802d007a186c30c83352582418c7c0900b0286033c020808527a10cd630c861b065e00e401d85cb1d06416c7f78f510dae0b040a18041257262dc3ca4015807600f400a891111e9005619783350ee6635c47a803920d600f4911806f002a006403989d90a220f5c91c84a702624d6c4b9433592f60cbc30483570e0e23bcc5b85d52b3d0cce48182b5866601c430782b500de0d1431c803900764fec499890886671cec0368071117a0ae433e860f120a3d7c4c486990c7202f44c6897b00de01cc28a82b5068a09742068039006e00b401e8917123622d448684f50c6649d483f8f99206a0ccc19a83a5018e5b0a45ec8bd11a2302431c860f006e00ec46ad1e51efa09ac8ce48d18c1e18e4a9b48bd8c1e00dc01d82910c7201bc03882b511aa0d1445e832f1212486231cc60f120a01b401b803b00e21dbc15c829111761034482876f0c1e0ad401d806d00e20ae46048639138e464c48d46398c1e01c44828073081a1dbc31c806d05720ad460489b900de0d14c1a88d0937300dc01d919b1ef609ac8f1460f86da183a4bdc97b1371183e1b3806f131a01cc28a860e93cf1c2ca93499f933e4cac601405980b24084811844b203d26364f3877103a626324f3c40d00de00ec03898bd2f9e0d1447a890111be279c45d4a978a765462514c42723cd24fe00e92d0926700e401d82df05c2417a484c0390076469c172906a8c1f01c40378345007200f449f89090c1e24ca4f5c3a724e9276e01d803d3145276633d803b007a639a4e1d94d10a9255e29e87050cea517442a4951874e151c4a3d4ff27b24b02492c0431cbd246620b96f8922319ec2f148d386c20ad2468c9170c262462465c04328b522a60f6990a8bcf19ec2f3486984d2466241dc67528c920260da81ad21551eee7f481b11f5d0ad615a97f48f1b1e346014633807200f48359223095248fa307c32f20c918161e2932c8bab51dc39a45bb8e12513a285d479115113ae393801d058a142a243c3a7258110363878a28856b00741628c9684c35db422684ae843f011402090cf21663f0413084eb1eb61814206867f0d0a4c142dd90b121be0ad485b826711a6234410f85cb21a210dc86642b581be) (ReplayFast.packedGroup 6 0x3d5e1bd91d69eab40c40d090d49ea33eec0d2902c9dc760f47718f9f034a3ea273ac8091ce93cfeac59587200137463088dd098573cfc61591fa9e7f16242c291f29e573f6c84e81bb227d1aae7508e748d53071c0e480808c771aac31d86a895a719a437d8ad29e4747641bd91429e43440485c8f1f8362482278ec2a51401197629c858e8c97192c32e84449e374ff4381958c94170a945054f19854a27ea57dcafb13f13c2614e8f089e2f44240d690169e1744548be819921a93c26a08838306fe455276fc1431dbd2c267d090490342410257ac69d2d162c2457a4f0781963f8a4f2c63713ca0202782c2a514090fce02783f301013bee1b6877e9df308b44514ee5809a3b9277bc0d501b245ea54cc6130c162a62777c0411f71049e07881269dd70f9449240838086020a774d0e3034240fa773c1a90342437a772c2cb0056075c1874ee3835206848234edf828e04ec8534ed7827a052c8224ed58b861924379951106193b4e39082c506413b3682c892521593b160af97409d87154cb184ec188465c4275ec3e7279d3ae61f38eb89d77021c75cc38b1a313ace8a8913f06fe4572755ceab1d6608d411391c49d673aac8df822b23ad3aae114823704664702753d1c7044e4762319d5e50c651bbe26a86ee911b0b344464ea596c211942318cb88bab1bec1ab832f0baa5732750c1b3033a06bc7d748098f7620240cc819f1f811eee75088090f753a867e39087037643c274fc1450f291ade35b868b05753a5e74b8e9f1f36108c7c74e9f884a109c93b4e9da00e44040d690b89d2f49c47cb842925253a4e803844d23dd297652e8451089640a2748c22f0466467246ac3e70005099e46a8f6f04cd3a3615289fc9d1716b42d487cd82ba03ac3e64e8986ae567a742c1410976140a741c3f1046e1cacbbb427b88460f9c06984691042207c3fc879d25ea5c92101c27b03b307641014e7f8bb65e8cb8c4e7b81ba5bfc1e945f781da1b0c201848284eb075c2fb804d07fe176c982827518c65c8273cd60b2ce520260cd88089ceb3f2487281a1211139ce0919361033206847e84e71a20e412c17190f694c3117c5304a5f88ca297a737c0df010139b691d8427246139ae025804d063d08fe026823f0101398638492cf30651c36384870d17b521a67c5886904ca09ac7bc486990d23db25a3d5f925292c265a384611611297e2308a5e9cbf09ac628c5cb140901b60368c5108c6312a72cd101222a1a848914e57837a426a72ac5810afe4a3a31ac2e50c69347e2ac85571a3d36c69e4825f1b6139462e583eb0c41393e0b98c6d06a1391e16482049c83125453f48a781860304010807704351d2e3b898bc8b1f163c453874a890b1214a1e4e3d8cd611943554e39891e102c1d39555327638dc435857d102610aa71bc3a7289a5552422cdfd108a584271ac07d29c1275698285df25bd231646289d48bbf188c2ef4e33872a0eea718c24704860a42717c67d0d321dbc3634d3d81e25ba2696c0d32e713466b9f84252bed2bee1528afa9a230b141844cfd84820c2216dc5b505ca0b6cc1885d08be3157c6968d110be2157468c8cfd0ee234f269dc6470ec934b669685530be209c46b34d2d8be2157c69d4d118abe154c2f8854d0e42344425f8d2c9a231534b9787430efe074c2af85f11a2124be205892f0a7e59c22f8c54d0fa908e611c85f09c5b047c186435f811e02da10bc2170c524db2100c35f2fd6094c16395210d0e0804c2c45f98bf24b7a715c739321138a621c80af1c21388e7ae8f9909763e4a70dd8dd0b55385623e948c98770d8461d47cb86ae1d3207fc0ff303d1b6e24786da800b00143e54e13800a5e5208cc005023130560028c149933001464c49a7800a269a594c0051651199600286649bbf00146ef4e11800a6212168c00505a1383e0029730911b0014446461d800a1872706c00530ed382e00298229c13001496e4e07800a5ff26f3c005278d378e00293be9bbb0014be94dd5800a5a22165c0050595367e00294cc89bf001426f4d95800a4b626b9c0051ff5149600285249ac3001495a4d51800a54526a7c0052a9133ae002941699ab0014a0c4cd1800a503264bc00526a121e60028878990b00149cf4c6d800a4ac2631c00526a53106002934a987f00149794a29800a4baa015c00500550206002808081070504041441f883e28a48f9842523d128a62148a28883f3ddc7ba84231ee5099e7c682672359026e04d841e9877001408c89c698731c0c97d4a7f8e7a29fa60cd2d72e25305e1b083088ddf1bc437486ef0dc65fca604c69b043930160eb82812ae2544433d97c697ff0014200939297c34f6c0dc81a7215d26d638489b491cb1ce447248b982ba22e25e0c2c719a1277e0ab939684bf15d412f49958e0a277a31fc63f1329278638289e0975b1c1467547378e061cda0bac09902e90ad629b82b48e2319543884ba98dfe54225aac70916a9116e34a845a971f19c4c8a4a858ce22a1257cc67130c12b0600e92e4802f04ec00b43c787be0f1a155c2c705552a5e1ac8c6c93b700745ff49d9803a537a4e3c01d297d26e600e962686130074184430f803a0c3a185c01d06151c5600e8714843f010c10f47b3803a1eca36fc6df0dc21b8c36e8090936b1dbc54b49a98e2e598a44cc6851131269633f98f68e6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c13f905b030656a439a427f8d3a04fc14592d70b7e18dc0fc8443050a262432c86f1016a14ac13f428b8d3a04fc2df863703f2165c96b828b088702d4b89428b850a262405a8183270e09fe66d8da483f304fc37386f10de616f42df86e12ec207e40ad818111f209fc2d2905b1e9a386475a427f93125f5c32c85bd0c921434200844319b63d1c7998ef108c209fc6c041f9827e5d842df85c1326600cc2de81f90aea168482d8e691e9a38947a38f371e5a112c13d41f9827e1b9cbb089892fae196437885bd0c921b8439e869d25ae57d41b4852b1ee634842218cdb1e8e3ccc6c08460827f04fc0c0818309d20a3c4f1813f050e165c2d285a10d3a0a2c34695ff08820ff42888d7302aa407c2208733082a0eec3469497302a57fc2ba873d0d3a0a543d185dd03f217f463181090e42088405f98410f520e147ca47a99d5612f467487a8851713a42cb869d05161c463ea863685171a7480f84e9051e0da4994813f050e165c2d285a11eca0a2cb8b87112e2e51547ad4eef80863bba388cff51a563eb42549169226e1a848b245e387fa60821dbc1a520750a3e03f905e851713a409f859707fa52b41db98210a560d947ea413f827e02d4274828b080a14442cb813f04fa0a3c0aa974d050a16942f195a91ce9178e202851102aa056c34e873d0c6e1a6c331982102721c742cb85a50b4256a438885fb03a63db2145c13f051e0a2c14284e90bc61dc438a85970b4a1f54ad4905b1fd63d840b08f569ec3412c75045e38b4a178c1fe851102aa39ba143c07900ea144209fc4e90b4a04fc2029062827f13a43b88f750e2a1a1c2cb801d0b4a168412e818f02b64c8c288831b07ba0ff4b5985e304fe0a1c7b28575261a34ac25e900b208240843508fef0846010c09f8f609eeb1a74828871d0c6e3dd2831d8af0a2118de202863720bf01ec2884f7589d241442cb871d0b4a16842ba8369031e056c991851106360ff402b905b1eea12f282dc1d31309414627485a50e7a414282cc16129225d62828c36901fe063a814ce732129407e65095510a214056bfc8fd49fe3524c5fc987d07a600a410d46ab8d561eea596c37d165939bead48ea09813075c6044287a03e3dd43509015034a066487f4277850e09da695cff122ed33a63509028996b0924737428984f20a243314461996a34ac65a846119d13eee7dd92170706475a825c73d026253cc390960aa09355f44dc98389ecf1934a7a44bda3163d9c8bd9187097a45c2823c6472c7933c6309861119e141161fb83d89fd743cc7f581b523151cd67248f4d036a3a6a2fec73d30fa2fe497f85fc8e671a3422246d38e661b4c39a4097812e030a5cec37906f644fa5cbcb9d172a14e45cb4abd957a119456349f3854a27ca146c28d2ed52f5634e98eb0c262f52752cea516913f8e8ea90f9036a3ff27b8d66106f60ddc9074de9acc20df47b847a99fee3fd48bd914b22da3f8c6f48f07226200c40a283e50bda1ea2816c18f050a064200ad04d002a44ca6f4d1791fc611548b6443db27e10f46f44ff7808e01140208ff6a047090c1a24ffb8042408a25ed0ad084e12f27b9d74f2b923fea60cc5a118313d6ec2083851eb537460e28dd09ecb3dcc7b24eef808e3bba5d2c69d174a118cc5d4f5786fa3d5a7c0c1a71f013dae81686a11ed512f625e97289adf1a742df862f1add410687491670362428a003c429000d3dce06a8f729ecb3dcc06c80d11ec940b60d581a321bd40a689f81bd21393f5601198649f0340ac2bd902c9eeb3dd40cc819f21bd3dd684c81a5223d1aae40486ab1faa1a8480f4f6b9eea4c347fa91391ed63d82795cf5b1e5510361f0840c9d433e047505023804a05da7a8cf5f1ea206840d490d09ebf3d7c7f14dc58c9e3712086c10d18813f567738fd4a03f407c0cc819f21a1408684e86a121593fc689e86a1230d3eb67d68ff49f9b3f340d0908c9f1f1a848af8fee9edb3db47838f8f22c63fc415390e51fb606d489f4ff18f2a249407990869f5b4bf49868ff11f59407e88881a521213e4622a92249e7f035479f4e759f2239d2750cea11f8e06e48434ff59fea4142783cf071e7d3e0e77582a91e7d3bae7758f82a02b42240cf90b69f230e14c204f5b9f223d6c0d490b6a017429490e81b121d53bae766916d214a4144775917a9d9b1a847664f0781b23c1a003c007201600d43c9879f08525c940059482a0171e7cb024ecd9d9a0f848b85001af4e00aa7b5c45d01a63daa7fdc5c30ded3fe61328a049feb413435090589fe3117476686a11ed53fbe89986a122a53eee8af838123c53ee60b7802a9f5b4bf449290a49f1f010c7c74fa7b08a5e927d2c1a31f653e8e06e8e3a9f4355148804f9fa286401c0d090b89f37450c0cc90b89f2b00b47c8c1a31f6139562c0858923f92d1e72a8b4680071094b9f80030f3e185c3fc83ae9f1f01047d74f8b80625b027c3c1a321253e0e826912f228208ac7b54dd19ba22d2268cc3e71a3139be0248e6e9f033a840d381a31f593dee8a191e5070247627bccf79252e0f9493f4f7987de0f849444f758356068c85b4f739ee6033c06b8f749ee73d8406991389ee30dec8e745498a3215227b7d0f51fda06b48574f6d9f46415c0da9048961320245844f6ba272450484e83ef12493d7e85281bb22f13d6e0d081a52009) (ReplayFast.packedGroup 6 0x35606a94f300ae006cb9740d584f6035434e8443016a0aca221c05700360354233869d153232da145c1a9034a3f1206ac50d0802015c00d827b08ce110ca55869d208a56a42418f2b084218dc21c83b71ce608d406a828a8a1b015c00d827b08ce52ac34e85af2be656a4286428b8516060cc258e7285170a2c58488090f761c440a185dd09522432233c27b01c61a742338ca700ae09ec071801b29561a7423399052bc6168c0bd95a90a263c84350903f21c606ec95444678d3a407c2334a5d86fe490a233c27b01c6057c0bd95e30aea168c02b801b29561a7431b827b2b52015c00d94ab208a1cd4399851308ce12a428883fd24f21a848f644678e6a144c72c80f31e42119c35082332485119e0188eef1ef233a42898a5d08ce1e5252eca5d302611de06680d9200d110e96b80e70b5d09ee22181551b4a09ea221ca8d0886015c00d827b09d2063c2d7847728aa62ac7959841070a39ca221c27b02be5cac2214e75a8aa063a1dbc3b730e539ce857918d03763fb265cd007037e482213dca8d04f52a66200880c86372a64502427b8d3a09ec2008287090509ee18d886700ae006ca55869d0c6e015c13d831b050e51542f14cb78b5e13a218dc05700360c6cb9794f28637015c00d94ab0d3a18dc02b850d04f71a7480f95632e56015c34e801b295618dca75815f0a220ff418d857504f65cbcab2427b8e661cd43d485131d2e297413d8cb9196e184493c4e6f81a2034c8fc4e5fa05e434c0d6911291f31da43b586eb2a79144e86a9295037640c201cc40b0071115622a902a881b23e43d48513084e02943d287f3081a29742344e47a13606948904da58a225f046d24e19a3be465c72f91e89bd31a7415c45938b2645826d2c3fd088135ce774918e803713a400d8d73050e51526b9c59900ae35cc00d450d84fe3ba47cf86a10a1935ceb8e8be09a43521c24f451381a603640668f528a1b3d548be401b8a2613a42cc859500365f6c0ad80570a220ff4355844088875f74220401b80ae144c27485990b2a3484ad4828f0d3a02d4c8b80b30a1a5c340aa801b080a110a690c4e90b32063a674c13b028a431260ccc190321318e34682969853438c85c86a121a930660c780b506e1302679f8f06951b1a7480f4a278706497a4f2c381247d246e29b8a8c91f340c488a81ad21a923be477911c91d73c247bd45e384fe39640cc8f0b05ea1a8487145138d3a144c2f1815b194214423d1c7a321ea06bc85745138bc6056cba584e90b321a7428988eb050e0302475c05708851ea67be8f9d0d423e5a3d1c19d0346426a39ac73520c1178e34e85e309d20a3c2cc818f205a645a2f1c69d0a2613a42cc8287051e015c34e818f2b52110c20289e502aa10d2221c27f0886178c350941e8a2710042ca8e350a251cd684286a120f9116e6608cb1197e116c6634733a526481435092a68e233f847e6819b03323eda355d5a9086917969029061095247b22f1d4231cb11436ad48057086b3dbc21a8fd70342426a25ece6f031d0ed689c83b522ed110e13f8e59033640c221ac19b03323f121dac69d18523c7429b8afa85eb3e6c880428ba05239cc475936084ff4ba48a142218346069c7da4203a15206e47f3405780ae1a74bb084e90aea16842d289e3051e0a1c15d820302b6020418d84052fb608840c0817f28aa3cacc258f5f0d4212f2110d7db0d3a0aec06086aa840713a414789e3050e080c0aa808107fa1dc42d285a12ec2015cb8b8131026a62c400f8107044202dc0c8830713720dc2110c2032e2e13a42d2818e84070a1c22194550d3a080cbb087108407110c147976104062fe4a49869b0e3a481c1e981612ff23f54aa18ff08407110c02b84e9050e1a7414782bb13c616942d09761208a0bd4046818304064ca40b0801d01020ed482d81d31e563d4477b984b054e3b32101c44305ea060c02b84e9050e0234822869d051e0aec2d285a12ec2088439e86dd0dd61b9c3af830b0406416c14542038d0a1784c5a820308690886307822103a609fa17ad04509d20a1c14789e30b4a16842ba9761032e1434994816105ea007404083fd0bca416c25e83b79dce0edc7e1450d89d216942d08057050e1a7414782bb208a5d847b285e30e4214322f1cf650c1e14361108eab03a637a47b58eea888713a42d297610d3a063cad48057050e0a3c15d84432e9a14322eed10f034a423a286ce750f75110e27485a52ec21a74ad48057050e0a3c15d85a10d55023604680b6860f192432c843e850b0de489a41f98616391c183405783f202d402b410d8de61bc4086413f85960c2a02bc05703f205fc27485a50509015e27485970d3a1c4402b844309d2165c3b88715051e04fc39e905926521c8495582c50ca20c3c37b8c0911e1110e27485970faa416c2d2869d18320a3c0fc813f26660a2e7b88f571f1e450202bc1f92b52015a13fceab1eb63e0a02bc28f09ae4ca434384e903a6165c2d2869d183207e409f87d500ae411432b93330526302475581912e2e3e9c7c140578e7a1db436e827f00ad0a16bed8e6e84ff289c2f195ae83f31a7409f84e90b4a16842ba976103f2056c18d8511080a524c13f80fd2e2e048426b905b097a0a1480f8fba850b056c07e8121203e246a13fc5a5032507e609f84e90b4a065a09fc69d027e16fc2de863703f2)) (q (ReplayFast.packedGroup 6 0x4fa7d8cfb1035e06cc7de4b47968e3f327cec1b3035e3f025a3cb471f393f365a391828c5718b4315808086e70dcc7ee4fc587f652b27e1c3fb304134c669890ed03663f927d8cfcf0372424a7bbc0eb25c1262e7d88f7692bb435c0d791169297252c4c5894b0a8225727bacf752401349e33f8d269edb1b94192494b8a8615144a548879eda221a7ddd5cb00465d6a7dbc383070247527d8c19d034606ac84b4fada08e5ec27d3c64f0cae1b2a7ced18d0afa45f27cdc4f309de332a7cbd0f503663fb21b9c1b321cd0a161b9828522893e561be837723c93e1e931838324113bc60ce8f869a6306740d38fce926b03f401547978f2e24d2548cd930ac234c2101cef10405297e5268a5f15211e5e3cb84a3094a41b27c7c3bf077a01fcb844f83895241fa0fcc28103f13e064bd8d5e80b317fc9e580589ef74a7486e84bb25093dde87881af21553dd68fe8585227d295690091fb0afe44f248dd8bf12362952615cc2b2af244e42c1913a9ee301e4c814f6f803a5892422c69110893db60d181a71f793dae073808c9ed33da427a84ef16613da659184f3162d1c0e38287030e0e2eda12dc3fb07ea0e72047c663011e096a7abcd050a8236127a8c23d323930967848cda91a33d2c7a185851d6d097e68b8c2504be15b40e284a1230115e62bc88d0984b367c6124f3f9e7e3d42791cf231ead3d961bf913a894312847b28d56984b32240e28557184a3d9627984ef1b0d30962b89180981f303c6124f57a4ae456c2bf925c9ea3495c8ad858924a123464688f570afe160494548d1a2fe46142be91768af315e44684f239ea23c8a7b0c47908e602027afc07d31c93cfe79f85850b0e493a728c2311ca13d6e128802a9eaf4a442c4929886e70dd41b99132981f303c8c1858322f923467ab88d1230115e62bb857b0af245d27abc5850b0e4a32790cdb11e413d56073835e9ea70d545504f518aee15ec8ac4f3fa2b2160c8ab4f23a2ba161492c4f218ada4a9278dcfe9037242aa596c64d0caa1b32193c3270d99245e48b8b2d229d3876019842908463872785cf0b1abe14dc6654f0b8a6a150467149878ca219244c386c69e1300cc1cf80b516f5232686d88c922353c1e0d981b921293bee7fd8fd50206400277bc40508021b2a778c1a3034e3efa777c40508021b3a775c03307d60f7c796497f865e2dc24a7c97f13620e9c4a74e738a6a15046704dd7838a46126e9d0370336446a6e8c1bf1fcd36ce15682af0101348e2a985591a4535be33a854508be163a66fccdf074e36ca693d5e90d9531a66348c029a4b63ec3aa4cc399861112653c1a7194d34367ec843499e318c4b91938b0a2903fe07f869d2aa2328428a4cc3882a57aa62fcc5f198645f42bd9294998715e42c3918c996f19543238dd2994f06747e94b45837a06fc7e24af595ea06bc0d98fc495eb3f5c0dc909a944f2d241388cc2922320041e546ab924e23547a543b584fe39ca145d18919e240e213fc28b325103fe35584cd02aa244407f94ed2f961454399827f194e0ff42bd8b4904e20ed40c184411d2e330a488c6ab02aa5b9a355d4ed122203fc35549119dd603fc13f81a318511aaeb9197cb02b624440c186aa9223063c3a9d45517c11d4611a92968bc743740dc9038876b09fc72c85e3033e133465340ffae4603fc34e877d0b7e16f431786e70ca2578c3b68d27099a35bc6e88dd681ff1a7407f91030ef903fea76869d0efa5c8c38f873d1dd61d443bf836706de1d4c07f818328aa24445a284450ec632cc57a8f81076903fe34e877f0ea63bec3be873d0ea203fc0c78cb72b523a840aa8cb32f96289c2a985591a4a07d468642d185a20c8a65bd7230e7a2bdc3b180bd1d41289e65b8a27033a161c8884eeb8d3a349a46acc1519b502be06988d4806f02bc01b48f18dea23c2130c3e104c119961b486649dd3610c7ef423b84760ae2773c66f1e351ade12486b69d0b0f8c7424e618a76398230cc0e92c99010602086188be71c6c2f941278276049a76bc7212a853b360a18ed69cff091473f4ec3882a580a755c151272d18761b0861c8b63092c2d846958dfa563a2e6c6870b99115e34a845684c3034c1304bf78e0e2fda6eec6611bb9391e95281b72239386688081b7241136fe6d281ab308d00b60168fb103463f6a6d2cdbf230934ee8c492a5034a437267dc19f03523f4267acec323a533c60d492a4937b14e458c49a1808e010481348e991d225fc4de853d134132de94892010d424a8a039c0731e450fde1fb83d49967320c58d47518ea21dfa658d0c1202206ec91d405f81a6017a653d2952bba4822584cb9d23aa0df48a840d599e2035254cd889084e10a490d4a8dad1e52741904a27a31644fc35091789013494c918838122f11eee15289fe83f309040fc4759a0e2419c16f905c8e23199c3368a0483f307e410545138a2643d485781b1231918de28691888bbb509492145139c8e06640cf90e08a1b3da4214916a881b5744a3b92b881ab33ec67a401b951a006a02bccb1196614f465d401b89d203540ad801b00ae10340c28282881b13a400d805701aa056c14180d502b614441fe80570d3a006ca5586372f8213a482281792fb61032233c7590eb61b7469d440d8aea558c39987a91cb2021c206445588aa49ea221d2031c323dda13dca272311) (q (ReplayFast.packedGroup 6 0x2f7a0d0ce870342392208ec42308dd027604e811d08d31dcc032445b81e24e8a08ec4691c7e0274234859b1322116c019839f0cb216f432485c10bde2ff4784889702fe062c620811d171917be32c86f10a5616fc2de862f006627247a084a30c4111a64c885bf0b7a18bc019839f060e11a41e08c4513923ad47a08f370946108c6668cc5198e332466586fb0cde1c5c34885ef10e24cdc9b788850e8e0e0c4604c458cb216fc2e0932507b511a6019839f060e26442df85bd0c5e15d460a89c91d6a3d0479b8f2d08d2128c0a58423071612d417d49c98b7a16fc21e8be31212151c29e8cdc88d300cc1cf96c7060e16fc75a8f411e6e3cb43fe84a308460e2c6638cbf07520f143e4881f08d1264604e85bf0b7a18bc7a381d317c5116e2df85bd0c5e02742ba803320f2274c4cc8be31e82116c2cd8f4d1c7e3cb4310838b096e108417d46219e9a1964378852b1e821b9c2708f2d096e32fc6a5853f1aa9116e2df85bd0c5e274c4cc8be300660e7c18385ab1e6e108c60a80650ace116a04ec09d0dce19443b3409d8b6630544e585ad1c7e1b9c32886f10de61924310857309ce053c4d593231bce0ce404e899106120904364409d8302062c04e89c8932337ac4e788ea8c4316cc60a89cb0b5a38fc37386f10ae612d42738621032220dc0cb46219e96266483c869d132219443248ed10d9235e46e38033006a3adc7a18f4f0c421ff46428c452d953b466f589c893a716fc2de862f00663cec7a38e67094e2f8a4e5c0331e963b7478049c597c63d3a4cec04b009e222c6d5894d077216f43bd8bf31212272a3bdcdab1116013c02585bd0b7e26744e289d31bfa0ee2310d6a1051a00cc01a839f1d6e3c0c7a7877b0ffa412c3104ecf9cca3b3c1198ed09d7f1bcc2de85c31d7e0822780d70b17c716f42df898517c53afe4ba830a97c716f42df8be2813b196432d80051fb202724a5cdab009e012c01985bd129a253c4a58cfe9cbb108c79c4265806616f475f96a31cb908567868eed1dfa3b6c7648e671d32099410a4ee19e1a3bf41bf8eec8c6b00cc37985bd0b8655c40c2898d1d9218d47334edd89463d0a041c4a301050a5632d85bd0c920a549808a04933326640194ebf80663afc2e58f109d533aa411b822b1da13aa678082291db93a3e32d8649052600cc1cf85bd1e1a3bb47a38ec91b023fe24d1ce532b823aa2376c033073e1b9c37886ed0b7a170c37089a31ee539de77e83811e1935e69a78d789ccb08a41138ee0976b3d1c2c28f409333128c2548e6492eb00cc1cf86490b86090ca88494d806616f44a68975074e26625c6c65b0de60d3c9918a431d1e39dc0d88f0e932326440194a43aada290c5c6428d851a2ed4756507b80660f9c1f48f30a0f35b7ca6250759e8a3ccc2c08eaea0e309141844ea39d5e3a640cc8e80851b05340a58ea2811f0a3404748dd969209c446e506fb16e2b62836c4e904bd275633e96508597007402689d505960c22834cf5f1f4d266e2f6899a9fc362dc7e649b1969226c430689b2911701ac034888a9a271a6433f94b3012d0c7e11c831e94ab344c52a4fd78e7e4bc2753cfe11d4d3e5e7cb81a7033a3f5a04bc0970cc5419e83381af0346439a833d09f033a422a831d4b31d413fb67f68322a0bf602c510505d87c20f24a51846ca0b7497c92d858324a926461ef83e91e4d24664c8891881ff03fc00d50598ad65e6c2b750558e4e0c92829d2f907a907660ec933d041541360a3814b20994116822928e901b603c03f880ca09708bc11b91bc85a31c9c16850458d424a82821d083247e0b8c8dd4b47ae462d1a81dc64f27e540ae2fd937a990b1614c674c51abfe1114642835090d349848d5924910d23142307c7270c1d409e0a6814520dd3b7eac8904520553b367668ede9fcb282c5b04c138dba1b8c2724b73a0762dca551caa3065e2b3a4bccb4904e225e44be904a88ab3f9422a497f92fe304a7f2c44b08a2409a76fcedf1fca0504821446988d20fb41f383ef24e511261d98448a0a3074c5df5041931241025a7c6110c262d3a825c3ed060941162bf857d22ad27ce4f98ab2a083094c34590471ece198a5eecbdd16c100f6346803ca0770cbc60d502f865e308a139c1ed0ce609ca302c71b0c09344e2778d12a057494c2c4915c9bdf2fe45714d8386520c8cb598c3e985b360c6818e611bdd2ce65008b3d155a2cfc4998b3887af00a41eb4b77985a2dda497c165125d231e3498611118d40a623a867f088930b61978c2c999f074c667502183a6345280fc6131409402e14385aa8eab19f43ba87549c0351ecc544d8b8eea362a11dc23b049261f2186c2c5061910f621e8e00a0031c644b94ff18df61cb21cbc39701353fbe42788af2a8d3fb6c0d83289fd7496c86584b924c5115e1e284569f6f4ff43a3867714093ace37d8491125d346e68d8eb28c9b193432a86c69eeb1a849444d1b9f6e48541c291e09a1706dc0de908694ab342c27a8d1a8aef29542bb8f749fcb3b3476f90529fc308a411991c29d3f08cc0658e9e9fbf14942984f9ba29e4154171912c949f3e6c27a8a4e9c6b38d4b0a4f9bb18a3612689cd1309e6342a7abccd70a8215146aa84f31ead335e7cd8cd69f9b31d42798c7099af32fc27a8cd69e0f3c1c7e881af1f7d3bc677890ed035e429a7e0c9d91faa) (ReplayFast.packedGroup 6 0xfc01980351d023b6c7948f47027a08ac1c585ed12221e12002c05700660e7c2de86490b86001404e8295060e100478496d304ca53dc28a8e531bea54440b084a91d6a3b546fc8e4d176d099614a8033073e225c7848005060e10045bd8421013a015c32485c30dc20bfca7b85150c1254440b081551daa043470981830eba396c521826485ff00cca7b85151bea05547348e87034a237c7a696971e590a5604e8057052a0bee2de85bf05fe237214ac09d000a015cb9194f71bea3ad414a98f91e6d0a5601984230b0e289a099c033073e360414a409d9d5e1ff4002805700660e7c2de85bf09d25c8ca7b84b51bea3d1c46e809d0102269c2008f291e6641d4023838b15ee3a0409e82fb060e04ca17dc04700663d1c1f58035073e117c21283c71c4220043c282350462376c7768c051d9104ce0198f4707d63abc3fe839f0ca216f432485c308d21b2c17d95112f7a04cc12e8e212d7a4d3c75488a285f700cc1f58035073e360476483ab04625202099c5bd0dda5ef40cb409d806637d47a383eb006a04e40ad816102aa399c77e8e8101e208dc465400580ae00cc1cf85bd0c9216fc37082fb11ba02745bd80050266150c29a8999121e4e1c239818b0eb911ce2de85bf1b9633dc3068db882670014019839f013a2dec21080570b7e16f417d88dd2af604cc32485c30b821b845f1847307aa17244c4875d0876225c0c58209188241e407786ab0ffa16147938da912191aae4d180328b93001402b85bf0b7a0bec46e83ad182a33dc1e5c60d277635d21d6cd851ad230546af400580660e7c04e8b7b0842015c2df85bd05f62374abd88d11d5e3cec3fe814b1c7e3ca41d084a71cce243c44b80051d450e860198be3121a1b1411a8eec813b015c2df85bd05f6237404e82ff8742150429b82ff182a356c3068d5c874300cc2de85bf0bde14d417f8c1517190bfe60a8f0a813b015c2df85bd05f62374abd813300661b9c37886491e7638fc17f83a113120eb427784a7316e0e9c7338d97013a139a1d6c03300ae16fc2de88dd2af63abc79d8e3f1e520e2c023814b0ffa23441f58035073e2f8c3628eed046a018c3fb83ad1b0225d481243a180ae16fc2de82fb11ba3abc79d857f00660e84c5b83a71be2270c60a8db6874300cc02b85bf0b7a0bec46e957b1d5e3cec71f8f290716011c0a587fd11a20fac01a8be30d8a3bb411a80630fb21fdc1d683a1096a552c30683ca87430bec01980570b7e16f446e957b1d5e3cec2bf8e3f1e520e2c1f580470ffa052c01a88d117c61b14776823500c61fdc1d685c9149e354ca218c151f010bfe02b85bf0b7a2374abd8eaf1e7638fc794804702961ff401980350dce1bc42f780d519ae129cc5b84e71cce39449918ec92d7a0bfc73b42fb8266015c01980350b7a19242df8f471d6a3d043fe8bb507d2128c0a58d6512fa30546ac828d1ad6336c612853f14d20bec182890d096a21fc79642fb8b7a170c11181e9040a3b2a146cb490b7e359c38b85bd1aca19244c4843b14d658743e0413380ae00cc1cf85bd0b7e1704317813308420c1c23983c31bd6273c70b83d511a20a347678b4904e2359c6878f2f071624341e287fd05f63ab2099c05702660f0c355413380ae55ec09983a111a904ce02b957b144e16fc2de85c11d5e3cec79987fd02960e84099975307f20d0425a896305fa3b6c7328978874316fc2de862f0c921b843ae8a2106ce3272099c03300ae2d241388eaf084a388437386f10266353427388371d32066cad48e428267015c5a482711ad600cc2de8d6507423abc79d814b1e5204cc2128e210dfa33fc41b93872886356202bc6e70de2015c3a380830b2a256a1dcc04f00921bc437389ad1116012c7438e491e5a4f347a640839116013c0258575006616f43708dab1322020c23a8949129a0ee44c18547074e1d544e640839322222c027804d009600cc1cf86e70ca226743bd8b7b1bb6020c5f18bf309463b6446240839dd6003401980351e823a1c0418f2c932336ac445804f009a012c2df8f471db63ca467f899a8e8f015c44585750dce194437886490e8e1b1c4b2859712b726b44f149538b7a16fc4ad89550c1a254a4b2c033073e0c1c445804f1dd6012c006804d006a36ac4a68cff129238742118ddb1e623c940418e7c9293013c025888b1b5625341dc804d0b7e256c4aa85ef09e23b623a3c05700660e7c183899d009601243a3894908d2108cac049498092013c019839f060e222c79b8e4908462c344a4474780ae0124027804b0dce1bc44c88f45191611544d6896480af015c493877100c9027621d932280af015c04e85a10ca21b9c2ca876500c90fde234970a80af02742df85c107ee015a234c5bf0b7a03546798dfd19f1015e32c8b5f0de214ac2d78a710e8e00cc1cf830700ae11a44e44b8d99be183466e40578cb21bc42958033073e0c1c79b8f2d1e9a108c225805696bf29c43288649013a165c363874700660e7c1838c1513925c2a538c09d0ca216f432485bf16be18bc23486cc8e8f027475787fd0e8e26442d78f4514e2326c0d28e8094e33d1479484691e66112c7a38033073e0c1c27685750b7a16fc21e8b8d01aa26141d38d3714e234ca5c6c033071616f45b0905d0c1a34d24c8c5971e951d1e2de85bf16be101477682fd070a3bf22f7c5bd0b7e)))) (q (q (ReplayFast.packedGroup 6 0x3682168c6090a150a562878be0851b55d49c842699c021c5c11d42659dca5fba11dc6912efd08b6116984f035206947de422da9ba460210ac1d31aad083e0d58d0a834306840db81ab037e3f1a0d0cca721e206cc7f441339c0a615c6c4411987ce0682086d02f16e902be73582d0813b01dc11d408b89da15da041cfdf26e101c62ba84a080d715d448d40338a6a00ca034c7711b15019637488f080b710c47e140578522110a001c3e70005013e00e861c807f1c2c16d403580623af2019c7091c71003638d84c2800b1c2471b4001800201ac033800d0a2a0034000800500660e7c32c85bd0c921b844c880350eba3bd40c3817d088e26649c38949129e14dc4bb403580022644006800500660e7c4a588e916f605ec9c3400d8002222c0278049000a194432c86f10b7a19242df8069001a16642d285a300ae14ac1dc89270d8e392c21e8469145e14fc4b4400d8aea0004041896480030014019839f0cb219243708001001a00d40af803f00ca016c3ae8ef5030e05f4223972329ee145417d89a719320f747348f371c4a3cb474d84a91d75016e002803502be0004b73805a80cb305401a800d00020014019839f0c921b84032830700b61d744938ef50efa387407f8a271ce63322032c005006a057c00096e680b73054006800100660e7c1838cda807f001401a815f00025f2a01ac6e100ca00fc02d8035001a266460a8001000a00cc1cf86590b7a19242df85c119b633dc2108b7b02f6414c03888dd07960eb2038c0331e8239a474d8f2d028e5c42032c00d00b62664000800500660e7c32c864917c601c40328ef5088e38d2032c06500021dfa038c05b006a3d040068999182a0004019839f060e3cdc66d85830519019602d8035001a26644e2405b982a0034000800500660e7c18040358b7e16f431786e1006a00fe5108064806b00344cc8c1500020014019839f0de616f42e18cdb184a0c1c5bd8645139e06244c68e5b0f822ef429c8bb2801b00040068035000a057c32886490a2a4e5c77b4035931e3d1c45f800502be00cc1cf85bd0a2a10041838f3308d22424232845f1a6900360028033073e00fc1838b7b030a05ec0c48035001900fe60a8001000a00fc7a3805b030e06144ef81332d7a3b8202dc001182a00fc7a380331e760fa473389d3094e17bc02d8e21084a3ccc7a586c51dda155406889251d0200140a880012c29016e79d89d31e8e000400286510c9205ec0c4809d0d963a3c75f80ad021a01360a89614807f3cec00280330cb616f432485bf0dc218bc34e804d030e05e40c2875d1e1a3a64710808700b63ccc21280d32e7e1e7c3d28f4b0ff21fccb70803f1dda0a5cc5b826914a5016e6f589cf1dc101363048f3b006616f432485bf1cce129c0a3804d1c423d2c1e196e11e663bb421280af198a37dc116843b32163332026c00503123d2c2df85bd2dc23b849a292e1000900fe01983e90b7a289c6628ccb19823334038846b0afa1bf4337838d2cdd00d66f589cf19ce385c1228214801b3d1c019839f16f60c1c2108f3b000a196432485bf0b82399c4e984a7028e414c7948f4b0d8a0e8402d808b2ea1000600280330ca219240348001006a00040348c15000a00cc32486e1001a00fc02684a31332387c0c384290eba046417f404d80d20014019804d0bdd00fe3048005038e01a437985bd0b7e170c77a8185031227244cc92832ae226349bf8e5b17722edc3068bba801b0004019800d1e82128c1078e25085200fc0348ccb0b7a331432486e113121d5421d8a49199224cc5c9420f800200cc0068f4109460fa40348575000a3bd40c28e69007e154421184b51e6e083c2ce8620801b00040348c15000a16f42df86e10c5e1d540068265052a061c08c8c4d05ff316429e8c4e852b000437085bf0b7a18bc3aa800d04ca266401f4265800a00cc026c4291c3a169c713403f80d21b9c37885bd0b7e331c6628ccb199a3eac5c98c3b189900360008069000a1b842df85bd0c5e1d54019865b0de619240c28189133204646268423001a169c6f589cf19ce3c4c18582450526290a006c00502f606142df85750b8241ec7988e631d2a5c1c25a97531e4a12dc6558f348003015c0348575000a00cc79d83e900023d1c006869d25060274710804d02f23a64043803f03431094069973f278a11ba04ec005031218d4786400d80023d1c5f181d31e9500060198f3b07d215d400285bd0b7e18bc006869d1e660274710842501a611bc410881f0ff21e74000409d8b7e00cc79d83e9000a15d42e0818502f6399c74c84a701e64e8c25a97531e5212dc7a2859f1e9501a60028033073e0c1c2d385a308ea272a01ac5a50b4600d43638e5d07ed015e00285a51e95013679d80050066399c25385ef084a00fe19b8f32806b16fc2de862f000a16942d18405130d0006000973f1cce021c0bc8e98801b0cdc002c033073e16f42df85c300ae0014034804d009e222c0068eaf1b363ad44d989c11bf208144c489d70a8a3c244aa400d800a222c033806900d6015c019839f0b7a19242df85c3006a26c40068585007e3c24a8885151116013c02680330b7a16fc7638ed90b96270201fc00d000a16fc02b85bd006a26c44a985411305003600280571322003425a89e8806b0014445804b00920682006c88b009e3bac025800d009a) (q (ReplayFast.packedGroup 6 0x482c3d887c3000642e40a880e300ce0b7c2018de3047e088c12291c3233a011417181f12dea55cc2e291ed04ba10e4be442df80ce000c85c815123b201247be9205094a15d43da87f52f12482c3d880311de647e41f688cb096a59cc09a95a900a64df47538e910bb20c742214067a3b201247be80032172481425285750f6a1fd4bc4920b0fca1ec43e1805d119612d446c910100ce47e40e6d5a908ed019e0718003217205449028575080616746f1823f241209148e18549233a10840e681b5200d012690284a50aea1ed43fa97890fca1ec43e187a10016012402e80cf018e232c8a19007096a16747dd9209096e47ba024d20b0806481404f8003217215d417a914302a216740758de3009208fc90482452202470c28c919d0a925b5c2a582e303e210a41358ee68093100c0a880eb1bc608fc12291c3233a0b8cab9817d04cd002e3da87f50f621e842769205000642e42ba91f90b660fb42138151119634b425a8fa080071b7c22d806720c2000c73782de800715d422d8901240a243c8ff806720c2000c00591ed23f20fb40ab910109fe47bc48681851efa00bc0438261014a401c3cf87a50092037441f97bb0fe63a14111846f0c3e4d5c905490d884e0b7a27fc57508b62404902890f23fe019c8308003001647b43fd9496801747e41f681410246128cbce84ff00163a7441e95a90f3a3df47379724800747e41f68141220212d425d91ef030a3df47378087084e02943d287f3292e11bc8f684a31a32000c1c4974924150b7e0c28f7c80cf4814480910100ce129448691fe80cf24048809205027603dc22d91f90aea045c3d887a1121e47fc1f693a3096a12ec8f7949723da108c6968f7d01c656a423b806705bd243e4809101121b166478f4901920224260bc90609203481422d91f92d02401c484813b01e22402484d68102f2418490284a523fe166490481bb200d240625c85f5ab7a5dc222dc5750b3a168c90491ff240a116c8f683e9120112e60bd8f7c88b7167490485a323fe48142ba8ef312120e4425c90610362116c88083f1241658042fa85510376572c80344b98b3a12e490449098b3a48242ba85a323fe48148f783e31203116c83084b9836205e4880445b8972129422d47fb9de60bd48a1815702f21fec85c80fb13564c54991860d09aa38620ffc3bb03fe34423fdc2f5228605e40d791008dbf450c17ac6df03823e7ca3182f48dbf1b7c0d592088dbf071436f91ff120212d426a84dd09b647bc4849061006224341f1804702961fec18284a52409243606780c91efa56a480347fb8ff6070403947fb8ff63bcc0a985bd11fa00748e1822b2e5a482a484cef31356183499149018ff604c403a819d034e4404a2a900691e3320c9d147fb8206440400f819b0186401a36fc19d03564404b8e920882973bcc0a58149027a050c8ff91d9217241844d580fb2fb60c6418986df098e0ee2033c06700f601f435442df827603c4492811704461ec43da8a2907e61fec3fa920b23da0ebc30d93d2839b036c12e81cd05be51b483042df81b6062c12e91e505be55ca053d2331f12488c053901691d323a48099231089a48a2474c8e9201a112c80748e988a23e423e0c7c1217d21960e28cb28b03162491b43b38b0215fc91641db86ca094c43283b303b65502346c14d1d05112616a816b28d50ece19f80b506ca094cad28ddd267221949b382410d1a05ac0b783b300561acc22443b39bba554415c812101d25a140c683b31f7122de45b89d491bf19f43b78756824b1a649a3943702fa1b7437192c50249198e33b86628e9f151c3a748dd90aa212c405993b05ca2d5246acd63177e0d5c41d48d186a205f4b1f47038cea1c0c3a648cb894a13fa18dc2a5063523160b28434917f11cc99748978aca3f54445c56707a5100620089d090ff0d6c4f34837a5b654ec502481983ea294a3fec2a513f11fe662a89591bbe33823fbd40f09851bc609b81050de1025ea5980968fb360e468d4437886e37f45ac861316b510de5a98b4f16a1095612a8f5a886310dc21883c28f8312ec25c92288ef7083ca4581a08e8f653c6c341a5a196498c0d291608e3719d43378cf28def1b94190420f841e262a379c01d2fe11bc64d5965d06150f1e34083c68ddb61746d7982906111b9e33d862b0d8d1b861ab8b6e8d570d5c1ac8a1a8cc70d645d6451d8916147232dc36113b1156e2ad89e08ca30d8432846598abe3452328c01d058e130c6a8848b125d192678e8b3c88af1c6c22b4645b0e21282000c0011fad076600081d88c6b000468940978002025a310c0012fd10a2600082888c3b00047aa460d80023dba047c001011d17be0008efa864f000419345e780025cca13bc00104ed172600090488b87000473c45c18002390213ac00104e90d7e000835e8b7f000448045bd800220622bbc00114fd13ae00084ea8aab0004594455180025e9a269c00125dd130e00089c682130004084409180020242250c0012cfd11ce000960a88d300044dc4447800255a205ec0010179110e000931e87ef000426943cb80024c3a1e3c00125ed0f0e00086628773000437b43ad9a62219c77843ab803a07ec2f343a18df61c146c3438d800250ea19bc64f0cae1b1a183c137026a007c03a80be860306f484f42ff9bf60f146d142fba0c60d4216dcdc90aba) (ReplayFast.packedGroup 6 0x3a34483490d88c647c2484d381117244ea00cc69708f60062460d03b0f9a3392438c699078d09a633486fb31720f14438933704d24dbc44287c506fe2302332c66503b5241e159800292030fb41f8927c91cf195c32780bd81c202f2470c48b270912e61b39558807b12e401e41db8972076a328c4b90ca1095625c82548dcf12e437347cd89721f32465c4b920d922fe25c8c508c5712e431540838972020a12fc4b904bd17be25c85ee916712e46d9413f897204fa354c4b90d51226625c8e4e911b12e4714487d897231920bac4b902e921e625c8bfe822b12e408a4847897226ba421c4b9193120fe25c8e0c8aab12e42aa4665897219923fdc4b91bbd1f9625c8e108fc312e470747cf89722232027c4b9009d1f0e25c8e088f6f12e470347ab8972379a3d3c4b91ba91e6e25c97148e8712e46cf44df8972137a376c4b91b291b7e25c8d608ca712e46a846338972353a2fdc4b919d5160625c8cd48a5712e464b4525897221e223cc4b918d9111625c9308805712e40154081897202021d5cbf522fd0b2e25c82cb0ee60eac3b084c30a4a10c62b584b906c22f021e1ce5523e10eae1d586990ed90ece1d9858124610eaea8f82cb0ee61c7c65984e9075619fc33084450af205eca8e43ab89720b2c374877308f20eaca8f866104b214aca8e817d02f24b847e043ab85961dcc3b780a90e3e13a41b0832799663c8c045c37501150b2e1b082cb2f3617ea165c4b90d3254fc163801d0cfe1cf436486cd080611e4319963b0e3e33542bb8d5107ee0f0c1938431092e154464b8f670756194c16583090c0e4c0a329c4b90496539c4d781968c6712e434c98f30cfe1b24366840310be4fb49ce955b10fa1ba4af6863305fa3b0c0ba90588c6712e4163830b0612091408f8f608bf70b1c34c953f27da52c49ce955b10fa5a34374809909721bb4c2e97cd30520f641858ec3126917964378465108d163e231858e8af706e484b454b8d320f0a1a1c34311d515267c3918c89ff2df45b9853d16ed13462cd8a788973241c25c88e689930a9400144b991c21c8425c44c7a466113491544b9859a4ffa23bd299097233646ab85351b1e11dcb3e44b98a82355a23bc4771b2612e46d38997302112e66ab8743321e4a7a23bd2990972369c23b8cd91aae14f46c7967d02e6322225cc215317a5f3c5e18a8106aa49641b38c8888ef151c6ab446f92ae355a22dc6933181115622a8a868887064cc52819687af1dc4a55431d85662d7400142f781ce02da037c06f1f99022e04591fb23fa15ec89d42f58eca1b74a1b42f3813a0ae216fc69909a508fe5748357154908ae4918cae844b26ac0ca403da9965fdc1fd80b52bb222cc44c803c83e3194c29f8fee839b0acc8ef41578e020d54a5c414b9fca000a0a4c191032a038c0e54143917e1344a7941358ad2006a006c3c5001900e633a8038824f040ca6d40f78b6616bc1e5974c81bb0f8cb82404b8c66045a024c383000501161bf80038096000c17a91430092011474e80dd02ae072a024c2f5228601140258e9d0092418417a9143008a012c8808e9d01ba000caf1920523fe1f5c3d8943f0f425cec8fc404b85ea450c02290b9009648240dd9681200d012e902804b01ee47bc17a9143008a42e4001817920c2049c8fc83e1026a401cb9a91ff097612942c193a2826b481417a9143008a42e40bc906102f63df409391f90276012c00185f5094a53b48ff412785ea450c0be91e502f2418407b91ef008a42e400192471eee47fc8ec84bb1a7a046e3d587b7024d012e17a804b228503de17a914300960bd48a184b9240a0bd48a19681200e05e4830811b094a47fc26480f682370bd48a18045217204ec00181170bea1ec48fc87a101d60fd4bd6976c81ef0bd48a180031d8a1792062c0e32bc502ee0ad97db135603ec9919315098e183205cc2f30771019e1fc902b0bf60f5a025c045217203dc0788909220101160018fa3200e054400181cb2c2a031407191f91efa01140d99100808b021405c815102064814bb8879b0f4e02ec65c97791d25002e063802f27e25dc2001c0032172002c02591ff028e418407d814d23b2011409c8ef3024200742de8e188097002c02591430292476400190b90286418499182f71f29012e02285991c3101160058003217201148a1817920c2051c8ff971d009501160a5800b8dbe002c8ff8599008a4404025d6811971011600190b9001647fc02284cf23de12d42cc92090b4647e49028575036a401c95f8049ab523df2022c00b23fe16649048003217223648809673003e06d4ba890068017000c85c800b20c21fecbed400b8dbe012490284a509da000c85c804b0aea002c90485a91d16482c1f88045096a5c1c4659101108620f408187cf0f5a23f48e1822b2be2045a022d20b07e2481400190b90aea23648809707096e47bc1fa97752ce5002e00190b90092054c90284a5006215d4779859d0b7a47e41f6806722021f5c07997070f5a002c25a8f7d2ce604d40128315238601140e687950fc2089490587b32339019e2ce91f9240a12940f880668093481425291d900921f5c880811b0dbd07c6b4084768237046c170817d23c9019e00190b911b212d40a88103240a15d42ce977923f25a047498bd9084e12e2024c6df23b201247be9205094a15d43da87f52f12))) (q (ReplayFast.packedGroup 6 0x7438c988b180e1d5456a8ae12b2e2b92168cad903a62b9c37f80af06062b6cc5e8ae905a227dc19194a685a302bc1818adb15ce0c9457087a709ae0b4456a432586062b6ca4d8323914a4d8c5f78ad6815f2b640e98aeb15ce2a94197830315b647dc44a936f064a2b94ae88ae9015e0c8a192cae706062b6c552832515ba0cbc8fb88951126208c42484f103a61244575873d0e321a641b58ae3295652842a68ad70c52189c42a950b0d522b5409185230c6a23121b5c82315ce0c0c56d84f103a62bac55d87210eca2b5c2a68604864b2bac5738aa506062b6c38c980d15d22b64278840d15ca264c3908aba86470c644fb4303864a2a941918ae915d60c0c56f980d15ba1dc456b855f15ce635c572856707ae2b8c308832f25524904b96815d0b610c961918ae915d60c0c3a58ade86072bac1918ae915ce00044fb830315ca0c641928c3303ea2b62192cae70aea41bc1918ae915d600044fb830315ca2a94573893315c20cbc380866d0e3e1224571869b320e1824369889b1056636c56b430395d60c8c5748ae717122b7456b830315b10c8e573832315ca2b641928adf0a8613d437d8ad70ab26492192cad915d6159c56b81d30e3e2b9c1918ae50df652ac5718325305e14f46c88adc864b2b9c38b832315ca184434986690df622b4455887510562094463845313c2125456e432386462b7cc6b8aea86470dac56e853906466484457878906490dae27c8aea868311a455d432395c20c8c45787890a720c9656c8af315cd0c8e29c8ae70df65124a868ad513ee2b643d38e8915490c8629a8ad886331a74152890685fb27dc15984c915c90b3e56c94390a861e1a156c1c515d221dc56c429388ca26a213cd84d20ad0946384989d09550006345843b2e1e000207ccbd5156902c634e843680b3549428f840b15dd00f6795984106fe3ba2000c36f007a02bc6598001303a54bc37c8ad900b202c407c98b7065e09441ae86130da6226c41598871895094634e847f08c209442a08c5284a348bca38928a81f31a7423f8ea518ae328c333869d074e238c42297432c5a37ba058c03d015e02c202ccad9007a02bc05880af06de2ad4c5b952f2f9e32cc000869d03ea11fc5d2805917322e44c43855901f1016655a98b70a820d749458ba709d251c4a7685590ad2202201ec03d0aea016201ec03d000107ce60196e508b502c6000869d06d501661b7868b00b232cc057c7712f9d016663c8c9d03a61d6a01ec69d12cd000600080692f9d0006659803d1222000402c836f0d6254da02cc6970d3215d41b797a90472016405794c70e4e1b9419440af86de4f2cc0e88cb11721b747b6405986de411c05886990aea016471d88ca80b30dbc09586972f5208e49e5981d0dca408c5e64001922200f42ba836f0d16016400080af0e4e04b40958279009a54dc9e5981d2a5e1b1499186e5059e02d405882ad04a20a4c0f981d7068a0c82156c48100fe081c15642cf86de065a156c2910526573c05880ad04a2095404085fb04b509e63458e2f0d9615d40959397025a4f2c991891b06de28b449e40af8002016401e85750d1602bc3658eab1c5e15d41b788ca815f000401e857506de02bc45b804d119505267af9614815f5ebc2b84001807a249402c8911007a15d43b782cf000201fc03b82ad0902647a000c03d1222016405785750292531c05882cf0ede0dbc34586dd0dca00741918d8305fa58344658191182615bc000827920d10526488857502910bf6ace8f77323d05261b793cb303a1b74372832311720522167c36f311602d4bdf86dd0dca0c8c45c8e31029358340cb40af8aea02bc9e59470815f15d4057851529ee13a41e7860e815f15d40ad816129da0dbc0cb84e9015a1c9ca7b860f015e0f44bbd4059922200f42ba836f0d16249c360814909d253dcbe581550e4e058416782fd00b10b3e12882cf0b6e0a4a17ec0ad016a13a439385fb015e0bf437294c685fb0dbc345873b07720c9438787b306822f3cae7839c82934f2c0a4416d858a0074bed85e706320c2a0a4c03d124e24440a4816d06de607436e86e5064505b635f876f0aea22e4b59957d108e05b42b7857882db15d41b7868b298e1b74371870f032215e446582fd02da000427383d104a90526c2f803d124e1b0435f891106de1a2c0a494c729961b7437186e50e1e2f3c19083110682573c149839d0a62094426f4149a646249c2ba836f0d161cec49785ef076605440a443b3924e00f436086bf0ede15d41b7856f1dbe0ecc2c4857f070a0f0a2c4cf6506fe44fc2be91388aff16242bf837f23e90ece1d9914d229615f48a8492f807a1b0435f836f0e760cfc0ed97e7208205ecacd8f3f18560dfc8328b1915de14dc91792350b12453a493c03d124b0dbca9b491b8ff62baa488c03d2f5e5c3c5fd460d8e4e1832402c4ef1b1901be2ba806e86d7201405a868b12223284aea8cc2807b0dbc1b5988b03b6246c2ba803d19210dae48d836b27961fec5c587fb0ff22d8419781c518e615d4c5b85411246453ca38917e924753b445c923486d70dbc4918b61123615d412e8b1919c207d40e2836b25b663446da832f074e2d5c4ee86091b7a2fe4ba19223117245aa491c57512cd246e5b0891b0aea5f3c28b81f50ef9246eb878c72922302d41b7936500b25764aff490f8d3a) (q (ReplayFast.packedGroup 6 0x534c23686130aba2fc2051c055148901a60348a95133e2992034c67103da00cc64e405596022c9c008808900aa235c46d80391542028c03488dd06ce2a7c3098a9d3196154c65440a38b6a60cc57c8e611096202c0518b5480d30154044801111ae236c01c8aa106ce14ec2e281652c1208248d4853b074e123c338840b0e1616d4034842f101e202c5aa84ab01470b744728729153d01a60b288d711b600e455083670a760e9c338840b013e01a4215880f101662045aa4069810e07ac0f38165074e123c338840b0e1616d439c83ef01a6028c3cf87f10f260cb40898437104e20c49b187df10aa0ba415e82c1069e1e0c12685b90aba157c43d85eb079900e629d83a70ce2102c38583570e9a00e445688ab27be20444059555085e5e7c21b81eb010e0fbc06993d080ab02244a881ed090e2be4542886b02ca027c4178b55021e2dac1b3819480232c0400888bd2616218c9b181b73065004600880890a2e01546c486670e1614fcc1788ad1056620c68a401180222c9a02ac3c318f1004602a801101121c2c0348d090a7a19bc06b83571a0e1d3419788ab17ee209436b992681af0224684853d0cde035c253890a81af175468340699a0619f4034938918b501560088055316e341a02ac01100aa33bc29a895f12c2123c044870b02223424337966f3242642c48588390f3222ac0f583a510b2202c2c584ad01ae044ca5d41118a6a257c4b0848f0e16000452b867303da54cc128886310d621b41d283a326c61e2441787d31806146c25686430826044c088858d0b16035c23594bb1042207c3c1879d057e0754b9f822704dd01562a98cee8023123c044870b0b6a1ce420583a70a7619c45c788bd261616ec108886310d60fb42be9363105e60cc5aa8437010e044402a89bf002221042ae80aa80ab0224985886b105e2e3c431853b091e1c2c21b87ff115622f42dd840b042215f422e83ed09da1534069802f00aa073ca7f81df13de534c9ee41df80d216a20e7d30b171e218c9b198330a76123c38588bd0b76102c108857d07da034c0e7405581124c2c5c7886326c660cc29d848f117a16ec205870b042215f41f680d300aa073eb6b87a50fe608c202ac7390b6a123c20583a70ce22e3c45e80890e1614ec108930b10c621ac2dd83ed0afa20bc9b19833010e2d540888055002221040f58223086e1ffc455845d01a600bc2e2825d29fe082ca69846d103a073c43d868f03be14ec8d841dfac5a35240f78d44839f088c12e820b00aa093c3c0855d03be0e2428183bd066244ac8d091b3038e5cb2008c0d3005e201c3d0846d0146113c225887b071e093c00840898b8a2e7c490891f177e102c1d3853b0e1a123c1e78575081a15340448b8f261616ec10880d310c621ac27683ed08ba4d8c417983316aa10dc0438c0d0f62201c3d0937d0146088c12e81e90416073c118d83b08d9073e12e82230d3a0a842d5992f233658b48ca4089973e0f3c5d78bbf01122134c1d40898c122efc338853b074e102c9ef88112aaa10acaa7823101a60fbc13580890c7e56fc0e7426b977e0e9c33888112a9e102c29d842b01a611749ef9555081a15d42e2870d123e24842da8e2b0d3e1a3c2278be508da4f740f7881f17d21e7421b882710164d8c45589370e9a09acb6b4437891e14ec1d38b55028e12aa206c671177e14ec1d3840b123e24842da8855117a4d74c9d884d1096213c304823107e2204440588af0856553c5aa845d01a6051c3c787bf039e38ac34f868f17ca07bc1e8d49b17d107be034867d0d8d073e0e7863f03dd0f3e5df8b9f17a6267c5d743c3964e0f0c1b397e516410f0e00083c32e7a2c721e1c3c314e65e1c5df89331b0d0f0e1e18b1b0ee2243a1e1c5750d3a0f0c3be831c87872c644fe82a50aea2c8c3098933155600741b182c707860b3c20582b51c7a2c5c441871f0aee194c424851c8787622c57743b38dfe1c0437e8bb686df09640b7834c86d7139437a905486833f8436943258aa61564630432383ea2c6212ac53704a90c86074980f0b650b3e29b853b16350956bff886e824b071495c94e30b2103d657582d115be0c0c56d8557038a0c8457480f5047e0dba07ac32115d20b3c5728699024a0ab400e83410936127456c825501ea134c56a42cf85a22b7c0e28303059e2b6a190c001024b0b4456f830315b62b9c27989f706421a64191829d064a0dac1d98ae90cfa1dbc09281490d990ece1688adf038a0c0c56d855706b20dbea5e8ad886d75fb41d6946312d6221a192c2d1060613a2191c2d1060613a41688adf06062b6c57384f3064661749cb8fd9075a55144434323864227dc1688adf038a0c0c56d8ae709e6000c89d876f2ac62ba48018359036647740be90fc864327dc1688adf038a0c0c56d8ae709e62b9415982a5003644ec56b93a112190ab61688adf15ba0c841818adb15ce0b4456f84f315ba0ab455289b725750ab61818adb05a22b7c56e82ad003a0c0c56d82d115be2b9c1b6988b15aa0ad457289d515d503d6573830315b613c407a42d185a22b7417ecad9015e0c0c56d8ae706462ba4575856503a652ac17e8ae315aa2b5c9aa982d15c90bf6573830315b613c400e8547183e50d428588ab15c218244058825125a135c33d82fc81eb151c60f9435115603d4570432395ce0c0c56d84f1015e) (ReplayFast.packedGroup 6 0x50a492680472e3649540288035018a3e32028d219045208cc11b822f00d247248f29265235a02949254035806a3b14925402f81f600bc0288f8d01a60172028c02f00be0144926405f81f60544ad49779203a009c066816680a3014492580fb008248640428185221a41cc92d925f029a3b0402ec05d24a9014607d8041243202140178185221a41cc079925b24be129402891e50fae1ed43fa815100ba495482d80cd2f12407493283ff196901762ce804c80a341cc028805d1d3e40740499750805f496c07d802f1f1a061492f9073094a0214886907301e6010490c814d00be493402383e30f2a08cc117806923ca46b492581f90b8a012a02fc085221a03cc07d80e3008248640a681512b5205a40298795044608dc5149264805f010490c925b029a021488680fb02a200bc92684db02d25de4bed802701de41ccadb9255021e017c212924b022601a43ca410fa92e323a017c085221a00bc020921924b6053407d81512e063c5402383e3021e4df43d881cf20e61f5c92f41cfafb607544d5410f810a44340438041243203ec0a88233046e073c03491e524ca07ac3769254810b010490c80fb11b25c740bc84b509b6496c8139073249a05ec7c69681203a497c04280c7094a07bc026925f24b6495482d8427021e2f620f7d25b07c6011c83980312432409c2ba859d060a495403481ea81230c5411e88fd004a086a020c091203a01040d9910c8083024480e805301f63c542de801d02a22364093971d02f205ec26d831524b641cc92f8f8d249a47240a384a507c65d1c06380410f2a1ef4af841eba496323c75c409181f65a0478a85bd0dba0544b8195a92ea2065400f809083d30e1400140fba2c203ec47a896b033a44320f3c4a524bd077e12e831880d348641178069235903ee8b080fb034e077a07dd16101f60634a3181a72039079606780c91f1a077ead4901c81f7053c07d84d51e2a04bc0eac60d2645073e0a780fb1e2a08a411b822f239249948d685d90b7d05a61f680d702cf56dc92a4069a4323c541148233046e47248f2806924c9044e02394972499043e22696812039035e1f183e9249a0e4492540a58bb23c5406b80a52432043c0848473022344340d790ca821f0c5c2fc40d78bb2090478a81012b69029608a925b029a0cac1f480ef003e009c0eb839f048241cc09f8c8f2d1e081c14085c51f1a0294214925e814b57bc1d7405f80be56e2051c38b07be0ea2050c0a11632151c6e040a18a7614fc6be409f848a176cbd195ba8113195c13e835e80d356ec013827480c7146458c405586e606740d38fca807f1c5c335861104762204c4140398d22590a008c357324e51dc95e400580aa001401f8039164e018c00881d308ea19fc21f80b3165a0adc32640118b8a00fc01c8005164e01541cf891d00221dd433f938901e90046008853d16d5004623a81d300222fa45d78a230cc64a4c225928480232dac33789470021018e002803f00722c9c2e281d31349015600280390b8a00fc5938001321e2caa01fcb2700c6123c2e2870d000a108428b8cf5007e01a402a8baf12e225bc6a4816902ce19bc63781db14ca0d6ca7f81ed1152251c45688ab114a0e941d187d10fb64d8c28d864304e6501c13680a5046a1e7c3c987830226079202ac069164e018c28b8cf5000a01549c740699a2e000459380630a2e15bc67a80691bae1714bb794ed04164a648dc98b703da2ad2034ca65111e2a7a031c5351a2d00fe28b856f19ea2c9c2e28005007e018c0008d1700d23fec10491b9011207b4522408997d62f9a034c51719ea15bc000836724ba2ae41aa8a0e80c7145c67a952500ab213c45783d100aa30e45b540558456076c1ab8f52807f145c2b78cf5223500e659380050072643c18e81db01e900e6593803903a61df201cc001063900461ab899514c900160088aef18f202240028039059a1c2c32c8517078636249ea88d480733074008c0050112123c02a840b0a760004034825306ca004446183a7109a018c408942f120a1a047014011800a01a400080550a76123c0448011059a51ac0b2983300c63522008c0890e16015429d848f074e00440028069013e12ac258836504a60004338840b0e7200e43098729007e02849ef942f2aaa1a0416e87371c0500e600280011a92022438580550a7600440028069013e1b6c12e89ed007102862e288ad0e06312204fc36504a6000429d83a70ce2102c304882d104e202c9ef8811285e4d8c45595552a9e191c340983303c6027c0b2829128d6582437582cd2636180c050860b1885028660f8dfe80d301540448005000232bc008894104ba251401c4063874e1c2c2e2884d1096213c9ef880b115e555425882e50e05015600280110112015403185c700aa1c2c0008d092882319c02ac53d00a9018e002801101121c2c031880b115601a400087cb1a1101a6337805480c71c2c0008d090cde018c2e887ff11561f2a031c0011a1219bc247870b096212ac2da82e505ba1d3445588e50e52341a02ac0011a11001602a8c5b00aa31e424780110112102c33883a70a7601a42ba80a303da2544243993b000a21ac2a684ed102610ac22e8caf0142251403140a18c2e077a031c48710d620bc38584370ce2102c29d83a7102610ac24781ed000a0fc454280a1005e218cc9d80630fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c0b485a90395001e0cc814d04a6574c0428777000600bc01886eb069e059c6319657052204f41bf8f892482001c39387250162222416d40078eee000c068802f06fe41ac475813d06223a9c0938ce920d648fc0038f8f2445001e25483eb000d06660a682532ba602143bb816700621bac1a7805d82f223aa018c167029a0a4412995d3010a411cb2b819900ba069418881d10c5e1ddc09e8030834b130c14881f72fd606640a682532ba602140e7405d84a6574c823965705221d0430481a503a2180418881d7003a5fac2618109073201720d2c199029a094cae980852cae0a440d281452fd607dc26181cf823e05e40b785fb11961ddc14141a5829a021412995d32cae065421e419984a6574cb2b8291208e059c4ec831103a218bc0a6808503321ddc09e802e83330a44b2b904704a6574c0b389d9062207440a68085087a05140cac3570eee00ba0b6d215217606ec80441698b5a097a0b3c2532cae0a441778348829b411c08d414581f22f7209eca5d000504ee3708b7c823b049c4d58196823726eca6041158e7a152a07dc0fb28a1044e166889882233a5c577410f8d020a6207dc4a520ed0366459986a81af05b437840d38a8e2c62067d8b71449031e1b88a43005d031630397490c0502eeb16893b0d9d02ae393836a814b1eec597409382461f02044c64f011102163a09040806719c4019406987c62402033c65f11cd018e334871a80c30a44434405f9232250a02ec16f0055014684182e1247d010e09380428097045437685a880870d2c16a94da80831b7437b4035837a06fc7da402f806a00bc0f29160805f00d401790cb0082407406381ad00ba3e32020d5a9006a3e34069805e806b0104028905b006a00bc2c98043249a0fd4028857501d6120421080bb006a407401790cb006241cc078813b022e06b43d8910d0f425db40314043806a01442ba804124b600bc865803120e603c409d804307c602ec3ca808501d60184925804124b600bc86584bb07c600c483980f102761404b03804b0842186cbec926480c30fec111806902ba020201ac051008200bc865956322c25054bda803480a30144018804100c2029492d4061805e432c018907301e204ec08d811680a3010492d802f219600c483980f10276010c25a84bb249a02ec08b87b100c25bd40284061805e432c018907301e204ec05d81170f6a1fd43d888070082496c25d924d1fd612d40308505012645840559219180208a403391c881570184111815d0156499411a861f23ca03a4ace83f30b3a492c92a811d24bd02ae0ae802f219600c483980f102761f341fc92551cf61e6c05540bb8082496c01880a583ce41ca020c0410149024e01781a321950106020802f219616649318a0303625a04886406382f63e32020c0630082495401790cb006241cc078813b01260294b40817b015740747c685f524bd0296049802f28c6164a049c02f02210216017859280c7018c432916080c700c4839925f0952492c1fe829a80830104886802f219606b44894041a48e00bcbda8592806300c40bc910d005e432c0d6804080bf50fc92a405d82f64432028d497249500c601790cb22c200d4018925b005e432c8b0813d008603f492f817f1f1a033c2c997b528ae495400183ed084e0e1490c95fd235a099c77c4031a2c200bc865803500a2492c1fe803100ba056c0bf88530886144401880fd005e132c2b184c33256164a028d161005e432c028803100ba165492a925f08460f9c8b081e5005e432c09e80431e2a3e340c9844301fa00742c9945700060e1490c82f101ee57f49328267046a228a02eccb302b6458492f85872dce4952028c17f006b06648864031834a00be0189161005e06ac9314031805e498c0189255006a1144020d563203900d601a8179221a010492d803124aa0fb401792630afa061492f8f8d084e034c2579738806b0104018802f0b52010492d9073028e00c492a83ed005e498c2be8035096a02ac41e879d00a244340bd96811f1a4074bb8925e80a3496c83984b524aa0fb4931857d01e623c2018c04d006a12d4020925b02a200bc92f8051221a05e4a42907302f600c40a384a51f1a0174577842924960fecb1c405da4be15d421087c308e2088cb408053203a5db4063879f102e0c1492583f107c6035c1dd9265249a18941ea4051805e00d40b2931924be498c28c804124b60144839805d1632497c020925b1e2a128c92583fb295a073a02ec02f24c6010492d803524be01448398165263214640a88f150f8611c49918b190946073c4d5924b072a0ce40ff405182ca4c6425280628083497c017926300822364886851902a259ccbed810720e614b458c84a92fba492a020c0410b4649542ba8151005e498c25a8507099e49341f0844b00a2149400180d900ba038c3cd8c3f0496472493286a10bda11b4a5183cc80a34864267924d0082141c25a925f0b4649542ba8151005e498c78a80bb20e6051402e817b0f360144886405da4be4afc7c64051844601dc78a80bb20e600c4017926308963b0495f924b1f1a01440669577203901461f080470f0a604c40084212e8a61e2020c0c50082065401792632d0206fc80e40419e2a02ea01ac15102622364886802f24c6007cba887ee805f03ec0209219010a44340178599099a1ee4b869073028a) (q (ReplayFast.packedGroup 6 0xe5401541f980ca05642b3896b0ee607749c08565005b1dcc3b8802d0c923a34101853d28390776032984906790566032833d2a720d94032833d316254e41a981652afa4dcca2a877327020cf43b8808d02b206a60d481bf03563f6a0d4d005034e44fa0acc6491416507437d87c5115622944129363315217c45048e8c811b1dcc0e98b2080cb5474a31808d00ca547416387730ee2056460b810328e605d61b0953882b34dcca5882b3005a50746df83610c9214f40ba408d80ca5474046951e8133069c7d2408d8ec2130c00e873d021215942b3859b0a9a52c43b9877101320d1c12b94b3056600ac49f83952fb637140464065aa3a0b1ca58801d0ee61dc439e82b300ca1f5434d871d03fa4b9c0ee854d0b36159c2b2810928c6547c04c83470fca34844ed9545011b00b4a0e8fe515f61924a2280a480cb1dcca8e82390352166c3b0856728c6130c032850f2a3e007439e8109098652c4159864f01320d1c12b802b011a0e540bf82f91b8a056454c81d795f600b20d4d4b12a3e193c32b834704ae4aac3b6871f0a1e023417c984100ce402ca2a408d82d60b1c32d819730720a34121808d2a2222340eb419f80ea4d020cdc9ab031e56a40cd8fcb220e06a4873419b83363f740cf90128337066c0da915083ef074c57741ef836206d47df41eb959a2ddc5be897f0cd226545b941e7959a2ddc5be897f010a073e33481ce83cb0b1c2f441d585663f8c32480a50aba441c80981ad2185073e4f08b72831b074c5b9417585663ba47958e8d283a0d6453640b9803a02e2085d62f274e1b22080ca05000a2a3a07bc5671a4903ae0028df2819707b4019409b88ca2982030d0131f520b8c7f9405786a2060c1a4403d80ae018477782c7007a1b3c00e874101360c2c0b080f72f95026e0ad97cb02b614441e585ae80c3015c01e82c7003a1d04030809b0796317c659409b80c213a402b406180ae0b1c01e85af03ca4c5c1638741003a0f2c143987080af00f42d98c0f196500f601e806100ae026c0f3825f0b5a15cc36f893080c300f4163806108f61aa40f281ff069e3394460907080c303acb0a92e103d500f602b809b007a166c3bc87fb0ad900f608586c5013601844ec97db287e00f2030c17508fa11ec0ea847502161ae435f86c500ae026c163801d069651d4bda93b92f1a032c18785e10de605fc49d80608197042c0ba8475058e11f423d81d500ae0d2ca3a97b503ce4ee404d978d0d7e1b1435782d705f2032cc1083c719a1032e06591eb0f2e0e0c13c40cb843e0404795984b01963fa20bac0570136042c0f3825e82171ae402b801d0b4e07ba02bc0570e420b1ca7e810b02f217a2085c05702161d84362877303ce0c9a085c0570e421c7437482c70596026c0ba810b01fa52c4b2f93172d1a198412c81f919ca00ac1ce893b1cfe073a085d4b100ae1c84163830b3072042c1658cd082eb015c390810b058e1a6416587412fd60d3c32781f919ca187420188eb3072211c0c6410b80ae1c8416385e902f20d2a080cecd1dc60edc795822d046a0fc47c540578e82007416383b900ae1b7c24d9377306e05d435c85290229015e1658741003a0b1c1dc8fc50136040432786810cf61ae435e86b5069e58fc085849f00520e640eb81ff00ae23aa0ebc2050de5015e04d86f105963dac16381e7048607fc02b802f00060e0c8b9850d15e1015e13d80568203026c00e87410202075c0a985e683af040400e89d505961d0434c8d0119b63ddc0eb80bd1b7d075e04d8d010ad504063a0801d058e0ee434c82cb13aa026c4ec8101093e0e6c0118115078e07e417b81d703ee336a0ebc15903ae07de3b984bf0b3a23aa0ebcf5f2c2a064a0acc179122d026e163801d02b20b2c2bb85c10e3e125c2c0865303ae026c08a41d7858e00740ac857705961c7c32986990b0258fc0fb81e1040e27640bc81d70d7223aa103d839048655d4a73844519a10786163801d061218540f041f7858e00741e3852b03ee18f4bf741e183c205bc2fd4159a62e07e4a7e825904ae17ec3308159058e05ac015825b040e03ac0ff8080840f096412b94fd02d600ac0b98159003a1f3c9a08067058e17ec3308741040e11f4108859b07ee3394039887d0739084601683751dd1018668d824300c20dd40164207840e622c67a856f0ef21522103c25b0ade33d43ec848083ff05e45608243061507e616380ed03ca61c20acc2c7003a4c5c2c0872304b2095c2fd87cf04a619840ac807500f6079ca7e81eb02ba55fcc298ce52eba30d40b5802b073a13642d68cf50a91056603a807d03ce0b1c00e86af0d7e1ae40f5815903aa0c3c98b815300f6094c12b8f512a22540498e84e30b3607be3ae877883d7047c4ec41e7858e079c1858161061e090c42141e782b6210c163815b03ce4c5c2008ce5049641c20f3c87903cb091c67e41d781da59320eac339067602020e7c62d0de50696459980683330cbc5d74169837e06f47df41679fa206ec84a414d9a86468c1729212827b1694af140d18a7a14fc577408592fe157c5bb4007810a001a028c051005d02160bd82ea806300c492e405d8a8e14fc58c4031a1020b8491d400782ce001c4ec825300621bac1a7814d2ba602143bb805c800f0a44b2b825300620534ae98297010a1ddc0038f71048a18bcb0f95352ebe) (ReplayFast.packedGroup 6 0xdc34e857505761adc03f809d07a603547118e5f2512098481f40a58d3a00041598175015e0004c74818d001e073c2ce869d0006039c48e80e1014a05f40bd87330e6a41145fc93470f52129418d8aef084e4a5a070c175015e000c00098bd31d2063407b800f006e073c2ce869d0aea24740528e590e661cd48228c2917f23de4b8384bb06364a22052c3ff2f5500de34e93230566243c00180fb014a3f94782839f09e24002007c0f7031a1a740ba98bd000216cc0079323006e203431881e4806f02bc0c680f702ea16cc00780e1317a4c8cc748001301a000c0ee8689155e00dc077818f020605da0f2c12f01df10e4073c0fb121d038603a80e7025d003e0c68175015e16cc0e7869d31d262f400080ef00f201d407680e701c23dc400184351ae661ec18d819706ce003a077c1750d3a0004483818d02ea02bc2d981cf0d3a63a4000980d03ba10843449347155e00dc23881e503023f5444b800f02ee3b341dd97ab063603bc95392792512570484241dd831a05d42d9869d317a637403b8483068a07720f2c18d02ea02bc2d998e90d1200dcae5843483bb06340ba80af0b6663a400083f508062fe418d85dc83ab0cf434e862f16e6261492141cf82ea02bc1eb80f70d3a63a4000980d056605fc00180a50162157413140f7815e0634c748175317a00042b380f70e3e304c48786e32646138448e80fa831b02bc0ba980d0036159c2338367055902be0e780af0a2e06340ba8001000a04045ed835503aa0d9c01741d5815e073c0c68005194903ee07d94511f0649d2057c1d5015e32520eac17506ce4b4a0afc1d51925012e2d785a9165a19340af804a83af488c2148f8880ef01fc03b8482815f05d4c5e87fb015d07565c38c8d192224cc0008a38839f05d4c5e41a9877e5ee405d418d82ea50c20bfc2b30c92000a01cc611007105d60ba81d3001231e20bac1d30271050e0008a3e82731fec1e1412faa8a5f6c0c7411d86a617fc08e8355178e2ad43098bc8823b2a2480f8a8a8233021c08c41138abe4082084d86f1a9103f63bb80090efd03368ab938d226903162758064811b09045464013aa2e004a042c11d0449019e907844d241901962b1806505862fea032c0092bb500fe09397010b5900ee317871d03a100b605280028047182430984d71591005663b83591469002600482d0801f225ca47400980460b34aa0800f0656002476b87730ee200b43ea85970b3e159c15997db0cb65a3c01d8015156a5fb4395803f156601945698ab680cb1a4c554403f86560d4c1c08284802b0cac00a403b9fca0cbc4f9402d8046003c1958ed7005a159c00497db0cb6167c089820d007600fc19781d317422ec458c85f3177100fe3b98023059a5504007832b0012196cb478ab506560acc00ac37b002900ee3b98023059a5504007832b1dae00b42b397db0cb627cc0078023059a55043b9832f1fc900b601198b12a7205f43b982cd2a820acc007832b28c6044c06640238ee21dcc007803f00ca00b410787630ace1d8475082fb0186229c1638023018a04bc4bf402d805a1d8439e87710ee6003c2a6859b0ace1594033801d0212130c16394b102ca019401f832b0cb60d84a8f849f02fe600c15983952bfe075c01d841e805b003c016818c807700ec7f2402da6e6518c3b994b1056600fc032802d0119019601f800f0ee601949a0850f00f601d42b391030e3e0ae43b686572a3e02145ce4065801e1dcc3b880650a9a1d842b286ef0986019e5668b7d12fe073c5bb4065801e1dcc3b8937100ca0d441a682c706a607aa032c03f0e7a195c3b686dd028616ac03381a0807f167c032859f001e1dcc3b880fd007d04be5668ad1159e2b2c1348ac281fb4dcc08281e6807f4dc4ab1951d010a3e742bd8fd2801f00fca8e800f007e03f4082c36102f2079207ec03f001e167c0ba403f801e167c01f98b102fa54e201fc00f0b3e00fc032d4db2aca049c082871f328e0d4201fc00f067a167c2d285a70ee600fc9b8956300ca195c3af83510dea139419f81d480cb4dc43b68a930e3e094c0ea403fad0205e43ea817b007e138c04988e9160900fe1e0931d088241945818b21163e2c8c01f8aee8077507405286491d662bea007c065007607e400780fd0ee606040ac95510241003e0fc800f03ba00ec3b99841020604e41298365307e58fc097932f1c3504e600793730ee6077401d82b3019b06a432481a91612157c78c8b0e801f1d8c2cd859703ba00ec3b981f90ace15d4102914f1fba452c8a680cd03720fb484f95450a1e5f6c03e807b00ea04e4004904f03fa12947b184270bea0984007914903fe451a102c56701325514aa881a706fa3ff20ffc391111507f628782cd2fb6060caa080572d1a55ac66881fd1b8907e60ee803b00a9077601d81dd0ace219ca31906683bb518cc58943f0b560774284877a83bb53cc1074093812642fc86184b721790566142837706fa4732034c075024100ee032957d018201940ee8159067a0b340fc82d300760bec0a980912e5a61f201dc7732702159c2cd8597067a1c84abe96b327220f647f6981b02a600ecbed8ff70262088c077808d1a6201a40ff8a0b014a13c474641ff981241340ff8d2b1fea12943ca41ff834e06747e441f983f202320fec7210e7a525ca478bf90ba6175c2a8838d0212))) (q (ReplayFast.packedGroup 6 0x50c2a784b502be0294007856d12d9057e05e81430146051400b81c10a6a13bc2a794b51a0d0516052810b878603d2051c017017a050c279810b04aa0db400e84b5001e02f4279814315de31f41b6801d13aa028a085c4b5001e02f400b84e9028a13cc0a18491014a057c5778b9f173614d4a6b86990f5e19f427987190002202c412892917524cd45cc810b0b9646da0afc0bd09e609540a1414589e6050c25a869d056a2bbc051c0a5001e14d4274929d29ae1df200bc0bd02861a24c4580170e1e5cf40ee84f3170a14d4c70885b326d005ec4580bd0286153c25a801717b6077427980a317ae1dbc0af40a389e61c642a7869d014622144128175028a0ecc39641758d361c74a4c8bb68147000450282a50e22116c5d34017b116108405e81430922153c000817503ba1c6427986fd06660cd44b98895112620a4411959509820f7c1c5818d0792200c3d687c9002e028c29a8d2e831b1bf42448a1482eb622c55a988b017a050c00284b50a9e13cc0af876f31162aca0afc0a5001e13a448a4143896a029400781cf0286622c0af8bc7179607740ba8bc90ede1a642b582f482eb0cd45d1415fb116057a0a1c1cf014a07940a181cf02ea0004052818d1b6e2a2c6718b6108ca2c649599467105a1904415933e831b003c3be80a5031905d6052800f0ede20cc5e54143839e12d400080a5001e05d40f3871303522f1c5ca8b19028613a44f541e7800202940bf4175839e05d20f2c2d701390776c458ab4839f05dcb9e80390d06029464a8b870eae0636a6b8b1882ef0294b9e8c9282eb0b5c0afc0a501390566142837b02b1050e052800f12f6201458c413980722d8204dca5f0136291c2318a50824b347c548411d80722a7a080c7790e3e2de207fc697010218a406c40f7803a2ad2077c69d01f9039e23280e1838a03ba06ac00114e502f60078cb28073003c01c8cb2815f1c5cc934039838a0cbc0578039017a003c00080e701c262dc88183c3146a0a9433680d50fd620ac22d8c5c81cf000405e869d015e0b5c00780ff29da51c4678828481c3000401c80bd0d3a02bc16b80e10fd21fb43ed88250f124ae436986d7220603dc35085910aa6039a07bc00f121245349cc91d081cf182438082d7013a047417340e1817a1a7405782d701c2119407a83670ff6039c04e92db03ea0f0a073c55301de1b5409240e1817a03540008039015e039c07b8a3901c22ac451a40f7817a0354057803901ce0b5cb9e809d07862ac407040e7800236b43fd8a3081c302f406a800105ae003c51987fb2e7a0f0c080809c807302f438082d7065e071401c84f30e324aec44d889f27be1e2c06a800101ce03841a985ff0e22281430985cf05b21fec04e873909221a52070c0e705ae02bc05e801b065e071401c84f306ce003c070915881cf02f419781c500724aec44f878b09e6155c38c812508c6000406a8a328073000407387fb146e071419780bd015e1c0416b800f054a19b449980d5007231fc3f48ae3104a1a6c38e99070c120d02073c32f017a02bc38080e7000228dc152866d01ee00e438e8ae281ef071438082d7054a19b449980d518f600e463f87eb0fd21f9c2a98ae310562094424869b320e1824c9386a50c761b4c36a86410b06146a073c0e70daa071419780bd015e006c16b800f06ce03dcbdf870f07860274c5b81018a6a248c8bf40f7838a0b5c578846501de5cf404e40ef8aa614dc9cd945281cf003c07398b70785039e0e2832f017a4ae444e889f0f121e2c06a800114ea64dc1e140d586aa0a941c340998132427c0dc8fdc817b02bc16b800f038a02f419e88b928e2039c28b80ef230645fc3b7853501a903be390800f316e0f0c4308c7281cf02bc00780e7316e2c64279800f316e03543fd8b8918e1039e05780bd05ae003c45c9471038a460c3b780a5013a5cf464840bd815e02f43b781c5065e0b5c007800101aa62dc073853501de2a243fd814281df02bc05e876f01aa0b5c19781c5001e62dc07385350a820d543fc868901de53b49088367031232449d0841081df0d54007914d228a13a41b38dad1921039e0078923229d035609c8c72817b071419780af05ae003c8aa976f29da000491c98b72862035410591a7017a35c40f68a6c817b003c02690c50e7619f434c9537017a05f478b40d5801e48fcc6192330b0653b491c40398e2e00e2057c1c501aa2bac00087fb07860cbc00798b705ae0d5408080af151d035657582d7001e1fec1b383c3316e0354a76832f01c322e490840d5801e0f0cc5b82d7065e003c8a2947122b102be29a86830e1e1f8a052c7fb01e9027604e8c93191a3254007832f02be000433e876f0d3228e408581ed1632469cc5b9471236d0276007809d169209c41e1409d801e02740528dbb1b9a0cbc0578001151e0d540f699011b86085c1058367233e22e40e29128815f37346e4893300022a3a052d687145a2ce204ecc3106ce0004bf28b38801f02bc0ba800f2a7e05d43239389015e6034156400f813a003c566409da0be02ba01bc0010565009e91f9233084e3e22007c0af31d205d4c5e8001039e003c0e3859d014a061c0c28121268e009c1de8e97006e1ff4001403782ea003c0528187268e03dc0e7859d015e62f40c298e9038e048401383bd1d2e2bc40e4818d003e02fc0bc875b0002) (q (ReplayFast.packedGroup 6 0x1c7c3b0834b29f6435c0d181b923025a04819425b848e155c12d8361038a1c8419e855704b6097c91c81ff297a2dca12fc7210e3e1d848c0956502fa257212dc02f0ec2496212cc71f09d1095629c86aa84a30d8401e424faa8208da125d4b328c60d42123c7210e3e2b0a016c0cd005909162a99432847f0cbc920423d838a541c577423bb11a1f920d2c699034908e60f5802e846f07cc48340d39a82034c67140218042009413241cdab260732080c7051f6d00060008100821300040844233800213fa0cac001032904ee000813a814300040504231800208fa117c0011bb108b600082fe82670004099422b80024c82114c0011bc1089e0008a4e844b00047ab406b800201aa10fc001148502a600080a88437000460c421380022e5a108c00109ed082e000990e840f00045e8420580022de20ffc00116f907f60008ae883f3000466d41f5800229a20f9c001283907ae000877883cf000461741e580022d020f1c001156d07860008d1c83bb000468241cf8002351a0e6c001190d07060008dca835300046c4418d80022c920bbc0011bc905d60008ad082bf00045b3414d80022d2a0a5c001162505160008b6a828700045b1413980022a8208ec0011b9d042e000837081fb00045f440ef800232ea075c00115fd039e0008a0c81c300046c240d580021c52015c47905a6020c1a8841b083a0b5401540cd800203f2065d11d254a06d481c40c781f60442006c4b50036002406384f1001a032c94f8561157d032e0048565253a14f4562400d8012123425a87212a7e5cbc166955d273a1a3c2b2889128c64a7410690350a7a06e4583800d1675031e0048669159e5cbc58885650ab62cfa05ec3530e8500362b0800c814b1dac3b4865531f9028e38f80091979026e0a6875880e350fcab185b2809f5ed4b4085b28073000407740158002005201bc001018d00ce0008a4518de31e465786631861005e2399818801f0acc0a54001801e013c01980013116005c3b78aaf1482000401c8a10802f003cc4580370066000409c8a1e801f00dc02780330002003c5298a5100721dbc3898a12801f013c00b871f00660004052800f19660514038876f2cf2237c2a6809b151626d4a188a048137150400080a5001e00e4c5b9875143501c601b8033000202940078a8916c2026c6918484806f00dc019800100e200e4537403780e200e40198001014a00dc5458a63013b154c29a84630f1901c60388033000202940078a1b143a285c247809d01ce284a04ec001006601c450b800f143a029450d81dd15622852038c0330002029404e869d00e2622c05e800f1966123c07380a2817b013c0198001014a0c8c54540a3809e00cc00080a5103101c60278017003a00cc00080a531160db43ab88370c8e4dd42a680bd00e205141ae8873151502761e18a3480e300cc00089f8802f013c0198017000202940078a7514ee027453d80711432622c5788a67031a29f2038c01700660004038409d8066000400b804f0ede1c4c50c8071807229f2027c0330002013c08e8a22809f02940008a8f001e2a542a980d50a6a123cc458a5728664d8c42b8499153d00ce052810b009e003c641803300e20274051876f155e03d2051d88b156a0d5429a8b610cda0a9405181f318d5028e000836703990276019988b00e2013c0ba80ea80e300cc0078c83009e622c01c98b73272154c5b881c50fba028c5c1404f8066622c052804f156a05dc04e404f814a00e4c458aac806700cc05282ac8067005c019800f1906013c163836d003a02940388d8d1b9a1c7c3194071809e0db400e800f18fa000405288df29ae05fa027c0a5155a0004052800f00720d5404e8ce30e1e324c1b3804f13aa2d841528465038a0acc8ed8e350199013e05280391b9900ce07a8367001e32cc00b80a50066013c9ca94d71661013e00784e9014a01c46d8856d08ed00ce07a803306ce003c65981430e4e0b341a587e10c660594387983326c6215c065804f1569032e01c80cb16a500b6159802c809f003cc5b82cf2c8900ce0a18679091e02f4070815f039e237c01981c115c6003cc5b88df014a0a4ca6b885d13ba1d5c3418d34806703840e788df02be02f40a18679002e2b342328033184226a461140338e3e013c0d48ac903c600ca0e7c0e1003a003c40d41a9803a0d8c16384c30b020784329415f828602f407097870352237c247815f0383039c5b041a9995a003cc5b885d18dd057e05294d72739038607080bd0286005c052800f02be2dfc19e8ab5316e535c42e8bab03520434a2541a9801e62dc42e871f136a50c45d3415f828602f40658355007206a40af876f005e30dc1b38ca2835300e45b080e1817a050c232848f01c1063623280a5090a535c109404f8d06013a0a1c18d02862e0462b836d003a003c5138c5b13aa31545588c4a831b050c0078a272f0e2ad400798b7038a28945c8414380722bf201bc00f1905005e05e8017006e417c0c682d7000a050a0c6d05f007237cc0bad73d1959057e01c8c46806f02f40a18017006e02941e1803918e900de16b84b5001e13bc29a84e9006e47ec1d583791245028e0b284b8802f028c00b8ab481ef00145ed4017817a050c0a280a301ee005c1b6815f13aa2d840ba978718ad05d629a84ef0a9e17920afc4b5001e13a405e814509de) (ReplayFast.packedGroup 6 0x74c90f802f2b52060c08292c519a610d437186e9002d031654a964b14ad02c60248053115e1e2405881c50a86555c540804900a62914b078a5725aa2992058c04900a6008c54a81d3005e02c406282c3021502c6011804900a62a540e9802f11b622ac41a88ad10562a04532856101a202c422e85950b3a044c2a38a5708ea2a7433486930d4e1a8c11a82a9024604ec07d8181021a4c4a09dd497087245cc71181c311460fc41f2928082472a04091950b153d044e54a85951502074c94e810d89e22a7a058c04900a622ac5408a650ac2074c4568875004600bc06880b10b6620d45408a6509da181454d81d3153e27d4b7e831c8163299454081c9038e061c0be81890b3203eca4b80b10a8e295c9628411243e57a43748685153a28144818a3d0c022a6a058d2931ef64a14058844d2071034602480530046074c0178a8114ca158439f92a50a8e295ca57967d0dc61ba40be85af0b5a4634bda801704fd012602480d11685041623a81c9038e0624af486e681a30124539802300ee22949b1842d14c901ae0248a9500922d0c5398553038a541c54f4049803601244fa806b166e32cc2a681c501a22964a838a6281a3008c0358c6913f90126024806b147e28ec51a809d146502f686e92a503624472035ca0100a70164181805300d6155c2ac8a5a80d7014c02c8a35038a008ca5e8a3680c70cf4833405982e600aa029ccb3107e15940048029295636441ed89fb13fe28ac503403d84c60942011c023007a0d6400d8a0e804703d41a997df007a03d405e835700a62d0c011820b16fe1994bf58201199e35dc0b2811329d1008e05e80f500a62d0c01e866506a63204bf5820101a20e840b2810504a2018c3a288ab114a20949b180590a9a16b42768c2d00d6008c61e8c0b09663072035c7471a0d008e01186d280a700f407a8665017a0d5c074800b001212fcc6b88710a9a1fdc19e8aad00a648fc29f8aa680a70d5c55a813b288a043201ec357007a05040298b9f01ea0d6401e8141119a014e1ac80bd007a056403580f500a60504a8e8165168633d4998884f115e511c37d8a9e80d701ac29f8a8282b303d4a588053828200f405e835703a205645e980bd16860d5c55a86fb288e22949b180f500a60cfa0acc357017a00f40e88166828300f405e835706b205040ea81ef156a07441038159289107be65981d50a8a03d40748141017a0d641a981c503de2a2ca2488af0f1207d42a6953913e907d62c698b7163107be2a280f50986122c1ac8553048a270c42788af289229ba0eac141007a02f41ac8a4b149a294c2a9823c828300f407a835706a6094cbef8141069a05945b780f501d208142a68357156a1bec05e803d03a2511c452936326622f141ab8ab50df6511c4578789017a4b545d1405382ca014a0a0d4b101e900f607a81d5296203d40ea8359007a0b2c024c01313e900f605e835903ea07ac07a81d5003a02f41a98f21007a1f3c98b403d86a65474082803d23120504c3f804883ab02f407a835706b22ad40ed82071436154c0e29507142d0746109853f0a8a2f120b7c2af2779059e1ab8359040e284c50b8c1f02b322bc3e38a14817b02f407a414193ca462207cc01b196502e62a189bc816364b405f40ad837e06dc7e840a5919207bc0b340a399f6374a03bc53d2a6101c6162873d003a081476985bd0651014e2058b32807f00fc1da402d8d8a05240ac401b801263c401686991a0254fc00d886728c6558c3d1403b831e064c05c8120805b002c168401b801263c412c850f0bc6092400d86eb02fa05e42f48233067a096a00dc0090aca0292009c0cd059a550400597e12aba05f40b781730566030c11b817f0006516429c800db26a4622005c0090146002c16697e12aba5504125817d05662f844b58072801708340ff80090146002c01682b3001a3a34001400b841a028c00d80090cca0d9400580770b65002e0ff8009041a0d9401783570146112409b8665003603a4127807100a608640e4859d002602b400182a701f20a44b2b942b03a200ec0588c290e6641143d4903f00164a5a07cc17b2fd623bc0688aac815b002412781c9002616740ff820d06ca00bc1ab80a3089204dc3328253003601c410c873d19420bcc95797b30572088c12082ab01f205ec0c280ad051251ac1c986e529aa03ec0ea40f9956a014c14c86390d0e03e4871903f25424a5c953800b8282002a009c3650c8e0cfc0bd80132801093e10680a3003600242d6825f03be27d2106c00931e203a40048219049e2b34166955d112208345978b0f167a17cc5ac424f80121a6ca9f8acc83ff00240ff82cd049d07fe07480090ece63c456686570036547c038833d03fe0964287825a80ef637403b88150685097e3328365000e20542d44247ad02515c03940e98e421bac123824b00121c7c0748249852a3e5a074c261048e0024375825f0b3a03a4aa082b30562092419b89f10691097e12f88f884c31c8438f82470012098403995650dd6092c13280732aca2a8c12d4265820a2bd2130c2470dd6092c390871f067a59741308263820a5472130c00917c1097e0be94ee84b7405c0dc90c484b33e5cab28af4848f32cc12c825b0e42091c27984ef1835096e12387210e3e1bac2ab825b06a6097c1a594fb21b2068c0dc91832d0240d212fc6eb0e42)))) (q (q (ReplayFast.packedGroup 6 0x3ddc97080e30b925c0c1498f07044a3ec2038ccb3006a15a408a88b51ed20eb2015cea100e200d42b4854d022a080439e97db012234c41138a55004607146b78cd703c6105cb2c802b0436063c047830c80e33a8401a85692fb6153408a8d31044e29547cb8023038a1d846b78cd7054e596423c80710435022e13b810a806b080401a808b184e4aac10783070341022e01a81150a5a14bcb3e9319093a1074b398cb32ea20294112808b21263f3c0dd91168117022c86b81b51f79022e0d681b1206500d608a82010eda4aac11e86eb01d2043408d808b02f25a042f482310069022e65985791e4602a4045411b996605f42bc97b5023a0882086c201193e19840868cb3022a040c46c81310af209647af411589d204361008c2681df03bc0858e0a81df09dc144819681d7042c66840e1831e40b4c2d40cb9fb2020a053c0a70b4e07aa053c10d036e395a049c1eb0a25020ea05827c80c339c40d9806080cf404c0d9910680a700b402981bf03563f72029c1273232536a016c1bf037a3eca004c1ab0601001e80b825b0366069c884812722a90006a58825306ca03840b781f303b6112412e80cb022a0804b1f80e925962a8c19e8007000200241338271202e04dc862840f035a071c2ce9109034a020c1cb817b07fe131c0534007a8120452000c0cb04a60d94b1f833d1546076c0ca802d0002053400380eb038a117c8aa81492465001e0778537247d000612983652c7e0cf455180e103e6045496580e902de076c22480012812550419f836f0dea0e5c1c9800729b604f46bd4007813226ac45d906503190006000825306ca58fc19e8aa301c207cc08a92cb02de112409b856b0182610409e81cb000e01f40bf82290bfa4ab404988e903c100b6065836501c24b2c100802d0ad6046a016c36500a6065400084190196094c1b2963f067a2a8c07081f3022a4b2c0b781db0a9a502419f8165072e008c01690091076019c576419584a60d94b1f833d15464b2c0ed81f92426008c12992cb06ca58fc0f340cb828a0d9406592cb168614fcc248aa3067a008c90940cb83b60d94065802303ee00ba065c365019503861b2800b01c2065407ec00b0289038607083650072014a070c00b01f9034e06981c103ba14ec070422191a63c6a0bbc231005d03fe110817680cb2c542b085590abe2cd45a68065168500660f9801901fd05a60b490370372436a01ac035219206e480d4177acea428208ec1bd035606fc7d740f182ee154c08e40dd81e212ec2c180dc83bf00e40ef42a986de5a3415482d50fc90aa6342988d2d1a0d2c0b587e4817b19d43c8400b8d3a002a016c02d017906960d280bc84a3094405e416f82de02f201ec03d017903fe07f80bc8097012c05e42a785be02f208ac1150179043e08780bc81b3036405e41958d3a065205dc0bb01790a9619b80bc8543487c05e4019803202f214dd62b0179056634e81588533594c05e42978dce02f2076c0ed01790a5681480bc8527250c05e405f80be02f20a0c14101790a46bbd80bc851b193405e42858c5602f2141cfad01790a0669380bc84ff3e9c05e427d965a02f213dce150179085e10b80bc84f3177c05e42758b9a02f2139cce5017909c625f80bc84df148405e426d99a602f2135c8cf017909a6c7a80bc84cf635c05e4265b05a02f2131c9a501790986c5080bc84bf599405e425989a602f2127d6770179092e3d580bc8493128405e4245ad0602f211ec85f017908ee31180bc846f18a405e42358c4e02f2119c6c3017908a636080bc84471afc05e42198d7a02f210ac6bb0179084e35a80bc84231acc05e420d8d6202f2102c6ad0179080634c80bc83ff1a5c05e41f38d0202f20f1c67f017906be33d80bc82ff1b1405e40e788ea02f2068c47d0179033623d80bc813b1b2c05e40838d8e02f2021c6cf0179004e7ba927e801f161491f400b8016010c159400b80b2010c005800f03f2004c05e81f3158e020c55e91f28107002c00781f903e638d40e2913c801f003c20b8082801f03340058043017a0acc0bf8237001e034437d945908b23c62021c365008652c4bef80e7017a06bc0e2809d03c62ab45548669004614e42a9858e835f006c563409d958a02f40d7814b013a06320d7d931157d039e965804380260acc0d7801b03e6039c56381c5226a010cb4090b503723ffa073c02301ce0d540ff81e2835f006caac8ac705d60acca7e81c503e606bc01180e706aa078a0f9c0bd03e60a9402441af869a195c327874121f644d40d781b3008618847da41ff81d24c5c32b80cd0ecd001e1b2800683eb002410a41ef801241420eac0091bd9074600490208387002411440898cbe02220b3c0232b99056619082ba82870b3446840ed81da19120a0c73d0c6903e634281fb0475032e0118238817b2c840a18023017a084401740bd842205042a6814301f2150c2ba815902fa02f47d180ca82b303e40e281430a8646220a0c14301f2150c38280230e9222bc3c481c50b1a03e427a8b6081f303e45b2408382e6020a09dc01b0409048e368846e8227008caaf410da24206bc8704105a07a06e48704101a216431c0d6901881a3033400140c5804607146b740b1952e0122029c023005d0126058804900a629ca058c04900a61cfc01187050162567c3a781010f8a031454a8a57153a) (q (ReplayFast.packedGroup 6 0x2a206cd5a9030603fa037c0d9006d002e005806e8227002c0cc40a78016029a032c00b00c904460058122821b002c117410980162da2082c00b168503de00580f68067002c01940fd80160422002c00b000903ee00583a081e7002c11540f1801630c2074c00b04150376005978c81af002c5bf40d580163672067c00b1785032e0058d3e818f002c63740c5801632b205dc00b0ae502a60058bca8127002c694408f80160512041c00b175d01b60058ca480bf002c6cc404d801634e2022c00b177d00ee0058c788073002c6ab4021801635fa00ac00b164d003e005803900da002c01c80150ae2125439f81eb013a32cc0108045253603d4000804d019610d426684dd181e003c7af8433025a00ea026c00b00725e14022c00b007205cc5754021801600e4010817302fa08c411c4021801600e40f5809d2536052401081892f0a02a420d98670519008600582390462000402240158072013400a93190016013401c801529da4a6c0f58cb3024a023a00ac00b03d602740b9817102fa05e40bd901504721edc118802105922b0409f94ed002a07ecace80fb00be02ea026c00b03d623ec00580390e7e07ac04e8cb31fb2020c026929b012614cc37186e9092a049400b808f811e4a7a026ccb328aa5ed45a34039818a002c67a856f03d60274ab18039009a054475592a5039609f412281f8818b002c0f58cf50ade4f8465940b99b7e05f405240afaa8e4c9ca1940a9888202a2007caa3067a4554007923881533a5c04a409d80162bac00080fd03be012204ac00b1601011600581eb010e087c3a18095008a081cca08cf527c502560f58095117215bc47d4095840e48fc12a80f10ade4902043d4632b52087c0c996812ea202541a6407fa29e068c86040798542000a014d34101310086014802080d716bcb8e85b2809f158c01540478526000a00dc3530e8608c2001c00325960b42001c01b008e30d4115802b00d601e400d800316d2158c03f971712d6013ca3081a7291101fe035807900fe013c5f0407f80d601e40158563050e1d4a03cc01b008e30d411587a30056158cbed818f2b523e5a023c0590036011a037c0490271011e01b822f0056165c08582310ac6070c0fb81f518f2151c49c40138e323fc4a3b81668007000c3048047002600ac2b184050a220a1c0aa80c117c1000e3048047002600ac2b1801b0b6609ec22e823304260814001806f182201e41be918280f304cc2a38d0709e22bc2037c609008e004c01585630aca153439f8aef1a2a06a46ab840908ae35fc12f8d87074202ec38c8aef035219d40118167002200bc4558bbf06d220941af872f03d218da023c02b0ac615940e181f503ee08bc38c850b00222efc61a8c788027004c0b9802b0ac6167c2ce8599002605ec0bc80c7292e2364b4085650bc6316c02390d5037240c2023c4271eb23e647c980dd1eb9004e01585990b3a167c2b1873f002602740e38079005e1d0c11880d70056167c2ce85990026027402380c72b522bd2023c0130056158c04e859d0b3e1594bed81870e86011a009c02b0b3216742cf801300de01e43a1817680f3061c0c480c680df00ac2b2806d986a2baa023caf52b523a5c62d4013805601bc1d883ff0ac6525c03f807d00d616642ce859f0e7e145c2ba80470e8600bc11880d730d205640018c29208a004c25d81cc808f0f7403f8079030e06246f487a90e6a1ccc72c80031cde03cc0439045002621442528147008e109c3a8879480d700ac2cc859d0b3e01ac0368743000206240c380c7013a0ffcbdc8042813b52b4c10853080db01ac036802b0b3a167c2b181c9038e0a14021828d1fb25e0c57a406d80d600ac2ce859f0ac61cfc037806d038e0444ad48189005e08c406b8af480db01b40c2802b0ac601ac03785990b3a167c2ba8187005e3a5c578809d09e2008c0ee409da4ea44647cc8119251d01b6035806d00df60ac676853080db00ac2cc859f01f501ae0b982fc802b00540174039968a0412015c01b26e62baa005c01b00d600ac432800b007232ccaf081350ad201bc8c195df251e01b423194cb03be28ca035c0c51966008c035809d0152324c6358c6918e902a665980c500d6027419281c50172044c45288af26c61e240678b1917da31744708468813b03a4218813a80d7031465981c50152080420c80d501c601ac54b88af01ea1e24074813b0a9a033c0868aab0a9a2a5c45787890a72163427e84fb004619dc32e845d019e22c43c588ab104a1f6c1978387053a0a8c14f8115022e06bc135809d163e18240574117952e22ac3ed867711ee2c2c479937d2cde1ec436c8493022e055a08ac67703da21fc17686d9058258a44768794821b2a5c45787890a9a033c58c40d5818a035465940e3800203d206ac023167e2c446348b22819f62dc2a1858c818b32cc0a581c502be0794067818c8153002c07a403983d600e4015409188321d22040c0e7052e098a038c237046a020201ac5b3002e10d2015c01b01ea05cc01a85690a9a04546598071005605041d6808f844e29540628cd680e3558c01a976f011e32cc3b0856900e2045439e8f691f62170cab28eab009a59cc06a8041004a09ac10e408f806a15a4100953f011e5594ab18af4811f32cc100953f006a15a401583070f4501c601a8569022a32cc038802b02ba) (ReplayFast.packedGroup 6 0x940088009000e001413f831300ae03d2012c00905ae4c8c01380f5013a003c01280d101ce000466885a700a1009e012943f0052009c0d580ad037e05f47f34029801e50fc2ce800d8b360032013c00f287e36940be85a71c8d009604e8005002209fc003801901ea0b341a8817d122d0066b1f80f48023003c00881c9001200640718025030e0ac412090430182167c0be80ad00c1009600480110032038c0128619013500966b6800880233f6400890ef1fb200440d3819d1fa1007e073821904221872008c09d001e007c0138fd90012006416b8025005201ac10a820d005a01ec0a780110e7e000c20b808b2952076404d4011801e02740048019003e3f640138025005201ac10a820d005a053c0038011017500b607b800f0012040c00281312ef212d402789a10bde3bfc7228f3d1d623d24064872b11fe1a32014c00f013a001416b80cd02fe0844037800f013a08440738019000e0b5c0a7801101761cfc29380ee804f003c04e85ab02fe16b2012c09d001205cc00380050176136c393829109aa111c00c8041004a095c4c04025801205cc0038fd9000202ec39382cd00320b5c1a4808d03023e6c1bd803e803f002400382d702aa007c0968121004a037cad48e74804b003c004801f099e133401285a108aa0742012c009003e1334145401f80126064083801f004a0554aa297db00320b5c816812f01c25f1405992c51f36588c05d80a280330b5c9134009801e0064013800905ae4dfc0e38202804f003c00c8027005216742684029803205a2013c09d001e00140218019004e080a00cc2d7001255f406040098032002416b95a92ac6030c060818f003e01a200cd4630013080c00780090032009e2cf81688013003c04e81c70012167412580b9014a09040164019813a002400c8005054a009c0be88ee804f027400382d7013605e40c28101021e5f5410f4019801e02740e481c7000e186400c831e8013003c04e8005040600242ce859f00850026007809d000a080c0e4800705ae00ac05c80a502f605e4018809b00a2169c09e828301ba5a3c055400785ae2aec000802906de013402a800708422a8c19e800901b602dc029819f01310026551833d010a026403f8087084e3dfa003c00f00aa108455d802906de0004004800705ae2a8c19e81c90b3e02dc01340559576000416b80292d1a001c04a82a904122a8c19e89f502ea0d6c8cf81ed159101360148abb0002001c16b8aa3067a483c4fa835b02e900a655d8001000e0b5c551833d000a013404a802903060624029d5a900a9013600780f7157601640ba8707000227d433b80f106a600242a6800705ae2a8c19e80050a7e02f44ab86d1245e48f445283ef26c650cc36c849317ee4e8c91a8597247d00a604e81e3050222fca31985d02fa00a201fd0110366069c882817d229d00b60bc809a8013001c16b8aa3067a0024016803e80130024ad49563041e26ac0c74009801e0274026800705ae2a8c19e80052d0216ac55d816b2b524cbc1408009012a39b47c2404d85ae001c0268fd915460cf4032806700a62aea032caa3067a00b60078065005a049cb8085aa80cb404c0dc81a72186049c8a8404d813a001c16b8aa3067a001413f95b3011e2aec000985d007e0d1c9a0835702d900fe0328066800f013416b833d154600fc00340638046023a01fc00f0b3a5a040938cb1013a003c2ce802b0b4e039c04a924100ba03f2003c09d001e013406882d715460cf401f859b28aa001a01fc04d00c6027400780d128aa00fa031c00f013a00ac073809505ae0cf4047817f00ba245a026c00f05ae2a8c19e804d0b4e16740039751014e007ca6d404d85ae2a8c19e804d0336083a026c00f013a039c06882d7067a166c03189ab0322063c044806d01d610cc3a0804c80db0b5c19e902d00e5018e16b8aa300c50136124807280970274001800e80371334bc080ba8023623c00740058212023c007809d0036013c16b8105009a0044025823b0abe0012025c7170abe032a008c00f013a01342a680230c120044c938095112a039c9b780b127fa0004a5480b5009608a4036404d801e006c02781050c120134c9388950f320052026c00f0036013c08287010c1202bc04a86d50e2e0134074c53d0029013604e800f01ce008c3048749115a22949ef93630a364e1420380cb295208ec0249533009902be011853f00221b540574071800200ea00dc00f013a01c430482d7022e000c00d829904de2cc41cf808f01623b9c455805f104a08ec0749926822f0374007807103ea003c03882d7022e071c05d972d047e2cc208bc0bb05ae02740078261023501c604e800f05ae12d408b8119000602ec06e8071023716bc2fb85ad2eae500a038c00f013a12d408c800301ba02ec04a811705ae071c0e4972d00e24904af6832f250e046c11681ce82371c1ca2181048233045c25a82d7023200dc0498035813a003c3a080e703c610443a18173299256a40c486e30dd200d2049c09d0126003a08cc00f013a039c08b84b52952532c05d804a822f045c04780950c12043438c8010822f023c04e8229044618240868719013a0b5c0119927112a4dbc05893fd03b602d4036c27500d90456551954c81d31c5c06a402181d2008207fc09d007903de2ba800e812702ec13240058126001402640a981ee))) (q (ReplayFast.packedGroup 5 0x7c401c40098012023a005c035006d002604e800f0016002401585950b2e008c0e38075000600bc0f1988d054202fc0c18f968013005400489db00160584162815b0cb60414062800f013a0da4024867702c238b400e802302b6142427680b1115620940088609013e22847f8801300be1c5c13c80d48023027400780fb06d207540aa8509038e09a404a805d022200442a685ae802b00040078023001614242768ab50832041406780450e3201dc45588a5104a4d8c3988bef0225004600785a10b2a34ea005c00f000202740058ab5011e008c0e3801104da025495e88ad102219d400185b308ba106400481050106648cbcf80cf073e1c9c09580a9008a27842a68b6d182609e2008c00f0002002c0f7400d801e00040f7400b801e00240e3811f0676058c09482c51c5a62544ed807d0016075405d85ac801702740078003054209bc07380f9030638cc9624009811e003c0e38009001602740078023001a075412885ad005e15341b48032801b003c04e8c35000603cc136400b8002035a004c00f03aa003c0e3815502c21e8c1238be0800f003c0bd806b01b10016007809d0e7e013c15092c50316062437484bd002e09b2000c063001e0024000802b001a001a000c09d001e00240038001000a0254001800a800b003c0048005000e166ca65800d811e041429e8070800b001c00680b50009003604e800f011e002404a853f00060412005c05d03f90016007809d000a039caf4824e800f0b5c0058037001e002c3a08011000e013c3a1801501ca00340c482b1051e16ca00ac00f013a01e2006c00f013a007a003c09d001e0b5c008800930ba4dfc0058005000e1954146843300b6093c04a80d3065e075a003c09d001e0044c2e800b000a001c0068095049e02740078295005e32dc0c48d0d0b5e006c2d9400d801a0022003c09d001e0b5c004985d26fe1d04003800501ce0344108821901da0254069892b0c3a085c19781d70142490c8e3931d3225004604e800f00160024002804301ce0254025800d80ba023a005c00d00160274007800300561534027808f0cee4b0c45688ab0fa220d4008825903fe04340fa81d100420f14a3f80148023003c04e80e7000a0934aff92c704fd0036047810501d20026007809d00220014004800d0c9e197c32b8273012e166c2d38018801b001c00480f5001e50fc0a1800d003300b46d24009801e027400880250012001c189800505ae09fcabe80270502011c04a8019028658fc1a8835302ca5154014802d83563742014c08f0e0e20ec0824019813a009400882d70012054c1a28243000a09fc013829b000e042c00c4027813a) (q (ReplayFast.packedGroup 3 0x3c000800301ce532c027800d0015000600a80010022023c00480950e4e041401180fb0cea194401d8995018d0006000808f0012025402e8023012222949b18105008a60ec0414015801e075404e808f0012025402e8abb007a0452004c0130012005407f8aba802b0004009800901ad004e0ea800e8013027400780e7011e008c0088009005e004c00a81c9031257a40404015801e02740f180e7311a09842d984cd018610d2009c00f013a078c073988d02fa060c13085b3052a110432584c5082a0a34ad585548023041404780110026025406e89c28027003c00881d3012500460078011012a075404940118046) (ReplayFast.packedGroup 0 0x23c0008009003a008c009800f013a000c15080e7005e001c0024009813a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38564 : (runProg 6 (evenMask 217) (s38564,get4 s38564 0) p38564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38564 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,Z6976,(R u1 Z4 1)⟩,⟨Z908,(R (R Z5065 u23 23) u87 87),(R Z7682 u110 110),Z908⟩,⟨(R u68 Z1862 68),(R Z5447 u27 27),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,(R Z5869 u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z174 68),Z3826,(R Z7167 u110 110),(R u68 Z174 68)⟩,⟨Z1114,(R Z5164 u63 63),(R Z7826 u64 64),Z1114⟩,⟨(R Z2078 u103 103),(R Z5554 u29 29),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2783 117),(R Z6218 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4242 u23 23) u87 87) u124 124),(R Z7342 u64 64),(R u65 Z422 65)⟩,⟨Z1332,(R (R (R Z5257 u23 23) u63 63) u87 87),Z1332,Z1332⟩,⟨Z2266,(R Z5702 u124 124),Z2266,Z2266⟩,⟨(R u57 Z2950 57),Z6526,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4567 u106 106),Z7480,(R u78 Z684 78)⟩,⟨(R u32 Z1618 32),(R Z5328 u29 29),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2463,(R (R Z5783 u106 106) u124 124),Z2463,Z2463⟩,⟨Z3317,Z6831,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7010,(R u65 Z29 65)⟩,⟨(R Z968 u87 87),Z5086,Z7710,(R Z968 u87 87)⟩,⟨Z1924,(R Z5476 u27 27),Z1924,Z1924⟩,⟨Z2692,(R Z6014 u110 110),Z2692,Z2692⟩⟩,⟨⟨Z244,Z3866,Z7192,Z244⟩,⟨Z1195,(R Z5192 u63 63),(R Z7848 u64 64),Z1195⟩,⟨Z2138,(R Z5573 u29 29),Z2138,Z2138⟩,⟨Z2878,Z6302,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u106 106),(R Z4311 u63 63),(R Z7396 u64 64),(R Z490 u106 106)⟩,⟨(R Z1389 u95 95),(R (R (R Z5273 u23 23) u87 87) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2320,(R Z5727 u103 103),Z2320,Z2320⟩,⟨(R u121 Z3038 121),Z6622,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4624,Z7514,(R u15 Z710 15)⟩,⟨Z1718,(R (R Z5363 u103 103) u106 106),Z1718,Z1718⟩,⟨Z2497,(R Z5813 u63 63),Z2497,Z2497⟩,⟨Z3376,Z6885,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,Z7037,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5112 u29 29) u124 124),(R Z7731 u64 64),(R u68 Z1008 68)⟩,⟨(R Z1972 u110 110),(R Z5501 u27 27),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2728 53),Z6082,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4130 u27 27),(R Z7244 u110 110),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5212 u23 23) u27 27) u87 87) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z5664 u106 106),Z2212,Z2212⟩,⟨Z2903,Z6370,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4417 u29 29) u63 63),Z7432,(R u4 Z555 4)⟩,⟨(R Z1444 u124 124),(R (R Z5290 u23 23) u87 87),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2359,(R (R Z5747 u103 103) u124 124),Z2359,Z2359⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6682,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4676,Z7576,Z758⟩,⟨Z1765,(R Z5387 u124 124),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5830,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z6914,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3763,(R Z7117 u64 64),(R u4 Z157 4)⟩,⟨Z1081,(R Z5144 u103 103),Z7766,Z1081⟩,⟨Z2033,(R (R Z5534 u29 29) u103 103),Z2033,Z2033⟩,⟨(R u117 Z2751 117),Z6142,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4196 u23 23) u27 27) u87 87),(R Z7291 u64 64),(R u68 Z367 68)⟩,⟨Z1300,(R (R (R Z5229 u23 23) u29 29) u87 87),Z1300,Z1300⟩,⟨Z2236,Z5683,Z2236,Z2236⟩,⟨(R u121 Z2932 121),Z6450,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4511 u63 63),(R Z7452 u64 64),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),(R (R (R Z5307 u23 23) u87 87) u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u15 Z2419 15),(R Z5766 u106 106),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3243,Z6781,Z3243,Z3243⟩⟩,⟨⟨Z859,(R Z4711 u124 124),Z7649,Z859⟩,⟨(R u4 Z1825 4),(R Z5411 u63 63),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R Z5849 u63 63),Z2608,Z2608⟩,⟨Z3585,Z6938,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z6982,(R u1 Z12 1)⟩,⟨Z915,(R (R Z5069 u23 23) u87 87),(R Z7686 u64 64),Z915⟩,⟨(R u53 Z1874 53),(R Z5452 u27 27),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z5958,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z181 1),Z3830,Z7176,(R u1 Z181 1)⟩,⟨Z1118,Z5168,(R Z7832 u64 64),Z1118⟩,⟨Z2082,(R (R Z5558 u29 29) u63 63),Z2082,Z2082⟩,⟨(R u117 Z2787 117),Z6234,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4258 u29 29),(R Z7352 u64 64),(R u65 Z430 65)⟩,⟨Z1336,(R (R (R Z5261 u23 23) u87 87) u103 103),Z1336,Z1336⟩,⟨Z2275,(R Z5707 u63 63),Z2275,Z2275⟩,⟨(R u57 Z2954 57),Z6546,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4580 u106 106) u124 124),(R (R Z7485 u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1659,(R Z5333 u29 29),Z1659,Z1659⟩,⟨Z2472,(R (R Z5788 u63 63) u106 106),Z2472,Z2472⟩,⟨Z3337,(R Z6838 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R Z7021 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z5094 u27 27),Z7715,(R u4 Z978 4)⟩,⟨Z1942,(R Z5482 u27 27),Z1942,Z1942⟩,⟨Z2699,Z6030,Z2699,Z2699⟩⟩,⟨⟨(R Z253 u14 14),Z3875,(R Z7198 u110 110),(R Z253 u14 14)⟩,⟨(R u32 Z1202 32),(R (R (R Z5197 u23 23) u87 87) u103 103),(R Z7852 u64 64),(R u32 Z1202 32)⟩,⟨Z2154,(R Z5582 u29 29),Z2154,Z2154⟩,⟨(R Z2884 u64 64),Z6322,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z522,(R Z4340 u27 27),Z7401,Z522⟩,⟨(R Z1393 u95 95),(R (R Z5277 u23 23) u87 87),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,(R (R Z5731 u63 63) u103 103),Z2339,Z2339⟩,⟨Z3060,(R Z6638 u110 110),Z3060,Z3060⟩⟩,⟨⟨(R u15 Z714 15),Z4644,(R Z7527 u110 110),(R u15 Z714 15)⟩,⟨Z1734,(R Z5368 u103 103),Z1734,Z1734⟩,⟨(R Z2501 u110 110),Z5817,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,Z7053,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5128 u106 106),Z7745,(R u68 Z1015 68)⟩,⟨(R Z1976 u110 110),(R (R Z5508 u27 27) u63 63),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4142,Z7254,(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5216 u23 23) u27 27) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z5668 u106 106),Z2220,Z2220⟩,⟨Z2907,(R Z6386 u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z563 4),(R Z4472 u103 103),Z7437,(R u4 Z563 4)⟩,⟨(R Z1495 u95 95),(R (R (R Z5295 u23 23) u87 87) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2370 u14 14),(R (R Z5752 u63 63) u103 103),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3181 u64 64),(R Z6696 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4683 u124 124),(R Z7596 u64 64),(R u78 Z799 78)⟩,⟨Z1788,Z5393,Z1788,Z1788⟩,⟨Z2574,(R Z5834 u63 63),Z2574,Z2574⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,Z7126,(R u68 Z162 68)⟩,⟨Z1090,(R Z5149 u106 106),Z7800,Z1090⟩,⟨Z2052,(R (R Z5538 u29 29) u103 103),Z2052,Z2052⟩,⟨(R u53 Z2755 53),Z6162,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4206 u23 23) u87 87),Z7299,(R u68 Z377 68)⟩,⟨Z1311,(R (R (R Z5233 u23 23) u29 29) u87 87),Z1311,Z1311⟩,⟨Z2240,Z5687,Z2240,Z2240⟩,⟨(R u121 Z2937 121),Z6470,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4524 u103 103),Z7466,(R u15 Z614 15)⟩,⟨(R u78 Z1543 78),(R (R (R (R Z5311 u23 23) u63 63) u87 87) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2439,(R (R Z5771 u106 106) u124 124),Z2439,Z2439⟩,⟨(R Z3260 u95 95),(R Z6792 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z877,(R Z4720 u63 63),(R Z7663 u110 110),Z877⟩,⟨(R u4 Z1833 4),(R Z5417 u63 63),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z5855,Z2613,Z2613⟩,⟨Z3616,Z6943,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z6988 u110 110),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R Z5074 u29 29),Z7692,(R Z941 u27 27)⟩,⟨(R u53 Z1888 53),(R (R Z5458 u27 27) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,Z5974,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3854,Z7182,(R u65 Z208 65)⟩,⟨Z1123,Z5174,(R Z7837 u110 110),Z1123⟩,⟨(R u57 Z2095 57),(R Z5562 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),Z6262,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z450,(R Z4276 u106 106),Z7385,Z450⟩,⟨Z1340,(R (R (R (R Z5265 u23 23) u87 87) u103 103) u124 124),Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5712 u103 103) u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2979 121),Z6562,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4594,Z7495,(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5352 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z5798,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3352,Z6863,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3715,(R Z7026 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5103 u29 29),Z7720,(R u4 Z986 4)⟩,⟨Z1951,(R (R Z5487 u27 27) u63 63),Z1951,Z1951⟩,⟨(R Z2714 u124 124),Z6046,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3879,Z7212,(R u78 Z268 78)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5202 u23 23) u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2161,(R (R Z5653 u103 103) u106 106),Z2161,Z2161⟩,⟨Z2894,(R Z6336 u110 110),Z2894,Z2894⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4379 u29 29) u103 103),Z7417,(R Z541 u79 79)⟩,⟨Z1409,(R (R (R Z5282 u23 23) u87 87) u124 124),Z1409,Z1409⟩,⟨(R Z2346 u110 110),(R (R Z5737 u63 63) u103 103),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3075 u64 64),Z6654,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4652,(R Z7542 u110 110),(R u15 Z718 15)⟩,⟨Z1741,(R Z5373 u106 106),Z1741,Z1741⟩,⟨Z2505,(R Z5822 u63 63),Z2505,Z2505⟩,⟨Z3417,Z6905,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3746,Z7076,(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),Z5134,(R Z7755 u110 110),(R u117 Z1056 117)⟩,⟨Z1986,(R Z5525 u29 29),Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z6106,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4167,Z7280,(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z5220 u23 23) u27 27) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z5672,Z2225,Z2225⟩,⟨Z2911,Z6406,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z577 68),Z4491,Z7441,(R u68 Z577 68)⟩,⟨(R Z1499 u95 95),(R (R Z5299 u23 23) u87 87),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2403,(R Z5756 u106 106),Z2403,Z2403⟩,⟨Z3197,Z6717,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z819 1),(R Z4692 u63 63),Z7638,(R u1 Z819 1)⟩,⟨Z1805,Z5401,Z1805,Z1805⟩,⟨Z2585,Z5838,Z2585,Z2585⟩,⟨Z3531,(R Z6928 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7133 u110 110),(R u68 Z166 68)⟩,⟨Z1100,(R Z5155 u106 106),(R Z7807 u64 64),Z1100⟩,⟨Z2067,(R (R Z5542 u29 29) u106 106),Z2067,Z2067⟩,⟨(R u53 Z2759 53),Z6182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4218 u23 23) u87 87),Z7304,(R u1 Z389 1)⟩,⟨Z1317,(R (R Z5249 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2245,Z5693,Z2245,Z2245⟩,⟨(R u121 Z2942 121),(R Z6490 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4551 u63 63) u103 103),Z7472,(R u78 Z634 78)⟩,⟨(R Z1548 u96 96),(R (R Z5316 u27 27) u103 103),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5775 u106 106),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3293,Z6818,Z3293,Z3293⟩⟩,⟨⟨Z888,(R Z4732 u63 63),Z7673,Z888⟩,⟨(R u4 Z1838 4),(R (R Z5423 u27 27) u29 29),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,(R Z5860 u124 124),Z2635,Z2635⟩,⟨Z3620,Z6953,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z6997 u110 110),(R u65 Z23 65)⟩,⟨Z958,Z5079,(R Z7696 u64 64),Z958⟩,⟨(R u117 Z1907 117),(R (R Z5468 u27 27) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,Z5998,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z218 65),Z3861,Z7186,(R u65 Z218 65)⟩,⟨Z1127,(R Z5184 u124 124),(R Z7843 u110 110),Z1127⟩,⟨(R u121 Z2125 121),(R Z5568 u29 29),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),(R Z6278 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z464,Z4298,(R Z7391 u64 64),Z464⟩,⟨Z1377,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1377,Z1377⟩,⟨Z2299,(R Z5720 u103 103),Z2299,Z2299⟩,⟨(R u57 Z3002 57),Z6606,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4600,Z7509,(R u15 Z706 15)⟩,⟨(R u65 Z1700 65),Z5357,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z5806 u63 63),Z2487,Z2487⟩,⟨Z3359,(R Z6877 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R (R Z7033 u64 64) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5107 u29 29),(R Z7726 u64 64),(R u68 Z999 68)⟩,⟨Z1963,(R Z5494 u27 27),Z1963,Z1963⟩,⟨(R Z2718 u124 124),Z6062,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z281,Z3947,(R Z7237 u64 64),Z281⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5207 u23 23) u63 63) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2196,(R (R Z5660 u103 103) u124 124),Z2196,Z2196⟩,⟨Z2899,Z6350,Z2899,Z2899⟩⟩,⟨⟨Z546,(R Z4394 u29 29),Z7428,Z546⟩,⟨Z1422,(R (R Z5286 u23 23) u87 87),Z1422,Z1422⟩,⟨Z2351,(R (R Z5742 u63 63) u103 103),Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z4662 u124 124),(R Z7561 u110 110),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1761,(R Z5377 u106 106),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3424,Z6910,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,Z7080,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R (R Z5138 u103 103) u106 106),Z7760,(R u117 Z1069 117)⟩,⟨Z2001,(R Z5530 u29 29),Z2001,Z2001⟩,⟨(R u117 Z2747 117),Z6122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4186 u63 63),(R Z7286 u64 64),(R u4 Z353 4)⟩,⟨Z1293,(R (R (R (R Z5225 u23 23) u29 29) u87 87) u106 106),Z1293,Z1293⟩,⟨Z2232,(R Z5679 u63 63),Z2232,Z2232⟩,⟨(R u57 Z2928 57),Z6430,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4500,Z7448,(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),(R (R Z5303 u23 23) u87 87),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2410 15),(R Z5761 u106 106),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3207 u110 110),(R Z6747 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4705 u63 63),(R Z7642 u64 64),(R u65 Z843 65)⟩,⟨(R Z1816 u103 103),(R Z5405 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2601,(R Z5844 u124 124),Z2601,Z2601⟩,⟨Z3559,Z6932,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R Z7159 u110 110),(R u68 Z170 68)⟩,⟨Z1105,Z5159,(R Z7817 u64 64),Z1105⟩,⟨Z2072,(R (R (R Z5550 u29 29) u63 63) u106 106),Z2072,Z2072⟩,⟨(R u53 Z2763 53),Z6202,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4232 u23 23) u87 87),Z7332,(R u1 Z404 1)⟩,⟨Z1328,(R (R Z5253 u23 23) u87 87),Z1328,Z1328⟩,⟨Z2258,Z5698,Z2258,Z2258⟩,⟨Z2946,Z6510,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R Z4561 u106 106),Z7476,(R u78 Z679 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5320 u27 27),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2456,(R Z5779 u106 106),Z2456,Z2456⟩,⟨(R (R Z3313 u96 96) u124 124),Z6826,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z897,(R (R Z5061 u23 23) u87 87),(R Z7677 u64 64),Z897⟩,⟨(R u68 Z1854 68),(R (R Z5427 u27 27) u29 29),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,(R Z5865 u63 63),Z2648,Z2648⟩,⟨Z3635,Z6965,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z6977,(R u1 Z8 1)⟩,⟨Z911,(R (R Z5066 u23 23) u87 87),(R Z7683 u110 110),Z911⟩,⟨(R u68 Z1863 68),(R Z5448 u27 27),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,(R Z5871 u63 63),Z2661,Z2661⟩⟩,⟨⟨Z175,Z3827,(R (R Z7169 u64 64) u110 110),Z175⟩,⟨Z1115,Z5165,(R Z7827 u110 110),Z1115⟩,⟨(R Z2079 u103 103),(R Z5555 u29 29),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2784 117),Z6222,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4246 u23 23) u87 87),Z7343,(R u65 Z424 65)⟩,⟨Z1333,(R (R (R (R Z5258 u23 23) u87 87) u103 103) u106 106),Z1333,Z1333⟩,⟨Z2267,(R Z5704 u63 63),Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R Z6530 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4568 u106 106),(R Z7482 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1620 32),(R (R Z5329 u29 29) u103 103),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2465,(R (R Z5785 u63 63) u106 106),Z2465,Z2465⟩,⟨Z3321,Z6833,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7013,(R u65 Z30 65)⟩,⟨Z970,(R Z5087 u63 63),(R Z7711 u64 64),Z970⟩,⟨Z1935,(R (R Z5478 u27 27) u124 124),Z1935,Z1935⟩,⟨Z2693,Z6018,Z2693,Z2693⟩⟩,⟨⟨(R Z249 u14 14),Z3868,Z7194,(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),(R (R (R Z5193 u23 23) u27 27) u87 87),(R Z7849 u110 110),(R u32 Z1196 32)⟩,⟨Z2147,(R (R Z5574 u29 29) u124 124),Z2147,Z2147⟩,⟨(R Z2880 u64 64),Z6306,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z493,(R Z4312 u63 63),(R Z7397 u64 64),Z493⟩,⟨(R Z1390 u95 95),(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2321,(R Z5728 u103 103),Z2321,Z2321⟩,⟨(R u121 Z3039 121),(R Z6626 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z4626,(R Z7518 u110 110),(R u31 (R u15 Z711 15) 31)⟩,⟨Z1720,(R Z5365 u103 103),Z1720,Z1720⟩,⟨Z2498,(R Z5814 u124 124),Z2498,Z2498⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3730,Z7038,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5113 u29 29),(R Z7732 u64 64),(R u68 Z1010 68)⟩,⟨Z1973,(R (R Z5505 u27 27) u63 63),Z1973,Z1973⟩,⟨(R u53 Z2735 53),(R Z6086 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4132 u27 27),Z7245,(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R (R Z5213 u23 23) u27 27) u87 87),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z2215,(R Z5665 u106 106),Z2215,Z2215⟩,⟨Z2904,Z6374,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4418 u29 29) u63 63),(R Z7433 u64 64),(R u4 Z557 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5291 u23 23) u63 63) u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2360,(R Z5748 u103 103),Z2360,Z2360⟩,⟨Z3158,(R Z6686 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4679,(R Z7577 u64 64),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,(R Z5389 u63 63),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5831 u63 63),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z6915,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,Z7120,(R u4 Z158 4)⟩,⟨Z1082,(R (R Z5145 u103 103) u124 124),(R Z7767 u64 64),Z1082⟩,⟨Z2038,(R (R Z5535 u29 29) u103 103),Z2038,Z2038⟩,⟨(R u117 Z2752 117),Z6146,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4198 u23 23) u29 29) u87 87),(R Z7292 u64 64),(R u68 Z371 68)⟩,⟨Z1302,(R (R (R Z5230 u23 23) u29 29) u87 87),Z1302,Z1302⟩,⟨Z2237,(R Z5684 u124 124),Z2237,Z2237⟩,⟨(R u121 Z2933 121),Z6454,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z595,(R Z4512 u63 63),Z7461,Z595⟩,⟨Z1533,(R (R Z5308 u23 23) u87 87),Z1533,Z1533⟩,⟨Z2428,(R (R Z5767 u63 63) u106 106),Z2428,Z2428⟩,⟨Z3245,Z6782,Z3245,Z3245⟩⟩,⟨⟨Z864,Z4714,Z7650,Z864⟩,⟨(R u4 Z1827 4),(R Z5412 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,(R (R Z5851 u63 63) u124 124),Z2609,Z2609⟩,⟨Z3601,Z6940,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z6984,(R u1 Z14 1)⟩,⟨Z916,(R (R (R Z5070 u23 23) u87 87) u124 124),(R Z7687 u64 64),Z916⟩,⟨(R u53 Z1879 53),(R (R Z5453 u27 27) u63 63),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z5962,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3831,Z7177,(R u65 Z202 65)⟩,⟨Z1119,(R Z5169 u124 124),(R Z7833 u110 110),Z1119⟩,⟨Z2083,(R Z5559 u29 29),Z2083,Z2083⟩,⟨(R u117 Z2788 117),Z6238,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u29 29),(R Z7358 u110 110),(R u65 Z431 65)⟩,⟨Z1337,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1337,Z1337⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5708 u103 103) u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z6550,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4584 u106 106),Z7486,(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),(R Z5336 u29 29),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),Z5790,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3339,Z6845,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7023 u110 110),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z5095 u27 27),(R Z7717 u64 64),(R u4 Z980 4)⟩,⟨Z1945,(R Z5484 u27 27),Z1945,Z1945⟩,⟨Z2704,Z6034,Z2704,Z2704⟩⟩,⟨⟨(R Z254 u14 14),Z3876,Z7199,(R Z254 u14 14)⟩,⟨(R Z1205 u23 23),(R (R (R Z5198 u23 23) u87 87) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2157,(R (R Z5583 u29 29) u63 63),Z2157,Z2157⟩,⟨(R Z2885 u64 64),Z6326,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z529,(R Z4344 u27 27),Z7403,Z529⟩,⟨Z1394,(R (R Z5279 u23 23) u87 87),Z1394,Z1394⟩,⟨(R Z2342 u110 110),(R Z5732 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3072,Z6642,Z3072,Z3072⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R Z4646 u63 63),Z7528,(R u31 (R u15 Z715 15) 31)⟩,⟨Z1735,(R Z5369 u103 103),Z1735,Z1735⟩,⟨(R Z2502 u110 110),Z5818,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3412,(R Z6900 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,Z7065,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5130,(R Z7747 u64 64),(R u68 Z1016 68)⟩,⟨Z1982,(R (R Z5521 u29 29) u103 103),Z1982,Z1982⟩,⟨(R u117 Z2739 117),(R Z6098 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4143,(R Z7256 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5217 u23 23) u27 27) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R (R Z5669 u106 106) u124 124),Z2221,Z2221⟩,⟨Z2908,Z6394,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z564 4),(R Z4476 u106 106),Z7438,(R u4 Z564 4)⟩,⟨(R Z1496 u95 95),(R (R Z5296 u23 23) u87 87),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2371 u14 14),(R Z5753 u106 106),(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R Z3182 u64 64),(R (R Z6698 u64 64) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4684 u124 124),Z7620,(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,(R Z5396 u63 63),Z1789,Z1789⟩,⟨Z2576,(R Z5835 u124 124),Z2576,Z2576⟩,⟨Z3500,Z6921,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R Z7127 u64 64),(R u68 Z163 68)⟩,⟨Z1093,(R Z5150 u106 106),Z7801,Z1093⟩,⟨Z2053,(R (R (R Z5539 u29 29) u103 103) u124 124),Z2053,Z2053⟩,⟨(R u53 Z2756 53),(R Z6166 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4210 u23 23) u87 87) u103 103),Z7301,(R u68 Z378 68)⟩,⟨Z1313,(R (R (R (R Z5234 u23 23) u29 29) u63 63) u87 87),Z1313,Z1313⟩,⟨Z2241,(R Z5690 u124 124),Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z6474,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4546 u103 103),(R Z7467 u64 64),(R u78 Z631 78)⟩,⟨Z1544,(R (R (R Z5312 u23 23) u63 63) u87 87),Z1544,Z1544⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5772 u106 106),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3261 u95 95),Z6800,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z879,(R (R Z4726 u63 63) u124 124),Z7664,Z879⟩,⟨(R u4 Z1834 4),(R (R Z5419 u27 27) u29 29),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2619,(R Z5856 u63 63),Z2619,Z2619⟩,⟨Z3617,Z6944,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z6989,(R u65 Z20 65)⟩,⟨(R (R Z942 u23 23) u27 27),Z5076,(R Z7693 u110 110),(R (R Z942 u23 23) u27 27)⟩,⟨(R u53 Z1891 53),(R (R (R Z5461 u27 27) u103 103) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2677,Z5982,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z212 65),Z3858,Z7183,(R u65 Z212 65)⟩,⟨Z1124,Z5176,(R (R Z7839 u64 64) u110 110),Z1124⟩,⟨(R u57 Z2102 57),(R (R Z5563 u29 29) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2809 53),Z6266,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z456,Z4286,Z7386,Z456⟩,⟨Z1370,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1370,Z1370⟩,⟨(R Z2293 u124 124),(R (R (R Z5714 u103 103) u106 106) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2981 121),(R Z6566 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4596,Z7502,(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5353 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2480 u64 64),(R Z5801 u63 63),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3353,(R Z6868 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,Z7028,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5104 u29 29) u103 103),(R Z7722 u64 64),(R u4 Z987 4)⟩,⟨Z1954,(R Z5488 u27 27),Z1954,Z1954⟩,⟨Z2715,Z6050,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z269 78),Z3881,Z7224,(R u78 Z269 78)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5204 u23 23) u87 87),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2162,(R Z5655 u103 103),Z2162,Z2162⟩,⟨Z2895,Z6338,Z2895,Z2895⟩⟩,⟨⟨Z543,(R (R Z4382 u29 29) u106 106),Z7423,Z543⟩,⟨(R u32 Z1412 32),(R (R Z5283 u23 23) u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2347,(R Z5738 u103 103),Z2347,Z2347⟩,⟨(R Z3077 u64 64),(R Z6658 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),Z4656,Z7544,(R u31 (R u15 Z719 15) 31)⟩,⟨Z1744,(R Z5374 u106 106),Z1744,Z1744⟩,⟨(R Z2506 u110 110),Z5823,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3418,Z6906,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3749,Z7077,(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R Z5135 u124 124),Z7756,(R u117 Z1058 117)⟩,⟨Z1987,(R Z5526 u29 29),Z1987,Z1987⟩,⟨(R u117 Z2743 117),Z6110,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4175,Z7281,(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5221 u23 23) u27 27) u63 63) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z5674,Z2226,Z2226⟩,⟨(R u57 Z2914 57),Z6418,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4492,Z7442,(R u68 Z580 68)⟩,⟨Z1500,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1500,Z1500⟩,⟨(R u15 Z2405 15),(R (R Z5758 u106 106) u124 124),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3199,Z6719,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z825 1),Z4696,(R Z7639 u110 110),(R u1 Z825 1)⟩,⟨(R Z1813 u103 103),(R Z5402 u63 63),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2598,Z5839,Z2598,Z2598⟩,⟨Z3534,Z6929,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R Z7136 u64 64),(R u68 Z167 68)⟩,⟨Z1101,(R (R Z5156 u63 63) u106 106),Z7810,Z1101⟩,⟨Z2068,(R (R Z5547 u29 29) u106 106),Z2068,Z2068⟩,⟨(R u53 Z2760 53),Z6186,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4229 u23 23) u87 87),Z7305,(R u1 Z392 1)⟩,⟨Z1320,(R (R Z5250 u23 23) u87 87),Z1320,Z1320⟩,⟨Z2248,Z5694,Z2248,Z2248⟩,⟨(R u121 Z2943 121),(R Z6492 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4554 u106 106),(R Z7473 u64 64),(R u78 Z635 78)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R (R Z5317 u27 27) u106 106),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z5776 u106 106) u124 124),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3298,Z6821,Z3298,Z3298⟩⟩,⟨⟨Z891,(R (R Z5057 u23 23) u87 87),(R Z7674 u110 110),Z891⟩,⟨(R u68 Z1848 68),(R (R Z5424 u27 27) u29 29),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,(R (R Z5861 u63 63) u124 124),Z2639,Z2639⟩,⟨Z3621,Z6956,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z6998,(R u65 Z25 65)⟩,⟨(R Z964 u87 87),Z5080,Z7706,(R Z964 u87 87)⟩,⟨(R u117 Z1914 117),(R (R (R Z5470 u27 27) u106 106) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2681,Z6002,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z3862,(R Z7187 u64 64),(R u65 Z219 65)⟩,⟨Z1128,(R Z5186 u63 63),(R Z7844 u110 110),Z1128⟩,⟨(R u121 Z2126 121),(R Z5570 u29 29),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2843 117),Z6286,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4302 u124 124),(R Z7392 u110 110),(R Z466 u14 14)⟩,⟨Z1381,(R (R (R Z5270 u23 23) u87 87) u106 106),Z1381,Z1381⟩,⟨Z2316,(R (R Z5722 u103 103) u124 124),Z2316,Z2316⟩,⟨(R u57 Z3013 57),Z6610,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4604,Z7510,(R u15 Z707 15)⟩,⟨(R u65 Z1703 65),Z5359,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z5807,Z2488,Z2488⟩,⟨Z3372,(R (R Z6880 u64 64) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,Z7034,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5108 u29 29),(R Z7727 u110 110),(R u68 Z1002 68)⟩,⟨Z1966,(R (R Z5496 u27 27) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z6070,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z4122 u23 23) u87 87),Z7238,(R Z304 u23 23)⟩,⟨(R Z1234 u96 96),(R (R (R (R Z5208 u23 23) u27 27) u29 29) u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,(R Z5661 u103 103),Z2198,Z2198⟩,⟨Z2900,Z6354,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z548 4),(R Z4395 u29 29),Z7429,(R u4 Z548 4)⟩,⟨Z1423,(R (R Z5287 u23 23) u87 87),Z1423,Z1423⟩,⟨Z2353,(R (R Z5744 u103 103) u124 124),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6674 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4666,(R (R Z7563 u64 64) u110 110),(R u15 Z723 15)⟩,⟨(R Z1762 u106 106),(R (R Z5379 u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5827 u63 63),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,Z6911,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,Z7084,(R u4 Z153 4)⟩,⟨(R Z1070 u87 87),(R Z5139 u103 103),(R Z7762 u64 64),(R Z1070 u87 87)⟩,⟨Z2003,(R (R Z5531 u29 29) u63 63),Z2003,Z2003⟩,⟨(R u117 Z2748 117),Z6126,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4187 u63 63),(R Z7287 u110 110),(R u68 Z361 68)⟩,⟨Z1294,(R (R (R Z5226 u23 23) u29 29) u87 87),Z1294,Z1294⟩,⟨Z2233,Z5680,Z2233,Z2233⟩,⟨(R u57 Z2929 57),(R Z6434 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4504 u124 124),(R Z7449 u110 110),(R u68 Z587 68)⟩,⟨Z1518,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1518,Z1518⟩,⟨Z2412,(R Z5762 u106 106),Z2412,Z2412⟩,⟨(R Z3208 u110 110),Z6761,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4706 u63 63),Z7646,(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),(R Z5407 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2602,Z5845,Z2602,Z2602⟩,⟨Z3566,Z6934,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,Z7160,(R u68 Z171 68)⟩,⟨Z1108,Z5161,(R Z7819 u110 110),Z1108⟩,⟨Z2073,(R Z5551 u29 29),Z2073,Z2073⟩,⟨(R u117 Z2780 117),Z6206,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4234 u23 23) u87 87),Z7333,(R u65 Z415 65)⟩,⟨Z1329,(R (R Z5254 u23 23) u87 87),Z1329,Z1329⟩,⟨Z2259,(R Z5699 u124 124),Z2259,Z2259⟩,⟨(R u57 Z2947 57),Z6514,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4562 u106 106),Z7477,(R u78 Z680 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R (R Z5324 u27 27) u124 124),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2458,(R (R Z5780 u106 106) u124 124),Z2458,Z2458⟩,⟨(R Z3314 u96 96),Z6827,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z899,(R (R (R Z5062 u23 23) u87 87) u103 103),(R Z7678 u110 110),Z899⟩,⟨(R u68 Z1857 68),(R (R (R Z5430 u27 27) u29 29) u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R Z5866 u124 124),Z2649,Z2649⟩,⟨Z3637,(R Z6970 u64 64),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z6979,(R u1 Z9 1)⟩,⟨Z913,(R (R Z5067 u23 23) u87 87),(R (R Z7684 u64 64) u110 110),Z913⟩,⟨(R u68 Z1864 68),(R Z5449 u27 27),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,(R (R Z5872 u63 63) u124 124),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3828,(R Z7172 u64 64),(R u1 Z176 1)⟩,⟨Z1116,Z5166,(R (R Z7829 u64 64) u110 110),Z1116⟩,⟨(R Z2080 u103 103),(R (R Z5556 u29 29) u124 124),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2785 117),Z6224,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4250 u23 23) u63 63) u87 87),(R Z7349 u110 110),(R u65 Z427 65)⟩,⟨Z1334,(R (R (R Z5259 u23 23) u87 87) u103 103),Z1334,Z1334⟩,⟨Z2268,(R Z5705 u124 124),Z2268,Z2268⟩,⟨(R u57 Z2952 57),Z6538,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4572 u106 106),(R Z7483 u110 110),(R u78 Z689 78)⟩,⟨(R u32 Z1623 32),(R (R Z5330 u29 29) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2467,(R (R Z5786 u106 106) u124 124),Z2467,Z2467⟩,⟨Z3323,Z6836,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R Z7015 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z5088 u27 27) u29 29),Z7712,(R u4 Z973 4)⟩,⟨Z1937,(R Z5479 u27 27),Z1937,Z1937⟩,⟨Z2696,Z6022,Z2696,Z2696⟩⟩,⟨⟨(R Z250 u14 14),Z3873,Z7196,(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),(R (R (R Z5194 u23 23) u29 29) u87 87),(R (R Z7850 u64 64) u110 110),(R u32 Z1197 32)⟩,⟨Z2149,(R (R Z5576 u29 29) u63 63),Z2149,Z2149⟩,⟨(R Z2881 u64 64),Z6310,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4322 u27 27),Z7399,(R u15 Z500 15)⟩,⟨Z1391,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1391,Z1391⟩,⟨Z2334,(R (R Z5729 u103 103) u124 124),Z2334,Z2334⟩,⟨(R u121 Z3040 121),Z6630,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4630,Z7520,(R u15 Z712 15)⟩,⟨Z1726,(R Z5366 u103 103),Z1726,Z1726⟩,⟨Z2499,(R (R Z5815 u63 63) u124 124),Z2499,Z2499⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,Z7048,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5114 u29 29) u63 63),Z7743,(R u68 Z1012 68)⟩,⟨(R Z1974 u110 110),(R (R Z5506 u27 27) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2736 53),(R Z6088 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,(R Z4134 u29 29),(R Z7247 u64 64),Z334⟩,⟨(R u121 Z1265 121),(R (R (R Z5214 u23 23) u27 27) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,(R Z5666 u106 106),Z2216,Z2216⟩,⟨Z2905,Z6378,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4419 u29 29) u63 63),Z7434,(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5292 u23 23) u87 87),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2362,(R (R Z5749 u63 63) u103 103),Z2362,Z2362⟩,⟨(R Z3179 u64 64),(R Z6690 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4680,Z7586,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1782,Z5390,Z1782,Z1782⟩,⟨Z2560,(R Z5832 u124 124),Z2560,Z2560⟩,⟨Z3495,(R Z6916 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,Z7123,(R u68 Z160 68)⟩,⟨Z1087,(R (R Z5147 u63 63) u103 103),(R Z7768 u64 64),Z1087⟩,⟨Z2044,(R (R Z5536 u29 29) u103 103),Z2044,Z2044⟩,⟨Z2753,Z6150,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4199 u23 23) u29 29) u87 87),Z7295,(R u68 Z372 68)⟩,⟨Z1305,(R (R (R Z5231 u23 23) u29 29) u87 87),Z1305,Z1305⟩,⟨Z2238,Z5685,Z2238,Z2238⟩,⟨(R u121 Z2934 121),Z6462,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,(R Z4520 u103 103),Z7462,Z599⟩,⟨(R u78 Z1534 78),(R (R (R Z5309 u23 23) u63 63) u87 87),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2430,(R Z5768 u106 106),Z2430,Z2430⟩,⟨Z3258,Z6787,Z3258,Z3258⟩⟩,⟨⟨Z869,Z4716,(R Z7651 u64 64),Z869⟩,⟨(R u4 Z1828 4),(R Z5414 u63 63),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,(R Z5852 u63 63),Z2610,Z2610⟩,⟨Z3613,Z6941,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,Z6985,(R u1 Z15 1)⟩,⟨Z917,(R (R Z5071 u23 23) u87 87),Z7690,Z917⟩,⟨(R u53 Z1885 53),(R (R Z5455 u27 27) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2668,Z5966,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3833,Z7180,(R u65 Z206 65)⟩,⟨Z1121,Z5170,Z7834,Z1121⟩,⟨(R u57 Z2086 57),(R Z5560 u29 29),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2789 117),Z6246,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R Z4274 u106 106),(R Z7361 u64 64),Z436⟩,⟨Z1338,(R (R (R Z5263 u23 23) u87 87) u103 103),Z1338,Z1338⟩,⟨(R Z2290 u106 106),(R (R Z5709 u103 103) u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),(R Z6554 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4586 u63 63) u106 106),(R Z7487 u64 64),(R u78 Z699 78)⟩,⟨(R u1 Z1668 1),(R Z5338 u29 29),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2477 u64 64),(R Z5793 u124 124),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3341,(R Z6847 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7024,Z35⟩,⟨(R u4 Z982 4),(R Z5096 u27 27),Z7718,(R u4 Z982 4)⟩,⟨Z1948,(R (R Z5485 u27 27) u124 124),Z1948,Z1948⟩,⟨Z2705,Z6038,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z262 78),Z3877,Z7200,(R u78 Z262 78)⟩,⟨Z1221,(R (R Z5200 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2159,(R (R (R Z5585 u29 29) u63 63) u124 124),Z2159,Z2159⟩,⟨Z2891,Z6330,Z2891,Z2891⟩⟩,⟨⟨Z535,(R Z4374 u29 29),(R Z7407 u110 110),Z535⟩,⟨(R u32 Z1406 32),(R (R Z5280 u23 23) u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2344 u110 110),(R Z5733 u103 103),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3073 u64 64),Z6646,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4647 u63 63),(R Z7530 u64 64),(R u15 Z716 15)⟩,⟨Z1736,(R (R Z5370 u103 103) u124 124),Z1736,Z1736⟩,⟨(R Z2503 u110 110),Z5819,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3413,Z6901,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,Z7070,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5131,(R Z7753 u64 64),Z1023⟩,⟨Z1984,(R (R Z5522 u29 29) u106 106),Z1984,Z1984⟩,⟨(R u117 Z2740 117),(R Z6100 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4144,Z7269,(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z5218 u23 23) u27 27) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,(R Z5670 u106 106),Z2222,Z2222⟩,⟨Z2909,(R Z6398 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z566 4),Z4480,Z7439,(R u4 Z566 4)⟩,⟨(R Z1497 u95 95),(R (R (R Z5297 u23 23) u63 63) u87 87),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2401,(R Z5754 u106 106),Z2401,Z2401⟩,⟨Z3183,Z6702,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),Z4688,Z7633,(R u1 Z814 1)⟩,⟨Z1790,Z5397,Z1790,Z1790⟩,⟨Z2581,(R (R Z5836 u63 63) u124 124),Z2581,Z2581⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,Z7129,(R u68 Z164 68)⟩,⟨Z1098,(R Z5153 u106 106),(R Z7804 u110 110),Z1098⟩,⟨Z2055,(R (R Z5540 u29 29) u103 103),Z2055,Z2055⟩,⟨(R u53 Z2757 53),Z6174,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4211 u23 23) u87 87) u103 103),Z7302,(R u68 Z379 68)⟩,⟨Z1314,(R (R (R Z5247 u23 23) u87 87) u103 103),Z1314,Z1314⟩,⟨Z2242,Z5691,Z2242,Z2242⟩,⟨(R u121 Z2939 121),(R Z6478 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4548 u103 103),Z7468,(R u78 Z632 78)⟩,⟨(R u78 Z1545 78),(R (R Z5313 u27 27) u29 29),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u79 79),(R (R Z5773 u63 63) u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3263 u95 95),Z6803,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z882,(R (R Z4727 u63 63) u124 124),(R Z7666 u64 64),Z882⟩,⟨(R u4 Z1836 4),(R (R (R Z5421 u27 27) u29 29) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z5858,Z2623,Z2623⟩,⟨Z3618,(R Z6945 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z6990,(R u65 Z21 65)⟩,⟨Z945,(R Z5077 u103 103),Z7694,Z945⟩,⟨(R u117 Z1903 117),(R (R (R Z5463 u27 27) u63 63) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,Z5986,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R Z7184 u110 110),(R u65 Z213 65)⟩,⟨Z1125,(R Z5177 u63 63),(R Z7841 u64 64),Z1125⟩,⟨(R u121 Z2121 121),(R (R Z5565 u29 29) u63 63),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6270,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4288,(R Z7387 u64 64),(R Z461 u14 14)⟩,⟨Z1375,(R (R (R (R Z5267 u23 23) u63 63) u87 87) u103 103),Z1375,Z1375⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z5716 u63 63) u103 103) u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6568 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4598,Z7504,(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),Z5355,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,Z5802,Z2485,Z2485⟩,⟨Z3355,Z6871,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R Z7030 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5105 u29 29) u106 106),(R Z7723 u110 110),(R u4 Z989 4)⟩,⟨Z1957,(R Z5490 u27 27),Z1957,Z1957⟩,⟨(R Z2716 u124 124),Z6054,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3911,Z7228,(R u78 Z274 78)⟩,⟨(R Z1231 u87 87),(R (R (R Z5205 u23 23) u87 87) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2189,(R Z5657 u103 103),Z2189,Z2189⟩,⟨Z2897,Z6342,Z2897,Z2897⟩⟩,⟨⟨(R Z544 u79 79),(R Z4386 u29 29),Z7424,(R Z544 u79 79)⟩,⟨(R u32 Z1413 32),(R (R (R Z5284 u23 23) u63 63) u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2349,(R Z5739 u103 103),Z2349,Z2349⟩,⟨(R Z3078 u64 64),Z6662,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4658,Z7554,(R u15 Z720 15)⟩,⟨Z1750,(R Z5375 u106 106),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5824,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3420,Z6907,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3756,(R Z7078 u110 110),(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z5136,(R Z7758 u64 64),(R u117 Z1059 117)⟩,⟨Z1995,(R Z5528 u29 29),Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6114,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4178 u124 124),(R Z7282 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5223 u23 23) u29 29) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z5675,Z2228,Z2228⟩,⟨(R u57 Z2921 57),Z6422,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4496,(R Z7443 u64 64),(R u68 Z581 68)⟩,⟨(R u32 Z1511 32),(R (R Z5301 u23 23) u87 87),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2406,(R Z5759 u106 106),Z2406,Z2406⟩,⟨(R Z3205 u110 110),Z6725,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z833,(R Z4700 u124 124),Z7640,Z833⟩,⟨(R Z1814 u103 103),Z5403,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2599,(R Z5842 u63 63),Z2599,Z2599⟩,⟨Z3550,Z6930,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,Z7146,(R u68 Z168 68)⟩,⟨Z1103,Z5157,(R Z7811 u64 64),Z1103⟩,⟨Z2070,(R (R (R Z5548 u29 29) u106 106) u124 124),Z2070,Z2070⟩,⟨(R u53 Z2761 53),Z6190,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4230 u23 23) u87 87),(R Z7306 u64 64),(R u1 Z395 1)⟩,⟨Z1325,(R (R Z5251 u23 23) u87 87),Z1325,Z1325⟩,⟨Z2254,(R Z5695 u124 124),Z2254,Z2254⟩,⟨(R u121 Z2944 121),Z6494,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,(R Z4556 u106 106),Z7474,Z644⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z5318 u27 27),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2454,(R Z5777 u106 106),Z2454,Z2454⟩,⟨Z3304,Z6823,Z3304,Z3304⟩⟩,⟨⟨Z894,(R (R (R Z5058 u23 23) u27 27) u87 87),Z7675,Z894⟩,⟨(R u68 Z1851 68),(R (R Z5425 u27 27) u29 29),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,(R Z5862 u63 63),Z2645,Z2645⟩,⟨Z3629,(R Z6958 u64 64),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R Z7000 u64 64),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z5081,Z7707,(R Z966 u87 87)⟩,⟨(R u117 Z1917 117),(R (R (R Z5472 u27 27) u63 63) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2683,Z6006,Z2683,Z2683⟩⟩,⟨⟨Z225,Z3863,Z7190,Z225⟩,⟨Z1182,(R Z5189 u63 63),(R (R Z7845 u64 64) u110 110),Z1182⟩,⟨(R u121 Z2128 121),(R (R Z5571 u29 29) u63 63),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2859,Z6294,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z472 78),(R Z4303 u124 124),(R (R Z7394 u64 64) u110 110),(R u78 Z472 78)⟩,⟨Z1387,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1387,Z1387⟩,⟨Z2318,(R Z5723 u103 103),Z2318,Z2318⟩,⟨(R u121 Z3036 121),(R Z6614 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),Z4608,(R Z7511 u64 64),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1706,Z5361,Z1706,Z1706⟩,⟨Z2489,(R Z5810 u63 63),Z2489,Z2489⟩,⟨Z3373,(R Z6883 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R Z7035 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5109 u29 29),(R Z7728 u110 110),(R u68 Z1004 68)⟩,⟨Z1969,(R (R Z5498 u27 27) u63 63),Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4126,Z7241,(R (R Z328 u79 79) u87 87)⟩,⟨Z1235,(R (R (R Z5210 u23 23) u27 27) u87 87),Z1235,Z1235⟩,⟨Z2207,(R (R Z5662 u63 63) u103 103),Z2207,Z2207⟩,⟨Z2901,Z6358,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),(R Z4396 u29 29),(R Z7430 u110 110),(R u4 Z551 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5288 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2354,(R Z5745 u103 103),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6676 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4668,(R Z7566 u64 64),(R u31 (R u15 Z724 15) 31)⟩,⟨(R Z1763 u106 106),(R Z5380 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5828,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3477,Z6912,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3761,(R Z7091 u110 110),(R u4 Z154 4)⟩,⟨Z1076,(R Z5140 u103 103),(R Z7763 u110 110),Z1076⟩,⟨Z2030,(R (R (R Z5532 u29 29) u103 103) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2749 117),Z6130,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4188 u63 63),(R (R Z7289 u64 64) u110 110),(R u68 Z365 68)⟩,⟨Z1296,(R (R (R Z5227 u23 23) u29 29) u87 87),Z1296,Z1296⟩,⟨Z2234,Z5681,Z2234,Z2234⟩,⟨(R u121 Z2930 121),Z6442,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4508,Z7450,(R u68 Z589 68)⟩,⟨(R (R Z1525 u14 14) u29 29),(R (R Z5305 u23 23) u87 87),(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨(R u15 Z2414 15),(R Z5763 u106 106),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3209 u110 110),(R Z6763 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4707 u63 63),Z7647,(R u65 Z849 65)⟩,⟨Z1818,Z5408,Z1818,Z1818⟩,⟨Z2606,(R Z5847 u124 124),Z2606,Z2606⟩,⟨Z3568,Z6935,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3806,(R Z7162 u64 64),(R u68 Z172 68)⟩,⟨Z1110,(R Z5162 u124 124),Z7821,Z1110⟩,⟨Z2076,(R Z5552 u29 29),Z2076,Z2076⟩,⟨(R u117 Z2781 117),Z6210,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4238 u23 23) u87 87),Z7338,(R u65 Z418 65)⟩,⟨Z1330,(R (R (R Z5255 u23 23) u87 87) u124 124),Z1330,Z1330⟩,⟨Z2261,Z5700,Z2261,Z2261⟩,⟨(R u57 Z2948 57),(R Z6518 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4563 u106 106),(R Z7478 u64 64),(R u78 Z681 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5325 u27 27),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2459,(R Z5781 u106 106),Z2459,Z2459⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z6828 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z901,(R (R (R Z5063 u23 23) u87 87) u106 106),Z7679,Z901⟩,⟨(R u68 Z1859 68),(R (R Z5443 u27 27) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R (R Z5867 u63 63) u124 124),Z2658,Z2658⟩,⟨Z3639,Z6971,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R Z6981 u64 64),(R u1 Z11 1)⟩,⟨Z914,(R (R Z5068 u23 23) u87 87),Z7685,Z914⟩,⟨Z1871,(R Z5450 u27 27),Z1871,Z1871⟩,⟨Z2665,Z5954,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3829,Z7173,(R u1 Z180 1)⟩,⟨Z1117,Z5167,(R Z7831 u64 64),Z1117⟩,⟨(R Z2081 u103 103),(R Z5557 u29 29),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2786 117),Z6226,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4252 u23 23) u63 63) u87 87),Z7350,(R u65 Z428 65)⟩,⟨Z1335,(R (R (R Z5260 u23 23) u87 87) u103 103),Z1335,Z1335⟩,⟨Z2273,(R (R Z5706 u63 63) u124 124),Z2273,Z2273⟩,⟨(R u57 Z2953 57),Z6542,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4579 u106 106) u124 124),(R Z7484 u110 110),(R u78 Z690 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5332 u29 29),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2469,(R (R (R Z5787 u63 63) u106 106) u124 124),Z2469,Z2469⟩,⟨Z3331,Z6837,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7018 u110 110),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z5090 u27 27),Z7713,(R u4 Z976 4)⟩,⟨Z1939,(R Z5481 u27 27),Z1939,Z1939⟩,⟨Z2698,(R Z6026 u64 64),Z2698,Z2698⟩⟩,⟨⟨Z251,Z3874,Z7197,Z251⟩,⟨(R u32 Z1200 32),(R (R Z5196 u23 23) u87 87),(R (R Z7851 u64 64) u110 110),(R u32 Z1200 32)⟩,⟨Z2151,(R (R Z5581 u29 29) u124 124),Z2151,Z2151⟩,⟨(R Z2883 u64 64),Z6318,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4324 u27 27),Z7400,(R Z517 u27 27)⟩,⟨(R Z1392 u95 95),(R (R (R (R Z5276 u23 23) u63 63) u87 87) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2336,(R Z5730 u103 103),Z2336,Z2336⟩,⟨(R u121 Z3041 121),Z6634,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z4632,(R Z7521 u64 64),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1729,(R Z5367 u103 103),Z1729,Z1729⟩,⟨Z2500,(R Z5816 u63 63),Z2500,Z2500⟩,⟨Z3382,(R Z6897 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7050,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5127 u103 103),(R Z7744 u110 110),(R u68 Z1013 68)⟩,⟨(R Z1975 u110 110),(R (R (R Z5507 u27 27) u63 63) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2737 117),Z6090,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4136 u29 29),(R Z7253 u110 110),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5215 u23 23) u27 27) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z5667 u106 106),Z2219,Z2219⟩,⟨Z2906,Z6382,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4420 u29 29) u63 63),Z7436,(R u4 Z561 4)⟩,⟨Z1481,(R (R Z5294 u23 23) u87 87),Z1481,Z1481⟩,⟨Z2365,(R (R Z5750 u103 103) u124 124),Z2365,Z2365⟩,⟨(R Z3180 u64 64),(R Z6694 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4682 u124 124),(R Z7587 u64 64),(R u78 Z797 78)⟩,⟨Z1787,Z5391,Z1787,Z1787⟩,⟨Z2572,Z5833,Z2572,Z2572⟩,⟨Z3496,Z6917,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R Z7124 u110 110),(R u68 Z161 68)⟩,⟨Z1088,(R Z5148 u106 106),Z7797,Z1088⟩,⟨Z2046,(R (R Z5537 u29 29) u103 103),Z2046,Z2046⟩,⟨(R u53 Z2754 53),(R Z6154 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4200 u23 23) u29 29) u87 87),Z7296,(R u68 Z373 68)⟩,⟨Z1310,(R (R (R (R Z5232 u23 23) u29 29) u87 87) u124 124),Z1310,Z1310⟩,⟨Z2239,(R Z5686 u63 63),Z2239,Z2239⟩,⟨(R u121 Z2936 121),Z6466,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4522 u103 103),Z7465,(R u15 Z612 15)⟩,⟨(R u78 Z1536 78),(R (R (R Z5310 u23 23) u87 87) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2433,(R Z5769 u106 106),Z2433,Z2433⟩,⟨(R Z3259 u95 95),Z6791,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z873,(R Z4718 u63 63),Z7661,Z873⟩,⟨(R u4 Z1831 4),(R (R Z5416 u63 63) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,(R Z5854 u124 124),Z2611,Z2611⟩,⟨Z3615,(R Z6942 u110 110),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z6986,(R u1 Z16 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5072 u23 23) u63 63) u87 87),Z7691,(R (R Z938 u23 23) u27 27)⟩,⟨(R u53 Z1887 53),(R (R Z5457 u27 27) u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2670,Z5970,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3837,Z7181,(R u65 Z207 65)⟩,⟨Z1122,(R Z5171 u63 63),(R Z7836 u64 64),Z1122⟩,⟨(R u57 Z2089 57),(R Z5561 u29 29),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2806,Z6254,Z2806,Z2806⟩⟩,⟨⟨Z440,(R Z4275 u106 106),Z7380,Z440⟩,⟨Z1339,(R (R (R Z5264 u23 23) u87 87) u103 103),Z1339,Z1339⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5710 u103 103) u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2977 121),Z6558,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4587 u63 63) u106 106),(R Z7488 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1680,(R (R Z5339 u29 29) u63 63),Z1680,Z1680⟩,⟨(R Z2478 u64 64),(R Z5795 u63 63),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3351,(R Z6862 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,Z7025,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5099 u27 27) u124 124),(R Z7719 u110 110),(R u4 Z984 4)⟩,⟨Z1949,(R Z5486 u27 27),Z1949,Z1949⟩,⟨(R Z2713 u124 124),Z6042,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3878,(R Z7201 u64 64),(R u78 Z263 78)⟩,⟨Z1224,(R (R Z5201 u23 23) u87 87),Z1224,Z1224⟩,⟨Z2160,(R (R Z5586 u29 29) u63 63),Z2160,Z2160⟩,⟨Z2893,(R Z6334 u110 110),Z2893,Z2893⟩⟩,⟨⟨(R Z540 u79 79),(R Z4376 u29 29),Z7411,(R Z540 u79 79)⟩,⟨(R u32 Z1407 32),(R (R Z5281 u23 23) u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2345 u110 110),(R (R Z5735 u103 103) u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3074 u64 64),(R Z6650 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z4648 u63 63),Z7540,(R u31 (R u15 Z717 15) 31)⟩,⟨Z1738,(R (R Z5372 u63 63) u103 103),Z1738,Z1738⟩,⟨(R Z2504 u110 110),Z5821,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3415,Z6902,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,Z7071,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),Z5132,Z7754,(R u53 Z1030 53)⟩,⟨Z1985,(R Z5524 u29 29),Z1985,Z1985⟩,⟨(R u117 Z2741 117),Z6102,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4164,Z7275,(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5219 u23 23) u27 27) u87 87) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R (R Z5671 u63 63) u106 106),Z2224,Z2224⟩,⟨Z2910,Z6402,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z574 68),Z4488,(R Z7440 u110 110),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z5298 u23 23) u87 87),Z1498,Z1498⟩,⟨Z2402,(R Z5755 u106 106),Z2402,Z2402⟩,⟨(R Z3184 u64 64),(R Z6710 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4690 u63 63),Z7637,(R u1 Z817 1)⟩,⟨Z1799,Z5399,Z1799,Z1799⟩,⟨Z2582,(R Z5837 u63 63),Z2582,Z2582⟩,⟨Z3505,Z6927,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7132,(R u68 Z165 68)⟩,⟨Z1099,(R (R Z5154 u106 106) u124 124),Z7805,Z1099⟩,⟨Z2056,(R (R (R Z5541 u29 29) u63 63) u103 103),Z2056,Z2056⟩,⟨(R u53 Z2758 53),Z6178,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7303 u110 110),Z387⟩,⟨Z1316,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1316,Z1316⟩,⟨Z2243,(R Z5692 u63 63),Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z6486,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4549 u63 63) u103 103),Z7469,(R u78 Z633 78)⟩,⟨(R u78 Z1546 78),(R Z5315 u27 27),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5774 u106 106),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3292,(R Z6805 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z885,(R Z4731 u63 63),(R Z7672 u64 64),Z885⟩,⟨(R u4 Z1837 4),(R (R Z5422 u27 27) u29 29),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,(R Z5859 u63 63),Z2634,Z2634⟩,⟨Z3619,Z6948,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R Z6991 u64 64),(R u65 Z22 65)⟩,⟨Z952,(R Z5078 u106 106),Z7695,Z952⟩,⟨(R u117 Z1905 117),(R (R Z5467 u27 27) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,Z5990,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z214 65),Z3860,Z7185,(R u65 Z214 65)⟩,⟨Z1126,(R Z5182 u63 63),(R Z7842 u64 64),Z1126⟩,⟨(R u121 Z2123 121),(R Z5566 u29 29),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6274,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4290,Z7389,(R Z462 u14 14)⟩,⟨Z1376,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1376,Z1376⟩,⟨Z2295,(R Z5719 u103 103),Z2295,Z2295⟩,⟨(R u57 Z3001 57),Z6602,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4599,(R Z7508 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1698 65),Z5356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2486,(R Z5804 u124 124),Z2486,Z2486⟩,⟨Z3357,(R Z6873 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R Z7031 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z5106 u29 29),Z7724,(R u4 Z990 4)⟩,⟨Z1962,(R Z5492 u27 27),Z1962,Z1962⟩,⟨(R Z2717 u124 124),Z6058,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z277,(R Z3935 u106 106),Z7235,Z277⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5206 u23 23) u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2194,(R Z5658 u103 103),Z2194,Z2194⟩,⟨Z2898,(R Z6346 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z545 u79 79),(R Z4388 u29 29),Z7426,(R Z545 u79 79)⟩,⟨(R Z1418 u27 27),(R (R Z5285 u23 23) u87 87),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2350,(R (R Z5740 u103 103) u124 124),Z2350,Z2350⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6666,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4660,(R Z7560 u64 64),(R u31 (R u15 Z721 15) 31)⟩,⟨(R Z1760 u106 106),(R Z5376 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5825 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3422,Z6909,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3758,Z7079,(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z5137 u63 63),(R Z7759 u110 110),(R u117 Z1067 117)⟩,⟨Z1998,(R (R Z5529 u29 29) u124 124),Z1998,Z1998⟩,⟨(R u117 Z2745 117),Z6118,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4185 u63 63),Z7284,(R u4 Z352 4)⟩,⟨Z1288,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u103 103),Z1288,Z1288⟩,⟨Z2230,(R Z5677 u124 124),Z2230,Z2230⟩,⟨(R u57 Z2922 57),Z6426,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4499,Z7447,(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),(R (R (R Z5302 u23 23) u63 63) u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u15 Z2408 15),(R (R Z5760 u63 63) u106 106),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3206,Z6742,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z840 65),Z4704,Z7641,(R u65 Z840 65)⟩,⟨Z1815,Z5404,Z1815,Z1815⟩,⟨Z2600,Z5843,Z2600,Z2600⟩,⟨Z3553,(R Z6931 u64 64),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R Z7151 u64 64),(R u68 Z169 68)⟩,⟨Z1104,Z5158,(R (R Z7814 u64 64) u110 110),Z1104⟩,⟨Z2071,(R (R Z5549 u29 29) u106 106),Z2071,Z2071⟩,⟨(R u53 Z2762 53),Z6194,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4231 u23 23) u87 87),Z7317,(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5252 u23 23) u87 87),Z1326,Z1326⟩,⟨Z2256,(R Z5697 u63 63),Z2256,Z2256⟩,⟨(R u121 Z2945 121),Z6502,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4560 u106 106),(R Z7475 u110 110),(R Z651 u79 79)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5319 u27 27),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2455,(R (R Z5778 u63 63) u106 106),Z2455,Z2455⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6825 u110 110),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z895,(R (R (R Z5059 u23 23) u29 29) u87 87),Z7676,Z895⟩,⟨(R u68 Z1853 68),(R (R Z5426 u27 27) u29 29),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z5864,Z2646,Z2646⟩,⟨Z3633,Z6964,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,Z7009,(R u65 Z28 65)⟩,⟨Z967,Z5084,(R Z7708 u110 110),Z967⟩,⟨(R Z1919 u103 103),(R Z5474 u27 27),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2684,Z6010,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3864,Z7191,Z228⟩,⟨(R u32 Z1193 32),(R (R Z5191 u63 63) u124 124),(R Z7847 u64 64),(R u32 Z1193 32)⟩,⟨(R Z2131 u106 106),(R Z5572 u29 29),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2865,Z6298,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z478 78),(R Z4309 u63 63),Z7395,(R u78 Z478 78)⟩,⟨(R Z1388 u95 95),(R (R (R Z5272 u23 23) u87 87) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,(R (R Z5724 u63 63) u103 103),Z2319,Z2319⟩,⟨(R u121 Z3037 121),Z6618,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4619 u63 63),Z7512,(R u15 Z709 15)⟩,⟨Z1712,(R Z5362 u63 63),Z1712,Z1712⟩,⟨Z2490,Z5812,Z2490,Z2490⟩,⟨Z3375,Z6884,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3727,(R Z7036 u64 64),Z88⟩,⟨(R u68 Z1006 68),(R Z5111 u29 29),(R (R Z7729 u64 64) u110 110),(R u68 Z1006 68)⟩,⟨(R Z1971 u110 110),(R (R Z5500 u27 27) u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2725 53),Z6078,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4128,Z7243,(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1244 57),(R (R (R (R Z5211 u23 23) u27 27) u87 87) u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z5663 u106 106),Z2210,Z2210⟩,⟨Z2902,Z6362,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4410 u29 29) u124 124),Z7431,(R u4 Z554 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5289 u23 23) u87 87) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2356,(R (R Z5746 u63 63) u103 103),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6678,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z4671 u63 63),Z7567,(R u31 (R u15 Z725 15) 31)⟩,⟨(R Z1764 u106 106),(R (R Z5381 u63 63) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5829 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z6913 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,(R Z7094 u64 64),(R u4 Z156 4)⟩,⟨Z1077,(R Z5141 u103 103),(R (R Z7765 u64 64) u110 110),Z1077⟩,⟨Z2032,(R (R Z5533 u29 29) u103 103),Z2032,Z2032⟩,⟨(R u117 Z2750 117),Z6138,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4190 u23 23) u87 87),Z7290,(R u68 Z366 68)⟩,⟨Z1299,(R (R (R Z5228 u23 23) u29 29) u87 87),Z1299,Z1299⟩,⟨Z2235,Z5682,Z2235,Z2235⟩,⟨(R u121 Z2931 121),(R Z6446 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4509 u63 63),Z7451,(R u68 Z590 68)⟩,⟨Z1531,(R (R (R Z5306 u23 23) u63 63) u87 87),Z1531,Z1531⟩,⟨(R u15 Z2416 15),(R (R Z5765 u106 106) u124 124),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3242,Z6779,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z851 65),(R Z4709 u124 124),(R Z7648 u110 110),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5409 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z5848,Z2607,Z2607⟩,⟨Z3570,Z6936,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R Z7166 u64 64),(R u68 Z173 68)⟩,⟨Z1113,Z5163,(R Z7822 u64 64),Z1113⟩,⟨(R Z2077 u103 103),(R Z5553 u29 29),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2782 117),Z6214,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4241 u23 23) u87 87) u124 124),Z7340,(R u65 Z421 65)⟩,⟨Z1331,(R (R Z5256 u23 23) u87 87),Z1331,Z1331⟩,⟨Z2264,(R Z5701 u63 63),Z2264,Z2264⟩,⟨(R u57 Z2949 57),(R Z6520 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4564 u106 106),(R Z7479 u110 110),(R u78 Z683 78)⟩,⟨(R u32 Z1617 32),(R (R Z5326 u27 27) u63 63),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2461,(R (R Z5782 u63 63) u106 106),Z2461,Z2461⟩,⟨(R (R Z3316 u96 96) u124 124),Z6829,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z905,(R (R Z5064 u23 23) u87 87),(R Z7681 u64 64),Z905⟩,⟨(R u68 Z1860 68),(R Z5446 u27 27),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z5868 u63 63),Z2659,Z2659⟩,⟨Z3641,Z6972,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38564 ok38564)
