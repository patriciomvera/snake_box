import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s43162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8117396142730743578656) (lf 90117)) (node (lf 99517145063587) (lf 1144034161180262490) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 8265123242996786741326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384601) (lf 3162463) (lf 1153035865627951152) (lf 1384601)) (node (lf 16040386703) (lf 981886983952089146) (lf 16040386703) (lf 16040386703)) (node (lf 5436465167) (lf 8855464095949909688410) (lf 5436465167) (lf 5436465167)) (node (lf 13577312605488510992464) (lf 140754334482524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 117658348077063) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 8043708256622689763380) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973401623) (lf 1022431474152505358) (lf 5973401623) (lf 5973401623)) (node (lf 2023655) (lf 1044949469739221004) (lf 2023655) (lf 2023655))) (node (node (lf 14698111115) (lf 1135009369739460666) (lf 14698111115) (lf 14698111115)) (node (lf 8389107765) (lf 8412724203990356328502) (lf 8389107765) (lf 8389107765)) (node (lf 8523538511) (lf 846764697520144416) (lf 8523538511) (lf 8523538511)) (node (lf 17249050865) (lf 1153022669609173012) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204359) (lf 3424567) (lf 8560181050895361425440) (lf 1204359)) (node (lf 11342766243) (lf 1035953267681312868) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 9298239990318203011150) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1130517868296405052) (lf 15638257865) (lf 15638257865))) (node (node (lf 147335430619140) (lf 3309929) (lf 8117450201319434911804) (lf 147335430619140)) (node (lf 16174686353) (lf 117658348077140) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 9372026976508780085344) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 936831191234035724) (lf 974965) (lf 974965))) (node (node (lf 100615985504407) (lf 138549069406332) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 9298140896832749518900) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108003719927611542) (lf 1022425976996937748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248985305) (lf 7231844330904412749838) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832607393) (lf 1080977169192976462) (lf 14832607393) (lf 14832607393)) (node (lf 105015911309471) (lf 8265069188806141919290) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709890961569) (lf 140752723378208) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 1153042460818767892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3178821) (lf 7231952429390097743908) (lf 1613957)) (node (lf 7046766629) (lf 1135039056553410672) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1080987063388209236) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1044959920871243838) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3449251) (lf 1153035866567475262) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 1035947771666677850) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174948553) (lf 124805575901196) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 972865486348091404) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 1035926877187244037) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 8412553067204515938358) (lf 3825639449) (lf 3825639449)) (node (lf 104576584816600607743361050) (lf 1022421579084578838) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 1153029266276384782) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031887) (lf 126450682986501) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 9298122885732774887482) (lf 4094107697) (lf 4094107697)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 7969840199041750106134) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598033) (lf 3260753) (lf 1153025969352065062) (lf 598033)) (node (lf 3959775243) (lf 1135006072748081204) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 8855446079352376918102) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 140752723689542) (lf 7584211023) (lf 7584211023))) (node (node (lf 936845490254913678) (lf 8926167047) (lf 1153040265822011472) (lf 936845490254913678)) (node (lf 103915996995733) (lf 1144046257351671920) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 17181728780) (lf 14698569875) (lf 14698569875)) (node (lf 7852564533) (lf 936849882931986444) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 1080963975053443126) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1026920777310175286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 1022420479841370138) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975676) (lf 6493974571253223391252) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813465) (lf 1135024762902249558) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 9372026955618059157562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 1153035864151556122) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7969840204539308245024) (lf 155659)) (node (lf 12148088997) (lf 1026943869403299936) (lf 12148088997) (lf 12148088997)) (node (lf 127007083520195) (lf 9298140911126400680014) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243881) (lf 1022438074040942648) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1138699) (lf 3408225) (lf 7010609525898806263864) (lf 1138699)) (node (lf 130854635831438) (lf 1080966175754420282) (lf 130854635831438) (lf 130854635831438)) (node (lf 114912858300559) (lf 9298194960918998990938) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 747675606019325964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 83418980840614172431630340) (lf 123155906297861) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 9371873829932193398836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1044959917650018318) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 140752253059084) (lf 17114783959) (lf 17114783959))) (node (node (lf 102815008776331) (lf 113258758045774) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 8486529194683838267446) (lf 16980091067) (lf 16980091067)) (node (lf 6510321745) (lf 1130507970812559392) (lf 6510321745) (lf 6510321745)) (node (lf 3162371) (lf 8117414150532183326740) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8560226086891635212320) (lf 1335435)) (node (lf 12282290339) (lf 1144039658604183652) (lf 12282290339) (lf 12282290339)) (node (lf 7047028807) (lf 1008923970718318676) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 990895278759051324) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593089371192508422) (lf 3285391) (lf 7969930291925018607676) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 126454441230420) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502259728) (lf 9372081021903331885156) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 974947) (lf 747682203089190924) (lf 974947) (lf 974947))) (node (node (lf 118208171532435) (lf 139648581034110) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 9298167918430513791028) (lf 135801968320663) (lf 135801968320663)) (node (lf 103971162662587912732344344) (lf 1022438071625023508) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443449529) (lf 8117288046444081840142) (lf 16443449529) (lf 16443449529))) (node (node (lf 990895282853200020) (lf 1144027563506122757) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345441489) (lf 1022418281489170468) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 6789122477532624715798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3293509) (lf 1153024869706203172) (lf 319495)) (node (lf 11342766245) (lf 1144046255808168048) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1144039658134208596) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1022425980218163268) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3391869) (lf 1153049060707205182) (lf 2214731789)) (node (lf 33538930286613) (lf 1026943870946803808) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 124806918242316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 936838887815544844) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 1135006071204577332) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 927841584434233398) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 1130517865746268182) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072827) (lf 8117504219226196017166) (lf 2072827) (lf 2072827))) (node (node (lf 855771900802187414) (lf 138547391594580) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1441185969646010416) (lf 8486484160886587736122) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 1022421580158320678) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 1153030366324899862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3539285) (lf 8560118009296671146032) (lf 79791760605869320014184452)) (node (lf 12617908388) (lf 100066162016310) (lf 12617908388) (lf 12617908388)) (node (lf 14832722117) (lf 9371972927815693402198) (lf 14832722117) (lf 14832722117)) (node (lf 16175194343) (lf 1022438075651555408) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 98966650126343) (lf 1153049062720471132) (lf 5570207763)) (node (lf 101716973625493) (lf 8264961099116549947444) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 1022401787338113038) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 140749836845068) (lf 2007221) (lf 2007221))) (node (node (lf 1270046982567772170) (lf 1144014369366392839) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105016045559987) (lf 8265105215404137693238) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 1130517866014703642) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 1153009475469443092) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 1008926172358901850) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 1008919572671791182) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 1022431476434206768) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 6789149504627947126816) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 1153025968949411872) (lf 548883)) (node (lf 8412526037914533249156) (lf 1080987064931844192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 9298167932724164952142) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960348811304) (lf 855787289937690684) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2885902347) (lf 3457381) (lf 1153025970560024632) (lf 2885902347)) (node (lf 7583703057) (lf 963883580558852174) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 9372081016405773746266) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314353) (lf 936826793187459084) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957909) (lf 126454441484390) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 1080962874132299828) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1130491477332590612) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 6124994650483552600078) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797013) (lf 981897977390645326) (lf 10805797013) (lf 10805797013)) (node (lf 16980091061) (lf 8855473083357955145782) (lf 16980091061) (lf 16980091061)) (node (lf 6510223393) (lf 1022431475360464928) (lf 6510223393) (lf 6510223393)) (node (lf 3260675) (lf 8117423157731438084116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3506491) (lf 8560280130087163756576) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1135033558256893957) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1008926169741606996) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1130531062436134972) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124972175) (lf 3457393) (lf 1153040264479834172) (lf 113810124972175)) (node (lf 12550840499) (lf 981902377114878038) (lf 12550840499) (lf 12550840499)) (node (lf 15101206735) (lf 138001326563388) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 140747823333388) (lf 811059) (lf 811059))) (node (node (lf 7895918115861830975622) (lf 98964972666932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 9371981916323250487348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1022405086409916438) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 8117360104038119899150) (lf 15638143161) (lf 15638143161))) (node (node (lf 88521357615255) (lf 117656670355540) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 1026922976333430842) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214430691536) (lf 1022425978070679588) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260685) (lf 8560009908611962896406) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3227975) (lf 6789194543922755797030) (lf 1368199)) (node (lf 11879653541) (lf 837768497341087796) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 1144052852273938516) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 1044959921273897028) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 3506557) (lf 1153042464039993412) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1144037461258649696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933443) (lf 124807320944652) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 882802288551657484) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 837769595309211702) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 8412643139197063512118) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 140754333909014) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 139647037456468) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8412724206189379584058) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1130517866820010022) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 6493974574551758274586) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646727) (lf 3277145) (lf 1153025970023153712) (lf 1646727)) (node (lf 12819243175) (lf 1026920781202620470) (lf 12819243175) (lf 12819243175)) (node (lf 14765654218) (lf 9298239994716249522262) (lf 14765654218) (lf 14765654218)) (node (lf 17114718439) (lf 140752723771472) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 102265185673274) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995510293) (lf 1022413881966198798) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 990895278289027084) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426299748362) (lf 102263641767994) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9224227824150620029082) (lf 9298122883533751631926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305359) (lf 140754333941786) (lf 6510305359) (lf 6510305359)) (node (lf 1153061709118619886) (lf 6789194534027151147028) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12013854883) (lf 1035947770123173978) (lf 12013854883) (lf 12013854883)) (node (lf 11953940565910847266820) (lf 1144027563506171982) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 128108608413863) (lf 140749300326448) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 6789194540624220913696) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8560172043696106668064) (lf 1204357)) (node (lf 10847144904496058220550) (lf 1144037459110920199) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 9298185947122674466894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 891816086956720188) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3178857) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 1974449) (lf 1035941174596911182) (lf 1974449) (lf 1974449)) (node (lf 8781587041621250719886) (lf 8855473106447699329120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731804336) (lf 990873288056143884) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10256777027746147745798) (lf 131951999451143) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107859607) (lf 8265123228703135580212) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068102) (lf 1022418280415428628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577798361) (lf 6051252710184853962766) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832328853) (lf 1026933973664432206) (lf 14832328853) (lf 14832328853)) (node (lf 8523341883) (lf 9372080996614564446262) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 1022438072430329888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3514795) (lf 1153030366190682132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3408193) (lf 6789194542823244169252) (lf 303109)) (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1135026961187029076) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 140754334220348) (lf 893003) (lf 893003))) (node (node (lf 13892706443) (lf 3424627) (lf 8117450202418946539582) (lf 13892706443)) (node (lf 12282388643) (lf 1135024764445753430) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353743) (lf 124804636262412) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056437) (lf 828750296124751884) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 981883683873701940) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 837769591886659638) (lf 3825655861) (lf 3825655861)) (node (lf 15101272217) (lf 1022413882503069718) (lf 15101272217) (lf 15101272217)) (node (lf 1108019664322756792) (lf 7010609502809062080526) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 105014166282391) (lf 123154228576340) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358177) (lf 8043744288718243676218) (lf 4228358177) (lf 4228358177)) (node (lf 1153045214162190496) (lf 1044959919126413348) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211535) (lf 8117360108436166410262) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598023) (lf 3457359) (lf 1153022670817132582) (lf 598023)) (node (lf 15637815465) (lf 981883685417205812) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 8855419057754612645974) (lf 1663115) (lf 1663115)) (node (lf 8389501029) (lf 1130517868967493702) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 3408255) (lf 8560280150977884684358) (lf 14026940559)) (node (lf 103916265447603) (lf 1080990365010231398) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698602707) (lf 138002668584972) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 140749299908620) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 981884783385329718) (lf 12416393365) (lf 12416393365)) (node (lf 34638576115755) (lf 9371873831031705026614) (lf 34638576115755) (lf 34638576115755)) (node (lf 68725987057755) (lf 1022408385213284378) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050138345532) (lf 5903633724897170210836) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10805829785) (lf 1026938371845161046) (lf 10805829785) (lf 10805829785)) (node (lf 14161584323) (lf 9371954898024021098554) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 140752723427366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 1153022670011826202) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3391835) (lf 7674737344151785357360) (lf 1646725)) (node (lf 16040583345) (lf 1144014371514466358) (lf 16040583345) (lf 16040583345)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 2089199) (lf 1044959922616074328) (lf 2089199) (lf 2089199))) (node (node (lf 14161207443) (lf 113260301967438) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8412553066105004310580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 1130506870092955662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798679) (lf 936856480001851404) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 1026922978548154426) (lf 14698143899) (lf 14698143899)) (node (lf 1548349) (lf 8486484158687564480566) (lf 1548349) (lf 1548349)) (node (lf 8523620431) (lf 1022413883174158368) (lf 8523620431) (lf 8523620431)) (node (lf 1148555360443678910) (lf 7010591491709087449108) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773132748219717271556) (lf 1135026961925505114) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026930679425286276) (lf 8486466157483194499150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 846777891659677752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326245) (lf 7969786161343779700768) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 8560118000500578123808) (lf 90119)) (node (lf 12148056227) (lf 1026943867054456837) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821732469624815622) (lf 8412697195586731589710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1022431476971077688) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1646745) (lf 3244383) (lf 1153040263674527792) (lf 1646745)) (node (lf 104465417158798) (lf 1008908581716361274) (lf 104465417158798) (lf 104465417158798)) (node (lf 5302181903) (lf 9298185953719744233562) (lf 5302181903) (lf 5302181903)) (node (lf 13577312605488510992432) (lf 140753059471464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46732801155093) (lf 117658348478550) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 8265069185507607035956) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1130517865209397262) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 140751447654412) (lf 2023639) (lf 2023639))) (node (node (lf 14698373275) (lf 1144016568860000314) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 8855446061760190873654) (lf 12685107381) (lf 12685107381)) (node (lf 1576312652178309198) (lf 1022420480244023328) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 17249050849) (lf 7010609506107596963860) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3178809) (lf 1153030366995988512) (lf 1335431)) (node (lf 12282306727) (lf 1080989263820882020) (lf 12282306727) (lf 12282306727)) (node (lf 4899528773) (lf 9372026966613175435342) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 972880880249536572) (lf 15638257833) (lf 15638257833))) (node (node (lf 147335631970308) (lf 3342697) (lf 1153029269363392572) (lf 147335631970308)) (node (lf 1466419) (lf 119857371365460) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 9372081019704308629600) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 140747554865164) (lf 958563) (lf 958563))) (node (node (lf 118208171548823) (lf 139648580960261) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 9371927873127721943092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 1022431474555158548) (lf 1777753) (lf 1777753)) (node (lf 17248985273) (lf 7305631307199385174030) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832607381) (lf 1080977169327194190) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866551) (lf 8486430117691059191866) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345474257) (lf 140754333990944) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227913) (lf 1153049057888632852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8560118002699601379364) (lf 1105927)) (node (lf 3825606697) (lf 1144046255204073477) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 1135030259721961556) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 140750239850558) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3187075) (lf 8117540274411494113342) (lf 2214731791)) (node (lf 1482805) (lf 1080983767940464730) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 124805710135308) (lf 16175079633) (lf 16175079633)) (node (lf 2023651) (lf 990879885126008844) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 1035926879402246196) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 8855274924974350483510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439179) (lf 1022424877619511318) (lf 121510733439179) (lf 121510733439179)) (node (lf 1040507) (lf 7674737325460087685134) (lf 1040507) (lf 1040507))) (node (node (lf 105014031999119) (lf 126452763508820) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094107681) (lf 9371909862027747311674) (lf 4094107681) (lf 4094107681)) (node (lf 811043) (lf 846767996055027750) (lf 811043) (lf 811043)) (node (lf 3178773) (lf 1153024868766679062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3342673) (lf 1153030367398641702) (lf 335897)) (node (lf 1342104577679573002) (lf 1144013272002838580) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14698504331) (lf 9298167937122211463254) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 140754334302278) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 126452897726469) (lf 1153042464845299792) (lf 1204243)) (node (lf 99517816152213) (lf 1144052854421438588) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 17181925388) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852433461) (lf 972878680487821324) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 1135007170581987382) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1080963973643927606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 1022424877887946778) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345000124) (lf 6789122476433113088020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100813457) (lf 1144031962022789206) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022421580829409328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293467) (lf 1153042461221421082) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 8117414157129253093408) (lf 286731)) (node (lf 15369314469) (lf 1035951066443415557) (lf 15369314469) (lf 15369314469)) (node (lf 118211393167559) (lf 9371927887421373104206) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 1044959920468590648) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1006739467) (lf 3490145) (lf 8560136028093227171896) (lf 1006739467)) (node (lf 130854635749518) (lf 1135009371282964538) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405666967751) (lf 9371981937213971415130) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363537) (lf 792711602964119564) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981059645284720644) (lf 123155906601056) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 963869282075836468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 140752723230734) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 140753058463756) (lf 17114783927) (lf 17114783927))) (node (node (lf 120407194820747) (lf 963883578881130574) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 8855464076158700388406) (lf 16980091067) (lf 16980091067)) (node (lf 6510321697) (lf 1022424878290599968) (lf 6510321697) (lf 6510321697)) (node (lf 3187075) (lf 1153024868632461332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1153035864554209312) (lf 1597579)) (node (lf 15503515811) (lf 1144039658134208519) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1080981565829988436) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 1130524465366270012) (lf 15638241449) (lf 15638241449))) (node (node (lf 1216014781417381894) (lf 3375473) (lf 8117504244514963456060) (lf 1216014781417381894)) (node (lf 3959840803) (lf 131951999451220) (lf 3959840803) (lf 3959840803)) (node (lf 12396716465226540187664) (lf 9372026979807314968678) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 792718200033984524) (lf 974931) (lf 974931))) (node (node (lf 118209782145171) (lf 837768495797583924) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 9371954894725486215220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691760790363645214744) (lf 1044959918052671508) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248887001) (lf 1153009475066789902) (lf 17248887001) (lf 17248887001))) (node (node (lf 120958896832666) (lf 1144027563976278094) (lf 120958896832666) (lf 120958896832666)) (node (lf 12819292319) (lf 963872580610719802) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 846766896543399972) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 7231844335302459260950) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3342661) (lf 1153025969217847332) (lf 581639)) (node (lf 11879653543) (lf 1144052852743716988) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1135033558256894036) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1022431477776384068) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3416479) (lf 8560181070686570725444) (lf 3288473613)) (node (lf 31339638464533) (lf 1035951070201561184) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 103360737280012) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 846767993437601804) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 7896134305132256542774) (lf 12416639145) (lf 12416639145)) (node (lf 1126020867820241098) (lf 1022435872735952918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089211) (lf 8560226076996030562318) (lf 2089211) (lf 2089211))) (node (node (lf 855771900802187406) (lf 138547525812308) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1441185969646010400) (lf 8855419042361449857082) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859747) (lf 1022424878693253158) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 1153035863883120662) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187975) (lf 3178841) (lf 1153022671488221232) (lf 1187975)) (node (lf 1441956) (lf 963870386419318838) (lf 1441956) (lf 1441956)) (node (lf 14832771269) (lf 8855473100950141190230) (lf 14832771269) (lf 14832771269)) (node (lf 17114734831) (lf 1130524466708447312) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 98966650806324) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 8412535051706494795828) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076869) (lf 1022405085873045518) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549861) (lf 855787287454646284) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270064574753816586) (lf 1144014369970962486) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105016045559963) (lf 8412679167994082541622) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980386013) (lf 1022435873004388378) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529086) (lf 6789140490831622602772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 1026940570734198874) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 1035941170838667342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022435874480783408) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 7231871362397781671968) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 7305793446681575456800) (lf 548899)) (node (lf 1368103) (lf 1135030260460388448) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 9371954909019137376334) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960214593576) (lf 1022421581634715708) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5033385995) (lf 3359079) (lf 8560172056890246201400) (lf 5033385995)) (node (lf 1369155862660448272) (lf 981897979068366926) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131405532684431) (lf 8855464099248444571744) (lf 131405532684431) (lf 131405532684431)) (node (lf 132506789224625) (lf 140747017928716) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 126454441500774) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 1144013269855010868) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001705) (lf 1153003977508569102) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684894363) (lf 981897977524863054) (lf 12684894363) (lf 12684894363)) (node (lf 2072765) (lf 9298194941127789690934) (lf 2072765) (lf 2072765)) (node (lf 53332555800657) (lf 1130517866417356832) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 1153025968144105492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 1153042461624074272) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1026940568519524436) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 140750105632828) (lf 909421) (lf 909421))) (node (node (lf 13892722831) (lf 3482023) (lf 1153042463503122492) (lf 13892722831)) (node (lf 12148170915) (lf 1008923974879150166) (lf 12148170915) (lf 12148170915)) (node (lf 16174948559) (lf 124809066274904) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 738678302235164684) (lf 679987) (lf 679987))) (node (node (lf 7896026202252887867526) (lf 98961684070407) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 9372026952319524274228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1130491477466808342) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 1153018271159943182) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 88521357615247) (lf 117656804573268) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196298398) (lf 1035930175722389562) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013430876934635680) (lf 1022431475628900388) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293453) (lf 1153009475603660822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3260743) (lf 8560081975002093977638) (lf 1630343)) (node (lf 12416524453) (lf 927840489888661556) (lf 12416524453) (lf 12416524453)) (node (lf 1695947) (lf 8265123247394833252438) (lf 1695947) (lf 1695947)) (node (lf 137454927233226) (lf 140752723673156) (lf 137454927233226) (lf 137454927233226))) (node (node (lf 5436219409) (lf 3539325) (lf 1153049061109858372) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1035953269224816740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 124807723646988) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 891809487940616204) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 927841587722567734) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 8486430115492035936310) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 1022405086678351898) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347548) (lf 8560280120191559106574) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6509830169) (lf 981902375437156438) (lf 6509830169) (lf 6509830169)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1022435873809694758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 8117288053041151606810) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187973) (lf 3293529) (lf 7305793455477668479024) (lf 1187973)) (node (lf 11879637135) (lf 1035927980457377846) (lf 11879637135) (lf 11879637135)) (node (lf 14765605060) (lf 9372026971011221946454) (lf 14765605060) (lf 14765605060)) (node (lf 16040911055) (lf 140754334384208) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 102265185058823) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 7600896326860307644468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045589) (lf 1022418280012775438) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523800679) (lf 140750105313292) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 963872583899070522) (lf 10671579283) (lf 10671579283)) (node (lf 1126004373065261210) (lf 9371909859828724056118) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523620443) (lf 1022407286104293408) (lf 8523620443) (lf 8523620443)) (node (lf 9445881521099734106302) (lf 7674638249566820237332) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1017911383462019235) (lf 1080983766262743130) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490495683) (lf 8043744299713359953998) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 140752723509296) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 7231916398394055458848) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1153029267484344352) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1144037459715145824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9371972923417646891086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 1022425979681292348) (lf 16175145191) (lf 16175145191))) (node (node (lf 111061010333835) (lf 3211625) (lf 8117423179721670639676) (lf 111061010333835)) (node (lf 16174686377) (lf 1080977170870698062) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416656526) (lf 9298194964217533874272) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1085498367650955440) (lf 140747420631052) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 84023517546404981246148614) (lf 131951999639664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 8412697181293080428596) (lf 135802102669479) (lf 135802102669479)) (node (lf 972895731106496662) (lf 846758100450377748) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577798329) (lf 6125039686479826386958) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832607387) (lf 1026933973798649934) (lf 14832607387) (lf 14832607387)) (node (lf 8523341879) (lf 927843783457488954) (lf 8523341879) (lf 8523341879)) (node (lf 12986944727638820388896) (lf 1130524463487221792) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 1153035863748902932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3440961) (lf 8560081973902582349860) (lf 565253)) (node (lf 7046766631) (lf 1144040757645852679) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1144034160575987796) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971))) (node (node (lf 13892837519) (lf 3473779) (lf 8117459209618201296958) (lf 13892837519)) (node (lf 12282388627) (lf 1144031963700510806) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573265) (lf 124804904730636) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007267) (lf 882793492458504204) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 1008905281637974068) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 7896044233139708969014) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1022418280549646358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153056760108089528) (lf 1153024868229808142) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 105014166282383) (lf 123154362794068) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325425) (lf 8265105217603160948794) (lf 4228325425) (lf 4228325425)) (node (lf 9445746396616225063072) (lf 140752723410980) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244303) (lf 1153018271696814102) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204805) (lf 3178833) (lf 8117414160427787976742) (lf 204805)) (node (lf 15637881001) (lf 1008905283181477940) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 9298140915524447191126) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 3441023) (lf 1153042464174211142) (lf 11879587985)) (node (lf 101716973740197) (lf 1135033560538775654) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 124809065988108) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 846777889042399244) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 14563877013) (lf 14563877013)) (node (lf 34638576115739) (lf 963870381587464246) (lf 34638576115739) (lf 34638576115739)) (node (lf 68725718605909) (lf 1022413882771505178) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 6789077440436839301140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805829777) (lf 1035945570965700694) (lf 10805829777) (lf 10805829777)) (node (lf 13624729795) (lf 9298185936127558189114) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004484) (lf 140754334040102) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162395) (lf 1153024869035114522) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3490139) (lf 8560181059691454447664) (lf 1253521)) (node (lf 16040468623) (lf 927843788423544890) (lf 16040468623) (lf 16040468623)) (node (lf 5436465223) (lf 8855446081551400173658) (lf 5436465223) (lf 5436465223)) (node (lf 1958095) (lf 140752723837016) (lf 1958095) (lf 1958095))) (node (node (lf 12013756563) (lf 10604290132) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 9297996781644673400884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 1022421578547707918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798647) (lf 990899676335603724) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1026922978682372154) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 8855419040162426601526) (lf 4094124085) (lf 4094124085)) (node (lf 6107619407) (lf 1130500274231050272) (lf 6107619407) (lf 6107619407)) (node (lf 17249067261) (lf 7231952420594004721684) (lf 17249067261) (lf 17249067261))) (node (node (lf 10773348921001831055364) (lf 1144034160575987717) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8855401038958056620110) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022420481854636088) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 1153018272367902752) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 1153022670414479392) (lf 155655)) (node (lf 15369281699) (lf 1026943869269082208) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 8486484171881704013902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498665) (lf 1130517868027969592) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646761) (lf 3277151) (lf 1153042462697816112) (lf 1646761)) (node (lf 130854635831462) (lf 1026922980225876026) (lf 130854635831462) (lf 130854635831462)) (node (lf 100949364581849158054887438) (lf 9371972930014716657754) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 140754334580840) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836929063844724740) (lf 119857371717722) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 8486430114392524308532) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1022435872199081998) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023607) (lf 990910671452045324) (lf 2023607) (lf 2023607))) (node (node (lf 102815008776339) (lf 1144016568994218042) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 9298167919530025418806) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 1130506871300915232) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 7231970434992514236436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3211577) (lf 7969930276531855818784) (lf 1597575)) (node (lf 15503532199) (lf 1135032459349426276) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 9372081009808703979598) (lf 5436416071) (lf 5436416071)) (node (lf 16175145189) (lf 1022435875286089788) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3359083) (lf 7969885255928744820796) (lf 1171471)) (node (lf 3691421747) (lf 123155906297940) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 9371981942711529554020) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 720660604922314764) (lf 958547) (lf 958547))) (node (node (lf 118209782161559) (lf 139648581017726) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8486511179185817124916) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130517865612050452) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 7674566188674247294990) (lf 16443580633) (lf 16443580633))) (node (node (lf 103364831690900) (lf 1135020364117164039) (lf 103364831690900) (lf 103364831690900)) (node (lf 12819325087) (lf 8855364999165921312826) (lf 12819325087) (lf 12819325087)) (node (lf 123709890896033) (lf 1022408385884373028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 1153006177068728342) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3227973) (lf 7010609514903689986084) (lf 122887)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1144037459110920276) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 140752723623998) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3219847) (lf 1153040264614051902) (lf 3288473615)) (node (lf 29140480991253) (lf 1135026963469008986) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206673) (lf 124806381305868) (lf 15101206673) (lf 15101206673)) (node (lf 2023635) (lf 140748226035724) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 1080962875541815348) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 9297996782744185028662) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510733439131) (lf 1022425977131155478) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 8117459183229922230286) (lf 1007707) (lf 1007707))) (node (node (lf 7010483411371519295630) (lf 131950321729620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094042145) (lf 8265123232001670463546) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 1022420480646676518) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 8117423158830949711894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3424597) (lf 1153042462026727462) (lf 598041)) (node (lf 12685025445) (lf 837769596852715574) (lf 12685025445) (lf 12685025445)) (node (lf 14027415749) (lf 9371954913417183887446) (lf 14027415749) (lf 14027415749)) (node (lf 7449927759) (lf 1022435876628267088) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 139646903238663) (lf 1153049061915164752) (lf 1543675923)) (node (lf 103916265447589) (lf 819754093865517108) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995625029) (lf 1022398488803180558) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072821) (lf 990893079265738764) (lf 2072821) (lf 2072821))) (node (node (lf 50031738707987) (lf 1144014369366392837) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550600218) (lf 1144014369366638646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 1022425977399590938) (lf 1810651) (lf 1810651)) (node (lf 1153060609606779068) (lf 7674566191972782178324) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1008894837821472912) (lf 1144031961552699399) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042021443) (lf 963883575726997582) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 1022424879364341808) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178785) (lf 1153049058291286042) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 1153024869437767712) (lf 548875)) (node (lf 125906229469349) (lf 1035951068658057312) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 8486511193479468286030) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 140752723574840) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812045835) (lf 3514795) (lf 1153024871048380472) (lf 1812045835)) (node (lf 1450033) (lf 1144016570537721914) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 9298239996915272777818) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191877809) (lf 828740400519954444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 123155906297863) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091763) (lf 981883680853753908) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 140754333843470) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1153002877996924942) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073901723) (lf 963883579015348302) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548469) (lf 9298185933928534933558) (lf 1548469) (lf 1548469)) (node (lf 6510288977) (lf 1022425977802244128) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 7231979442191768993812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3440955) (lf 8117540257918819696672) (lf 1335443)) (node (lf 127005875298467) (lf 1144039658738401380) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 1135024762163740756) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 1044938474623098940) (lf 16175145161) (lf 16175145161))) (node (node (lf 1216014781350232070) (lf 3408241) (lf 1153035866433257532) (lf 1216014781350232070)) (node (lf 3959840787) (lf 138549069316180) (lf 3959840787) (lf 3959840787)) (node (lf 101553901350691461298454544) (lf 9372081023002843512934) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 828746997589819404) (lf 974899) (lf 974899))) (node (node (lf 118209782210711) (lf 927840488210939956) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 9298185932829023305780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 140752723279892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248886969) (lf 1153011674090078222) (lf 17248886969) (lf 17248886969))) (node (node (lf 120958896783508) (lf 1144027563506122759) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325175) (lf 981886979388637242) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441441) (lf 1022420480512458788) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 7674566193072293806102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3162439) (lf 1153030367264423972) (lf 1171591)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1144040757645852756) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1022435875822960708) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3441021) (lf 1153030369411907652) (lf 5435957261)) (node (lf 33538661720085) (lf 1080987066475348064) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 124807186710540) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 936839987327189004) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 1144013269854748679) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 8043708257722201391158) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241050) (lf 1044959918186889238) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2056411) (lf 1153035863346249742) (lf 2056411) (lf 2056411))) (node (node (lf 855771900802154638) (lf 139646433132549) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1441185969645944864) (lf 9298140900131284402234) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 1153042460952985622) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253511) (lf 3211609) (lf 7010609521500759752752) (lf 1253511)) (node (lf 1540272) (lf 981884784928833590) (lf 1540272) (lf 1540272)) (node (lf 120960239354052) (lf 9298194958719975735382) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194319) (lf 1044959922079203408) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 100066162417718) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8486322028001467220020) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 1022407284896333838) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549813) (lf 882808885621522444) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064576834265106) (lf 927843786880041018) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103916399648923) (lf 8486466144289054965814) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 1044959918455324698) (lf 2072797) (lf 2072797)) (node (lf 141304358953151) (lf 7010501419716539875348) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1080977167783460942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1022438073504071728) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326241) (lf 7969741125347505913888) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1144037459110920197) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 8486529207877977800782) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 882808887701962812) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3424615) (lf 8560280143281303289912) (lf 10403045515)) (node (lf 1450153) (lf 1008919576832639054) (lf 1450153) (lf 1450153)) (node (lf 1071971074416656582) (lf 9298185957018279116896) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419117745) (lf 720657306387382284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 131951999451141) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 9298122882434240004148) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1022408384810631188) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249001689) (lf 5903651735997144842254) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832378011) (lf 1008919575154917454) (lf 14832378011) (lf 14832378011)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 1022435873407041568) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326211) (lf 1153029266679037972) (lf 3326211) (lf 3326211)))) (node (node (node (lf 106501) (lf 3350935) (lf 1153049058693939232) (lf 106501)) (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1035947767908483156) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 140752723607612) (lf 893027) (lf 893027))) (node (node (lf 10671480971) (lf 3359091) (lf 1153049060572987452) (lf 10671480971)) (node (lf 12148170899) (lf 1035945572643422294) (lf 12148170899) (lf 12148170899)) (node (lf 14027448465) (lf 124804099325964) (lf 14027448465) (lf 14027448465)) (node (lf 111830139851395718072385586) (lf 747685501624123404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7896026205551489900678) (lf 963869285364187188) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 9372080995515052818484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 1022407285433204758) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 6936804512115580141582) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 105014166282395) (lf 119855693643860) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228358201) (lf 1080966172667183162) (lf 4228358201) (lf 4228358201)) (node (lf 1153045214430691488) (lf 1022435873675477028) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3293511) (lf 1153018272770555942) (lf 139271)) (node (lf 15637749925) (lf 98966650388532) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 8412697199984778100822) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 140754334285892) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 3359103) (lf 8117504250012521594950) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 1135032461027147876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107619411) (lf 124807857881100) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 936845484885409804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 100064484294710) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 8855364996966898057270) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1130491477735243802) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 1153042460416114702) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830161) (lf 981902375571374166) (lf 6509830161) (lf 6509830161)) (node (lf 13356277955) (lf 8855446063959214129210) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130524463889874982) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 1153009475872096282) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253509) (lf 3342681) (lf 8560172052492199690288) (lf 1253509)) (node (lf 16040468647) (lf 1080963976731164726) (lf 16040468647) (lf 16040468647)) (node (lf 14765654212) (lf 9372081014206750490710) (lf 14765654212) (lf 14765654212)) (node (lf 1958119) (lf 1022438076188426328) (lf 1958119) (lf 1958119))) (node (node (lf 10403111059) (lf 102265185689658) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 8043618184630142189620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 846754801915494414) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800663) (lf 990896377800671244) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579275) (lf 981886982408585274) (lf 10671579275) (lf 10671579275)) (node (lf 1126003273486450842) (lf 8265123229802647207990) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510272591) (lf 1022408385615937568) (lf 6510272591) (lf 6510272591)) (node (lf 1153061709118619838) (lf 8117360107336654782484) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1351717) (lf 1080983766396960858) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 8265105228598277226574) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 140749300523056) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260709) (lf 7305703374689027883040) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 7674737335355692335136) (lf 1597573)) (node (lf 10847144912192706764806) (lf 1035953265466703877) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8486466157489772093574) (lf 8855473096552094679118) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404873) (lf 1130512370738184252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206973497100812292) (lf 3228009) (lf 1153025970828460092) (lf 1206973497100812292)) (node (lf 16174686353) (lf 1135020366399242318) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416623758) (lf 9371981940512506298464) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011731607728) (lf 693636807732150284) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10256777044238889312262) (lf 138549069389948) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802102669463) (lf 8486484157588052852788) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068054) (lf 1022420479438716948) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577667257) (lf 6493974567954688507918) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684894357) (lf 1035941172919189582) (lf 12684894357) (lf 12684894357)) (node (lf 69823216705591) (lf 7896134307331279798330) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961617) (lf 1044959918857977888) (lf 123709890961617) (lf 123709890961617)) (node (lf 3383707) (lf 1153040261795479572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3522881) (lf 1153018272636338212) (lf 1220741)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1026943867054456916) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1022431477373730878) (lf 909411) (lf 909411))) (node (node (lf 7600770206283894702214) (lf 3539315) (lf 1153030369009254462) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 1008926173902405722) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 124805307432972) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007251) (lf 891800691847462924) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 8043618185729653817398) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 846759199962005526) (lf 1794139) (lf 1794139)) (node (lf 1153055660596461752) (lf 8117423154432903200782) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 87421577519247) (lf 125353251864660) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325409) (lf 8486466146488078221370) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 140754334023716) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 7674674279463350894614) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204817) (lf 3211601) (lf 8560136018197622521894) (lf 204817)) (node (lf 8560118009301034123428) (lf 1035926880945750068) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 9371927891819419615318) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 1022438074980466758) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 3473791) (lf 1153049061244076102) (lf 14027071633)) (node (lf 101716973740181) (lf 1144040759793533030) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 124809334456332) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 882806686598234124) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1035927976698888197) (lf 12416458905) (lf 12416458905)) (node (lf 34638576050203) (lf 981884780365381686) (lf 34638576050203) (lf 34638576050203)) (node (lf 68725987057749) (lf 1022418280818081818) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 1153003977911222292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813471) (lf 1080981567239487574) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 9371972912422530613306) (lf 14161600707) (lf 14161600707)) (node (lf 1099005867797004452) (lf 1022418282294476848) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195163) (lf 1153025968546758682) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384593) (lf 3539291) (lf 1153030368069730352) (lf 1384593)) (node (lf 12819161231) (lf 102265185271866) (lf 12819161231) (lf 12819161231)) (node (lf 44535523106831) (lf 9298167939321234718810) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 140754334449752) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 10604306516) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9371783757939645825076) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1022424877082640398) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 140750776483852) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1035930177937129530) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 9298140897932261146678) (lf 8389107771) (lf 8389107771)) (node (lf 8523571287) (lf 1022418281220735008) (lf 8523571287) (lf 8523571287)) (node (lf 17249067249) (lf 7674674278363839266836) (lf 17249067249) (lf 17249067249))) (node (node (lf 88255274414891845003001860) (lf 1144034161046044762) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 9298122896727891165262) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 1022421581366280248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 7231952427191074488352) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548871) (lf 3260715) (lf 7674692299359418548256) (lf 548871)) (node (lf 125906229436579) (lf 1026943867054456839) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 8855419053356566134862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243913) (lf 1022435875017654328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 1153049059767681072) (lf 7379454317793767374980)) (node (lf 130853696225422) (lf 1035930179480633402) (lf 130853696225422) (lf 130853696225422)) (node (lf 114912858300615) (lf 8855473103149164445786) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 720654007852449804) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10182981044251920580612) (lf 119857371734106) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93694038668630720082395158) (lf 9298086853637220974644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839052823) (lf 1022438071222370318) (lf 5839052823) (lf 5839052823)) (node (lf 17114783975) (lf 1044956066809085964) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194820755) (lf 113258623828046) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548475) (lf 9371954895824997842998) (lf 1548475) (lf 1548475)) (node (lf 6510321753) (lf 1022421579755667488) (lf 6510321753) (lf 6510321753)) (node (lf 1157564759124345056) (lf 7969840197942238478356) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1204363) (lf 3326265) (lf 8117504229121800667168) (lf 1204363)) (node (lf 127005875314855) (lf 1135032459483644004) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 981902372551442516) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 1130522266342981692) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215980696489771014) (lf 3457387) (lf 1153030368875036732) (lf 1215980696489771014)) (node (lf 3959857203) (lf 125354929586260) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 9372026978707803340900) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 738675003700232204) (lf 958515) (lf 958515))) (node (node (lf 100615985488019) (lf 139648580960263) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8855446060660679245876) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 1022435872601735188) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580601) (lf 7969714093854136991758) (lf 16443580601) (lf 16443580601))) (node (node (lf 120957017735316) (lf 1135020364855738446) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114325179) (lf 9298086856935755857978) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 1022413883442593828) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293449) (lf 6493974572352735019030) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3260741) (lf 8117414159328276348964) (lf 188423)) (node (lf 7046897705) (lf 1144046255204073479) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1035953265466703956) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 140754334236734) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3375485) (lf 1153042463637340222) (lf 5435957263)) (node (lf 33538930286629) (lf 1144034162723766362) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 138000520839180) (lf 16174948497) (lf 16174948497)) (node (lf 2023603) (lf 828752495148040204) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 1135006071070359604) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 9371783759039157452854) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733373595) (lf 1022431474689376278) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 1153030365788028942) (lf 1007675) (lf 1007675))) (node (node (lf 720663361889681550) (lf 131950455947348) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 3825606689) (lf 8412697184591615311930) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 1130506871703568422) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 1153025968278323222) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3490133) (lf 7674674293757002055728) (lf 598057)) (node (lf 12617908388) (lf 927841589400289334) (lf 12617908388) (lf 12617908388)) (node (lf 14832771275) (lf 8486529212276024311894) (lf 14832771275) (lf 14832771275)) (node (lf 8523735119) (lf 1130522267685158992) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 98966650789940) (lf 1153042465382170712) (lf 1812111379)) (node (lf 103916265447573) (lf 8043600170231632674868) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995624981) (lf 1022399588314824718) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007269) (lf 1044936275599491084) (lf 2007269) (lf 2007269))) (node (node (lf 50031738707979) (lf 1144014369836744758) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178115550791936065562) (lf 8043744286519220420662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 1022431474957811738) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 8560009907512451268628) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 981897974504915022) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1022425978875985968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 6493992592248802672672) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 7969849211738563002400) (lf 286739)) (node (lf 15369412773) (lf 1080987064797626464) (lf 15369412773) (lf 15369412773)) (node (lf 118211393151171) (lf 8855446074954330406990) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282128667113555558440) (lf 140754334187576) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812062219) (lf 3424613) (lf 8117423177522647384120) (lf 1812062219)) (node (lf 7583703081) (lf 113260301549646) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 9372026973210245202010) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419314385) (lf 846754799297871884) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 123155906617440) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 1008905279020630068) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1022405086275698708) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 5903633721598635327502) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043618172539877081226) (lf 981897974504865797) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 9371972910223507357750) (lf 16980091061) (lf 16980091061)) (node (lf 6510288929) (lf 1130512368859136032) (lf 6510288929) (lf 6510288929)) (node (lf 3227907) (lf 7969849205141493235732) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1153040262600785952) (lf 1597587)) (node (lf 15503646887) (lf 1080990361923141637) (lf 15503646887) (lf 15503646887)) (node (lf 7047028805) (lf 1144031961552699476) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 1044959920737026108) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671497359) (lf 3441009) (lf 8117540273311982485564) (lf 10671497359)) (node (lf 12282405043) (lf 139648580960340) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078722576) (lf 9372081028500401651824) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 811091) (lf 936833390257324044) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 927840488345157684) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 9371972909123995729972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 140754333892628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248755897) (lf 1153012773601722382) (lf 17248755897) (lf 17248755897))) (node (node (lf 120958896832660) (lf 1144027564110495822) (lf 120958896832660) (lf 120958896832660)) (node (lf 140200551833759) (lf 1008908577555513402) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345375905) (lf 1022424878559035428) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 7969714098252183502870) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3211591) (lf 1153042461892509732) (lf 1237127)) (node (lf 15637749927) (lf 819754098831573044) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 1144046255204073556) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 1022438074846249028) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3473789) (lf 1153040265016705092) (lf 3288604689)) (node (lf 93089501971846011145191444) (lf 1135030262003892320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107603027) (lf 138001326243852) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 140748628738060) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 1144013270459334708) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 8265069186607118663734) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820175514) (lf 140752723296278) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056379) (lf 8117540248023215046670) (lf 2056379) (lf 2056379))) (node (node (lf 855771350710796430) (lf 139646903238740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441184869865881632) (lf 9371927876426256826426) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 1153049058022850582) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384583) (lf 3227993) (lf 1153024870511509552) (lf 1384583)) (node (lf 1540260) (lf 1008906382693105718) (lf 1540260) (lf 1540260)) (node (lf 13960298692) (lf 9371981935014948159574) (lf 13960298692) (lf 13960298692)) (node (lf 1974511) (lf 1130531063778312272) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 100066162434102) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 9297978767246163886132) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1022408384407977998) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 972880879511109644) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064576834265098) (lf 102263507550266) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1126004373065261234) (lf 8855401025763917086774) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510305367) (lf 140752723329050) (lf 6510305367) (lf 6510305367)) (node (lf 141304358887615) (lf 1153011674492731412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 1035947767908483077) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565910645915652) (lf 1135020364117213262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805324288167) (lf 1044959919931719728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178789) (lf 8560036935707285307424) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 8117450185926272122912) (lf 1138821)) (node (lf 10846928731713944436742) (lf 1144037459580928096) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7896134315035445444742) (lf 8855464089352839921742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 1022424880169648188) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3457383) (lf 1153042463234687032) (lf 13624270987)) (node (lf 1450129) (lf 1026933975342153806) (lf 1450129) (lf 1450129)) (node (lf 936862535504150670) (lf 9371972933313251541088) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011731804368) (lf 882786895388639244) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10256632912558071889926) (lf 131951999623280) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505339063) (lf 9371909858729212428340) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1022413882368851988) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001657) (lf 1153006176531857422) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684845205) (lf 1008919575289135182) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 9372026953419035902006) (lf 4228341815) (lf 4228341815)) (node (lf 53332555735073) (lf 1130522264463933472) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 8560181044298291658772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3375425) (lf 7674593222366639472676) (lf 172037)) (node (lf 3288670247) (lf 1144040757645852677) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1080983764853276756) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 140750105829436) (lf 1007725) (lf 1007725))) (node (node (lf 113810124955787) (lf 3391859) (lf 7969876249829001691198) (lf 113810124955787)) (node (lf 12550856883) (lf 1080981568917209174) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 124804502028300) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 792721498568917004) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551422750854) (lf 981883683739484212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7600896327959819272246) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 1022408384944848918) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913395896) (lf 1153022669206519822) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 88521357582479) (lf 119855827861588) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358193) (lf 1144016568389894202) (lf 4228358193) (lf 4228358193)) (node (lf 1153045214430625952) (lf 1022438072698765348) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162383) (lf 7674638250666331865110) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3342663) (lf 8560118003799113007142) (lf 204807)) (node (lf 12416589993) (lf 963869286907691060) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 8486484176279750525014) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 1022431477910601798) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 3383707) (lf 1153035867104346182) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 1144039660281905252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151171) (lf 124808529051660) (lf 5839151171) (lf 5839151171)) (node (lf 2007157) (lf 990888681219162124) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 981884783251111990) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 9298086854736732602422) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555817045) (lf 1022407285701640218) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675216444) (lf 1153049057485979662) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297089471455625232) (lf 1008923973335646294) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624713411) (lf 9298167921729048674362) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 1044959919260631078) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 1153018271965249562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384581) (lf 3359067) (lf 1153029268558086192) (lf 1384581)) (node (lf 12819243151) (lf 1135007172259708982) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1130524467245318232) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 113260301951054) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8264979113515059462196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1022420479036063758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 140750239547404) (lf 8523800631) (lf 8523800631))) (node (node (lf 12550660251) (lf 1008908580172857402) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078618) (lf 8412697182392592056374) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8523620439) (lf 1130494776672829472) (lf 8523620439) (lf 8523620439)) (node (lf 1153061709118554302) (lf 1153018271562596372) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 55528894308389) (lf 1135026961791287386) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369576645) (lf 8412679181188222074958) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 140754334122032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 7674638256163890004000) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 8117459193125526880288) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1035953267547095140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489704943750) (lf 9371981930616901648462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 936852083230507068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206973497100812292) (lf 3260777) (lf 7969876248729490063420) (lf 1206973497100812292)) (node (lf 16174686377) (lf 1144027565653999694) (lf 16174686377) (lf 16174686377)) (node (lf 1071970524325265550) (lf 9298240000213807661152) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011328954544) (lf 720658405899026444) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10256777044238822162438) (lf 138549069316103) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841255) (lf 8855419039062914973748) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270018969750) (lf 1022424877485293588) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17248985321) (lf 6789122473134578204686) (lf 17248985321) (lf 17248985321))) (node (node (lf 14832378005) (lf 1035941173053407310) (lf 14832378005) (lf 14832378005)) (node (lf 12819325111) (lf 8043708259921224646714) (lf 12819325111) (lf 12819325111)) (node (lf 141302345474265) (lf 1130531060557086752) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178761) (lf 8560280123490093989908) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7010591500505180471332) (lf 1351813)) (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1035951066443415636) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1130517868430622782) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 3252619) (lf 7969930293024530235454) (lf 1187857)) (node (lf 12550824083) (lf 1026940572411920474) (lf 12550824083) (lf 12550824083)) (node (lf 15101206729) (lf 137999446966284) (lf 15101206729) (lf 15101206729)) (node (lf 2007219) (lf 936836688792256524) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 1026919677798285319) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 8264979114614571089974) (lf 3825655833) (lf 3825655833)) (node (lf 6241869851) (lf 1022420479572934678) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 1153025967741452302) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031895) (lf 125351037140999) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228259873) (lf 8855401027962940342330) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 7305757412386998288406) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335889) (lf 3244369) (lf 1153024869840420902) (lf 335889)) (node (lf 3959775267) (lf 1080962877219536948) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 8486511197877514797142) (lf 13893197963) (lf 13893197963)) (node (lf 8523751535) (lf 1044959921408114758) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 3539327) (lf 8117540284307098763344) (lf 14027202705)) (node (lf 103915996995749) (lf 1135039058096914544) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 127558583386124) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 891813885987192844) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 1035927978779656246) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 1008906378532257846) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567320846489067610) (lf 846761398985261082) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606975708) (lf 1153006176934510612) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123705863954577) (lf 1080981567373705302) (lf 123705863954577) (lf 123705863954577)) (node (lf 14161633475) (lf 9371981919621785370682) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 846773493613166640) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244315) (lf 1153030366593335322) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646737) (lf 3342685) (lf 8560226095687728234544) (lf 1646737)) (node (lf 16040583335) (lf 963872585442574394) (lf 16040583335) (lf 16040583335)) (node (lf 7449747535) (lf 9371954915616207143002) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 1044959922884509788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 117658348462166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 927840484922605620) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401671) (lf 1022425976594284558) (lf 5973401671) (lf 5973401671)) (node (lf 2089207) (lf 990906273405468684) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 1135009369605242938) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 9371927874227233570870) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523571279) (lf 1130504672277626912) (lf 8523571279) (lf 8523571279)) (node (lf 17249067233) (lf 8560117993903508357140) (lf 17249067233) (lf 17249067233))) (node (node (lf 10773348927599102173188) (lf 1144034160575987719) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98530627489893313900199942) (lf 9371909873022863589454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1022424879901212728) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7969822190140798730272) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p43162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f46ed8dbd05ca45fa415d22b0e6239f430d92211832192c464869d1056368c62381a11d0248e42ac9236a4731d346194c47988e3a04276819d1a5d20ae325869d1cfa1d344158c471d0216542ad84c318ed311e0d18d2f09de11ac72a482b9bee0de43a5873f0e9e48e42aa8bb11892311c1df882b239d1e963d2810711521f228c2c069230a21c291cc64b0d3a39f47408595246f130c61e48c9a44248ac349922d0e6239f47398431051a18b419b8c1906f21cfc328867d19c600d4066922f08e2155491b86db07f21d5c1ea88c91cc6232c0258839079e052c2cc8069095e48c691887a2a46f48d40d08da2a46b10c40a585990a5e12bc919c86f246322fc42f522f8ca211ba916c651008211ba915c64b24530a6434c5227809a0a2a3f9c8bf0fe548965148a2d010d4886364864b0d72189434c82650bb9306660c8ad4a43f03640434c198c961d2c654874d19061b0435c921f0e6e1cd4317862d18321a745138a252442488e14e8086a4431d34641874b195214e49104c198afe306290fc64b243e1a749118c1989663062911c74b19521d342bf8c82a43f289c51286c10d72095c90f869301be1ccc222921ca43f1d2c654874d1906192c34b8731243e48862b98c94a1e743cc1e4521f83ba16e290ec161010d2ff62bf8bfca4370a6490cc66f0511485e19a832d01ea054c0985215847a07e2909d1fb0ca5484606e81e501061322907c17706e70e1c1b951c9857e0af48dd487d8e9619e48e44833906620fc43e520d81b60792905c52521cd48260b08257240f037c0435205907e20ca44bc8b3112d480e20a85f68ed71d0c3b586ad06c1480689988c6a3ff1a0c1468284a32b1d1c1cb9194a33716fc8cd51fd81ae02f28fdc64f0d9e15428fcc3fd0bcd47de2598498a3eb110c04350ef8e9e0dd487782bd057e46fa3edc8c30fb5229e8c280688c8f229c32351f38cd61dc28ecc45d23b147c63378284a3df1c243b851bd8e9e1b4c15e82bf237a154a2a6c74f0ac6060c2a686d306ed1e5e3cb88c88f3b1e744638754a3db46ec32951eb8176126a8f4c74f074e19e41b786c70ef1479e1c3826c90ef235c43b51e5882a43b28f1c74f06e5478633587769117232446588388f331e6444551df81ea04da8cbc74f056e465a8eec74f074a0dda8edc711025a0cd228fc7110669146e28f86c50a3547663368652a3af117c22d8032a3ab1d0c3a991d3a31a473a8e8c4150e1a17f413e849ea39f1d0c37986630ed517ae2df85eaa39b171c33984150e1a17f28e5c45322d947261d38772a38f0eb43b951c5849e09242ee48a58f3a229432351c38c8e231c46b88a4a3830a64134487b8f3221ea43cc8cb10f146fe23191bd88c200ca8ddc45908aa00ca8dcc09907be03f401951b7870e09ba8dac6010bd146ce44a88daa36317242e58032a35f1a0c8d6c8c9119622b23c5c78b0f6e02a28d5d0f1115546a632f91a78e861daa8c8c74f074a46428d2c74f2321468e05d83a5051146862e2916ca33f1c44096832ea31b463446a519d8da6148244ac8c11129466e1fe85eaa3331284342519787420dba8cac2a906c1464e26c8711025a14828c8c17706ed463e43b918d91ae231a8c5c675046146260768112a30f19d48a6518591521e928c1c2bb0daa03e4197518187aa10628bfc03f049207b410842fb862a0d4a178c2f10d7e0bea8bec7c522f723143f3416f89b215320b6c16f001205b2078c0f301e21b528bcc2b106dd45de0978711026145d6157832ea1db1c3c8765173807a0564043515d8be210f48ae51718dd20bd28b7c05307b6114c20b5021a2da194c3a6818ea033092c1248268a02b405480c842b2051404e809902108464062809c429085e404a80ac433085e40528b6c74f0ca545ae0b0844922c545a6339916788a6194a8b2c00d000213c41f4515d80a245727f3c24504823f9a8b1c051049a021a8b0c6790765457e22b8652a2bb08c4018841aa2b7014c21e8086a2b340d433f902aa2af0d4c8aac6e905f1454e0c8819305f1454617283528fe323143f8401b80a2006a8a6c2492299453e0ae81e4a29b01440f68230803708c400d8086a2970034001800100d20ffc3cf884d918621328a4c4bf010d451e0ee85b4a28b1d243758760a287111c0435141a27a1d6c89fc8c70f3a20a445a83610c861ad289ec6350c761ad41b088b9118220b2881c74d220544ee03d853aa27319ec24f51378e0614cc28c5135830e062c01950f989b21d3487c855308c21062899c8d7105144c609681cea25f103c019482b91aa23643ce8797118e20ac3ab86a7221144b605d8288a2570ce41e55129825a1472889cad9222632aa893c2b105f14496107826ea2471b9489151218e924482891c749072644862b68766a23f072413b81c6a23b1d241c986e50ec1446e2e285daa2331f4c45f87baa22f1c4436a51158e9a115c2a851138ae615e42bb8c87183a31ac888c74d02f243e2887c0bb039d44362b6883d8e921b943b3479b8f3620f2885c4410e6544263ac863b06c1441e1fa8032a20b1d3426c910388ba152a880c74d21f143ee1b186a721f543fe46c90fd919620aa87dc3650c761d5287cc45d21ef13642a950f587aa10dc37383f8a1e720dc878c8d711a943be2a886d306e943b62e38675045e17f2875c70b0ef1305632e86611829) (q (ReplayFast.packedGroup 6 0x122404b52c381b20a1c960d14d04d5121e24392bf87b6106295ec6bb0d861cca04bc097017921662e3822f10b14aee3a2874717994ae637385c50bba1cd4129929ea56f1b9c3128732a56b2b3c2b98ac4a5671d143a18c90a4071c0c33685c70c36480a954d2a92563014c28d52af8b96084413552ad8de61bd46365299869a4a62885c34d024a0cc22edc6e72216176a39ed2a70e794aae381851d0d7a1cda731c02b08be398a954c7030a3614741ee8418a54f15e42b98c088e7b30442bf8c7c8e771cec35b873ca54b117c05b809a925714dc49552a382aa054c39b52a18d8e1afc94fc7330e6a05841a9529d8cda114c24d529b8a6a146a94cc34b010d4a5e382862f06961cd294ac06f00460842949c04f00a20cd2948c66d09661a7225ec66d097a1a72947c705069a0484197479d8e821e72946c6bd0a1a1cda46ac8d711aa473a945c6d90cb21d563a08754a513171c42c52878dfe21f2942c39921394a0e8248f8b05964232940c03d007e34746d682cb1bf5449e01e803f0dd2449a3abc7410ead216630d870124c120a645988588f3b1e74414527f91a61e6c1e4527d8e82474c3aa524b89de492a93dc50b0da949e616086d4a4db1ba49365277834211ca93ac03f24e70a641355271854a0ce4184526f886248fa936c03d007e0abc1a482f6a4d708d46eb523fa47e01a2934c27706ed499e034923f0145499625c8696a4c719bc34c52618cd217e292fc4c30d2d2be62e286e70c4a176a415caf9008219442378af9007e20ac349826a912322cc448478b808a1e2a055c0450155497633185e68f4722fc3d180688fdb218c0eb88350fd912b62569231a46201a257ccaf90c96496e14c869c919301a446481f8a4b31b6432c85bd05ee0bd40fa83790ba61d5492bc88f1182233292ac3bd1c8d494e0a98086a4a314440e6524f97fa14b291dc34d010d48e643587cf91861f3a495c539010d232e0ae892a916f232c45b86b495f320ac57c84c70d821ae491d87370d2618bc73e9239010e45cc09c815d02a634bc6d1924f1aa11e963d28068a49f011c6fb80cf0a02163c91b924d83ae2fde5fb87d2a497490c083924990da1f1646287c4a48f156c63f5243885a14ba04ec069013a48fe4be87a0a4771a4c398923f01ba383c91d8df6a47f1cc4349862f1c1e37dc91c808702be48ee1e38da2a473192c72a523781ca0462915c74b24562fd65fa856f0ae215cc5ff4bf597ea304c2bd8c6497eb15f42bf8bf4a4571d343a5922b18fe48b6600858118a548ae3a6874b2442488e62e8575181548862bb857917e545ee0aa812e9d0b328c63e857d18c51eb68bd87ac9cc7106c24f4e55809a01441434e3181b20a2270ec6f30df62e626e3c2a705522bba62ac30b11b62086460882098331b8445cc8c111721ad2409c8cb102521be45f886e98071f943dbc8c30f6d2ff64378bf7917e1fa2504ca0917fa316a504c57d0b0230224ecc39907362d124cdc85d12fb23143d6497982be24ae06d8086905720ac57c86c90d82192c35c86990d2e1cd44ec825701be25e44be808722c6014c2fc892b146925e64bc897d807e01047428dbd0b9e39524bcc0df0d721b0439a8257051a276404391630c961b2436085f900a61b6432c86b90e6a0cdc3a5873f0e9e24ac4be8a3d06fa0e641e4888b0ea924ae7428ddb0bc6398a415caf90d921b0432586b9105628244bc86250d321a5c2ed87350bba095c06f8041010e458c4cd874f1c720e041be820f1255266e32586c90d8217e4029874f146a26044cd837b041e25224cdce311b8e178c70e497995f2192c4cd897904ae18bc34c4af98d82192c35c862d0d2e289e222873292f320ac4bc826c92f703740434979941220ac3a78a271c720df44bd89792445289e5048a25144e488a4cdca0910561b0435c87350c5e18b471c8e0f07860f046d18df70d26266a504c82b0d821d3c35c89d91c72282439b8e0f02be0f0c6d14a098c4a0d445048bdb06f62cb2504c3510c4a280e1c0837d15f1276636086b90e66058439a482b8d821ae4415873713b2280c0af8da29407276435c86c110561cd4316862f244230646d1899b246e0684740499b8ca2192c34e8e73245a036c043915b009a398c24c8d0d08fa266a4ecc6b90d8220ac39a861b0c5a18bc39b922118321d34325867d1c1e48ac62a923f0d3a39cc91680d1248627642988a03141248ec0438e8101ae48e42408d0c93b348b4328864b17ee021c8ad804d14422764731849907fa266a5fbce730e9a194432580d71a1a126c2408bf7180549163288470a487164473952418f5a23143e8523f8d260f1c6fb523d808e1f4408c52378e9a48dc3a6855b098e27aa62ad22b0d721b0441587350c3618b439b9221183219f403a806d0a7214d40aa815b1aa234bc01b923d0966315291bd2370ab230ca62ac74d083a398c5fb850718a948f63a68e7301a248ec740923908ee107423d8e62a477165c63b855b187948e67398651033635c4671846f011a0fe404f83d50f5a398c462842510ba12aa915c6c10d7220ac39b92210e9a1d2c642922b0a7214d464b856f18d148ae35c86c110561cd4910874b1c1e18b43179225078e0a746fb49eb93da27ac0434bf78afa15fc5fb4a05940a28240434c4780d207ec464c7f10f4120ae910882b11920a646fb48c9846e) (ReplayFast.packedGroup 6 0x4e1e4539386a71348e4295538790e214aa9c2c3890ec14db6382936ca70708bc19a538181ea04c29bfc339054a0c2a9bec34926e94dee1c3836ea6f30df4465536d8dd24db29bbc6730e1a10542fb5375855e45c29b9c6db0ead4dc637385dea6df1bb43b048b38e1619e4459536d86921cda9b5c2af06920bca9b4c0c901454d9e33c83a70ef14d9610782f8a6c70e141588374a6c30e148bc5349870a4d22895c38122554d7e1c3916d0da20dd2972c6ef25c94d7638686d4a6b7114c98dc67326354d66377911aa6af0ddc0cd836ea6ab1c042fe5353854a1b749a55351829e04ba9a7c20f0bb94d3638685f8a69716fc37d88b8a6930ac41b853478dba1d5a9a2c7a7118d4d0e0888086a6830aa41b1533f82aa04d299ec81b0d694cee15882f4a6731c243bc5337870e0dd299ac151025d4cce10785dea66318e43a9532f830643ba996c45708e14cae0c19324a6530e4c3b353278cf6194a992c4570aa54c8e15886d4a46348c4255532191b21e5c3a9531f8cb21b643a9531d82ba021a934c45724d14c4e3809312a637105424a53198c2e1cca98bc7070ce21dc298ac6e311714c4e30b930ea62346343aa530f8cea17da986c86711a14c2e1ea8416a6131d54900d20106c54c1e2b5875ea60b213c42183eaa60703d48bb53018e664bfe3748352a5fb0fa44258068a5f71bac3af52f9887610f439952f78c52176a97ac3f722354bce07a92f182a604ba977c25b0c614bb612b8352a5d71e84974c803042d4b9e11d87a2a5cb083c17952e3a31e1d6a2ddc5690b754b863c687b8a5bf046c3e787948ec715ac3b152dd812a02f296dc4b125b3114c24a52d78cf24b5637f8770a58f19e48f752c38cee47ba957c56d0ec94a362b6875ea4d3158c2a5525d84b218c292cc0f5025d48de28d851909ba04ba91ac4d90a95485e32c91d4a42b19643ad51f98dfe474633b8770892f193424b51c787aa106a8a8c7890f29450633991d0a27b00d493351298e824962885c741228144263a09108a1f70a5c96150f98b8a4aba731c01f1cc5235e94992168c6f18dc89e48cb8e8243ea2edc5c50bb52316068923491871be48fc48c180a643e245fc5bf258d22f6388912891771c0c88548b58d8a4a32459c74b238d22c63a792689153011c91b48a38b7e4972450c2571195227e01c921485f7054c17d489d84a645421b2c74706c917462de85d0820b00dc08245e78b7e179a0fdc03903f507f601c81fc83f300e40fc43ef80760fba1f5c03b07d50fa601d83e887db00ec1f640a1806a028204fc035013d028e01a80a28237011c08d4119808e046208fc047023d0476023811c822f011c08b4109806e0422053c045014d02a602280a8815b011405642198092086210dc0490435085e0248216843f012410f410b806e042a1f8c03b07e107fe01c81fe843b012410e4107806e041a200c04b0801100e025840287ff012c1ff44078096101a202c04b080917a62df85e88f4f235c3d3489391ae224a40ec8d71039098e45482628f2322a43c848479152211a400c8a910011fd645487f48f6322a43d8488d9152227a406c8a910191ef645487bc90c322a443048539152214a3c7c8bf0f1d214645f889c908b22fc42247ff917e1ffa3e9c8bf0fa51f1e45f87c6907f22fc428481b907e206a433c88d10cd191e4598646911f22cc458481591822052432c8c110c921fe460888e906b20d443f484b906a212a443c835114521d641a887490c720d44314857906a215a440c8871141203e443880e9007221c40147f7910e1fda3c6c8c50f19210e46288428fbb23143ee478991861e22403c8c311011fee46187fa8d6b22f435a47a991761ad23d3c8b50d69098e403826280d31ea403447a18f4e01a23cfc7a100d11e563cf8068802b1e5400a47918f2200523c9c79300291e3e3c780148f1b1e3400a51b58cba16fc8da43618e8e0d821b1c74706c50d9e3a383668ea71d043a9475b8e821d6a3acc7410eb115063a285408ba716f42e945d58b7a175295fc053257d121e0298486812f013404b517b809e45ea8fec04d23f949862e39260a53b12cc94e482b8e9220aa1b9c74f06e5483e3a7920ea3c31d2c8f051f38e9647ca8f7c74b23dd45de0279176a31701448c551c58b8a47128c4c03d231146060299180a34719ec8d151df809e477a87bc74d21ed05be3a6816ea2f31d3c8bc515d849e4572118c0510461106e029841a883f014c20f441980a6106220bc053082d1076029841c8eeb1d2c3ba47738e961dca3bbc74b0eed1dc63a587708ef31d2c3bc50eb8e9643aa2a7c74d0a9d0dde3a783768aa71d342a9454b8e9a152a2a8c74d0aa11d8e3a4876283e7172c0f943e18b920f822fec5c70bf904c602781308267013c0994137809e04da09ac04f026902f602680bc822700f4089412f809e04ba2eec5c50bb917ee2e385fa8bf3171c2fc45f78b8e17da108c03f04210fe602083f886df1d3c1b743718e9e0dc21bac74f06e9177e2e285de8ecf1d243b347658e921d923b0c7490ec11d7e3a4875ea58b013496252bb8e824aea959c74125654a5601f9294a3f71d348fd50f5808243d23c4c78900294b4e20d85c907ba1b52968c6d501fe4b32967c4db09ba00ca925c1470076492a966c64f013646c2965d00d259342341e3906ea58f198c2f452c581b2))) (q (ReplayFast.packedGroup 6 0x26fe0258f470be614447a884fd0bea0124797840d087a10e421b914d1eae3d347a08f2d0b1a173c42384ef09d63c347aa9189033e1bbc2dc8a06908f001c02b80590a520fb442388708be717d40248f2f00963d1c8ae8f571a163d444df8083010a04cc01680ed0be608c24dfcd0b1ea2012c7a380491e5e45747ab89bf29ee04ca4dfc5f500963d1c017802d01da106c2f9cf0d00963d1c0248f2f0be61adc37490f50dce53ac7a08f2d09de173c4df4d0b80963d1c0248f2f22ba3d5c2fa8155026603b437490f50e521b9c7868f411e6e45fc49fcf2d0596173c49f45f580923cbc0258f471a1a342ca7981550a2210eca7d8133005e521c2fa841aa9f7013c194832306321cd42f892d2a9e753cc79580491e5e012c7a394fb29de0124797804b1e8e343468594ff005e00b407b823129fa021420d54ff82a20124797804b1e8e34346858133025e53f40dc81f11e7e08c4125824d1e660eec79b54fb80923cbc0258f47009e3434685832506520c8c18c8f3f23061b54a7e8f3707ba138c1dd8f3329f64b4c20f843908ba09d424d54fb809208bc79754f380963d1c6868d0b29f653f4a79804b1e8e0124a778f2ea9fb145428b86d4a9f7012479794fb00963d1c19181f129de08c2a7dc24b049a53e679983c71e6d53d63f387c5020953ce0248f2f00963d1ca7a915d29e653de0a9873aa9eb0ca418c8736a9e704cc8ae802d0e7653c61268230a9df17c42fa8732a313053c8c454ed849609642fd54eb842245fc12a85f8857b0af41b754e981be11baa73c7170e461b52a72c0dd08dd43be0c1856521dd1a363468652a9c7013c02681cea9c306348de94caa9bf115c2b0854ea37b1b4c8de54dd8dee469aa6dc4570a9553660168210a70b1b949c254d78e0a0cba461c5bf118553560a88130a9a70a9437e87a6a9a3054c09a54cf919e223c34051bd8aa6118c8de54cd882a1c3428c54cb831a0dda8b4c5c722d153261cd91a6a98f04b428d54c5a34e19041b054c38e1a17daa60c2b706dd52fe33591eea97b4f64152933ca977185c39c54b9855e1b52a5bc5ff051a1a0aa5ac20f04d152ce0af94b181ba0792a57d0f1234d52b615a810f05e952ae30085d0a9531b1439c54a78e0a0d248ba54a58dba0dfc3aa54a38bc643a2a50c15b0a75527e0c1949d89b24c92a4dc55d29331b6c3a95497a2263262a4ac131075e04caa49c62f24ea021aa48c4c90c361072a47c0f701f21c6639287190da9523616581f8a917054c39887290e3a17e418c94898266521e07c80f70da952162299326a9070ffc3e0c8570f815206115947f8cea0a12a3ec02d036e0544114812ea8f7517c3ca547982aa1444098547781ca0422a3ac64d08dd51ce9aa86308fdb03443f684a8a8e30af41ba546f88460f4c083946da8720fa2a35c2810ca551a62f18218a8cf1fa40eb5465819200d40a1810b0f921ec44538003013d518e2f18219080a518642b8804a8bf1f3c08b545d806a03343ca545b819200d402380e50f4951661748112893b215c3ec4497892e1272a2bc6710ef151563d0880f0525514e11d8049007207a462382190ff61fbc3ca860b03f55146a0f87eea89f212c3da5301888e111404280832601513683e84831e65512e04280810a75512608b9447801e085aa22d439020d510ea1f81e4a8831594996543f8cf20ec43bb543d8c9a11c2a1dc3b103c950e642587cca86f42140cf8f76a86b20dc1e54c478072181c3008c46a867021403e84c8a86318041f5478b811e1e2aa17c25104dd46be32b91aea85b10a43d1488ba256222ca15c6570dba0e043aa5429855e4f5a8cec711025a46748ed54278e1e19d411785f886671bb43b3432b86661b1c1955425828e0394281811aa847261c2bf89b4a84319ec24d47a9912e1ea2a0fc7fb0431507629d84b1082d506e07d86d4a833039408354178f8e202aa0ac1ef0421504e2ce853aa823175c108540fa7fe0412a06c6e70bb9502e27e853aa8130c7418886d48f671fdc3d9538fa71e041aa03c5d907f150160738106a8071f44a00c7c5020d4ffe004809ea7fb039408387c30f9e22a29fdc1fd27f3086c9fbc7fb0fdd1f2e3fb87caa7eb0c0c0f4821aa7e70f548e3861707f14fbe04593eea7e304149cb8118a7df02a49f6d3e70f714fae075816b02321f4c3ef53e98fa24f9e4be809ea7cb02349f1c09f02d61f6c3d5476ba1e244cc3b553e18da21b0c19853df8d521ac487fd1a721fe0d829eec45d0aa544be96793ad0a3204a489753db84a208428d7d1af0ea54f66152833905a14f5e382832ca7ab1b6c2ae8756a7a7036c8a753d18f761f4c08c51f5808247d29e7c453279b15a423853cb81760eca9e4d3c9187e156461a53c98aba156c63c4c6d977a0df463650a9a152164480453c78c66469a9e2d2570ba14f0e2c68e20a78303ac08b53bf811e02a29dec4311cd94eee72d8dd30bc639e29dcc4ed020d4ede3fb87a0a76b0c5409a53b38f42220430953b189aa133461d53af8ad216ca9d6d2cf0a394eae37991cf2366228a9d4c0ff0065471e21b91c6a74f07a40fc53a58dba2c6a9d1c2990d354e8636c91d4a7170adc9c5539f84620a1a9cec15102694e6e339822d0bf94e6608293978f8a1f429cac81505a54e4e152934aa7230904453538f8f621f229c6c2a706f60d8a9c5c39f06ed) (q (ReplayFast.packedGroup 6 0x16fc32e88a4ac9b32b45cc8ca92c97185ca13564991b243f49a05647840a07cab22c8cf11221752a55c6552955590e06a92dcac831afc197563f8cae5292b1ec6690d3555ce0729572ac7710ac1e9847b2ba1506609d9418ab93570c23d95c8ac73054c18a812eac6f125c8e3916f0ce6126ab1ad167261558ce3e688750a5d58c64be9560ac5f02f423b9462ac5b105cadd841aa83703f4a0d55f7811657da974d2e90fad58ae00981faabdb0f4caf6562988f657b2b13c5890a7e160ab12c1e9042d588e2228086ac4310ec043561f811e56dab0ec08d006a034409e80470139586e38e872901e158663f381d6ac2f10e42468416ac2b229cb09c8710a59584642b8068ac1f229c3f581d6ac1b1c8438a9486ac170234b04c0cd247e57cab03c11b2c0b127420156038a56500443656018be208c2a7ad4f503ad57fe22183f8abfb10f420d55fba236084200cc021003210fc4bd45d78dd2175aafcc08b014d57de060809eabeb110429d55f3819a027aaf8c0cd2ac157560a195d4abdf1c24ad855c990be217441f897d2b9257b621283feabd714fc55e55e9827a493408c55e784b6021aaf2c15f2bc703540f255738276500cab955e1849a0d4aaefc0c109024fba9c0c1b12701577604580c10151576e3128698abb3521c09855d78876105aaeac0e52b2d574e0de848eaba3141c1ff431781da070c098430d862e0c3436a55cf84aa456a385c70b0ee957364948925010d572e33b8776ab93003404f542d809650b2ae3c0190042021aae2c1ef0581005e00b801f010d0bae17582db0da9570e212847b0951503e4be940eab8301ec03e830d05b20d4aadfc7030e02106a97ec04b07a64bf2adec2db04210bb608982dd05da1b52addc6730bf150160a19404ab73120405454078886501aadbc47d01511e9601b87a4ab6b0f4c2f18400ab67022c04f448f82aa4e02244c489091e194aad8c6770ef156be229867b092943ce37b839b067243cc8d355ad871e0cca249c4910926194a13dc27b0ca556ae28181188f6702843d993a6ab53039c165810497fb075c5fe85288baf175c8bf55a79006086aad2c031005a0fe40418112ab4701fc03e83f900620842ad0c13d01d6493408b559f81ce051c2769249820e4924294559d81ea45ea89dc07f2275566e11a81e903f9566612d82530bb94ff609d93fcab2f075c8be8106a287037c8a146ed811e029a375c6ed0dd60842acad591077a384aac9c5031a993786ac98de1078e37eaac9c3c3078a3772ac8c3c3077237f2ac7c58f2775563604a91b0ab170d24a825589809e01449f05587816a026aac2d585151a0e5c53c558587320e6c5325583809e03d48d88175025d5606528839914c5556eaad8da91bf60b3468c557f84de557c136557d87261aec890557b909a1002abcc0cd014555de1648145020955d609d957381ca045aab8c6c30da206ec0db8334aadf1ebc0e987a2aab309dc67e5555aaaa39442158e6ca4d755649358db8aadb0b349d3556b8296050c6935569863208c2ab3c7c9020d559601f826eaac70324ab0c08d013d557e2e285cb27b5557606980c51a01556eaad8d1d058e344aaadc2c9059636b2aacc24104763692aabc03b007236baaaac433085e392aaa9c1e91191386e2f18e1aaaa303240688cd6a81f1f14a07554f806e00ec68f554d85d25412aa5ce6d0b3239e2aa4c0530b8e172421c841b04de09b401f825301be542ca978086aa8f19fca2a5545aa8636542c68d90aa8716442c78e64aa831f5408c553f8d264bbaa9ec0e724952f9623d84ff17c953ce03994f2aa770324046809f0f5b1eb40eb5539884a1e7aa82c5c50b965412a9bc48d083154d62e78d8aaa6704f408c55318096011c6a2552f82a654b636186cf0a3954ae2e285cb04aa0842a94cd8b09de3652a93c2a10d3954962e285c907f1548e039807d01be43e2a90c5c50b8e4bbc92e94feaa3f35d42f18d8caa3b39ec73885991b41546e3008e82aa331b0c36883ab065d545e6dc8d2b0596382aa8ac43f07f1544e2e285c71892313c3008c4caa2317142e3807100de18c2a87c1b7065d543670583c71bdd38266d485cf1bfd37b66cc8e09078e37b2a85c161010e542612b950784a609aa513c6c30d76111c51352f98d861aec97c418b8b022a520c3c18b030e46c2a82c2530421540e37085cf05a148b63b48bf5245954066be8d730596343aa7fcda11c1a0f1c6f954fb84b60d4aa7bc5c50b8e020c0408630a9e701f406d90f8a9d7111c349946d81be13229c4c393269f1bac3b35185830205f401949bf8cee43aa49fc6ef269d24ce2be8573177523865dc85771789211e1a982fd2712046a02cc04700b23c4a2fad1850a5117ce88d917e82130554288813280b317d437480491e5e016418c8f370bea012c7a391891e1a04247a890f50dce1c947a0917f127e3d5a084d1891e1a0124797805906323cdc2fa85f309de04247a045f380923cbc49982cb1e5a1b9c8bf41098bea012c87a8f4680b317d40258f4700b243d47a04059a9d63c344df804b1e8e17cc2888f5109fa17d40248f2f09de238402c89330212211c2e6917f1e5a173c1658f570e4e3cda084c04f0b1e16347958f4d02a20374043916304923cdc1658f2c80b313bc003800500ae0164161946d021153ae2fa8d0b8dd24622503c3d507f1) (ReplayFast.packedGroup 6 0x722bb4c2bb00655d9e15c91daadf719ec22e96fa8bf71c3c2fd57658a8219141b257638c8a0d9abb0c67b08ba194abafc16302dd5d761fc8474aeb708bc19657598e1e08bc1985757820213eabaac0d12bd15d4e250846caea30a34136574f8756441aba6c17929bd5d2e1d991fc890b02941fd8484ae931be445c57398ad25cf4b9c57478ad25b6ab5fc2b32d7d5d1633887070bf15d0e0778112ae8346240d3573f871a15a41379565035606b410782030b5e043c9e6847508aa46ec03883f8ae7b0e340f081112e455cee2268540ae7350f413795652e71026600f809904de5ce61049148ae6f083c1355735ad22194ab99c03f04cd5cc633c83ad21d55cbe25f83f8ae5b114c238572b805e063a9b2c6ef26c95ca6101826eae331dfcb8c572781ea58e2b92c2b726f55c8e2b481aeae430e9c8f1571fa22a1b4c1ba42078dde081a7c7c4f11f1d5c663c19719070e1e0c8f183a515c55c760ee8ae290270f2440982d29eff13c47bf571b88a647aab8cc17715c55c5e22083f8ae2b185cb89c7010bf1081e88d82070bb95c461cf94c0a2f30e948bc570f80d2218c254570d865e14c4247570b8dce185c2ee4813902620e2b84c15b02255c1e029841300655c163268552ae0718046564893912622aab80c285050619ec96e56ff82aa04c2b7ec22f28fd4e0e3879382adf75af42a54099813211c2b7cc4cf0a815bde027804d03995bd61ef84e2ade715ec6394c6f991631bc2bd8c1ea3fb0a148fe828aade3014491356ef88ea11c402091baaddb1d1426788b6a37b46f41bb51078176072a103c207220d5bae0bb938aadd30adc1d08376a3d719ec8f556e787365372b72c15302615b8eb718399072e2d92b71cbb707362ce2b70c675050a52dc2fc56df8162125ab6ec0ed02615b6e0ee81aaadb319bc14c869904d217fc0fa96d0adaf1bdc8789133234e19048ca56d5845207cab69d28b118e44cc87886d90cb24c241b286ad0c82469ab68c6590db2174ab67c4570a9d46fe36982b5237e154ab66c5632d915b2e1e5830706121bf4af456c9ad864614b63d1150a9e1384b62c46300655b0e26f84610a955b0622b8472ad7f080c0f956bd8d9e194ab5dc1d10b655ae60bb9362a29313148a456b7ad6e1b4c2a556b78a9e152c35e84df05e6080c8c247778efe1dda8ffc675284e08bc2ff91fead6b0df43aa88c722660e6437b91950c824c42b46c8c70c825a32b59c4d911795ac687694272d5f10f420b53cf89624f3ab56c4d924d14f6e13793db04d95aae0bc8552a6234c448d34c478f221f840b546098c12311aa49c62d292545062e39140ad231944b4853218cae4c829c2c6572709598e0a19662a9231114a4855c9819a5722b1ac4372c69580e0a39602a5fb108c97e47b3846a1eca176c15905d9565e0a19596a83b10e4a0e54638852518aa45c5c729154b4e02992d2a24b0e3489255e981d657a2b54c58b2ba924ce09e81d691c324cc470545b827a516a9efc63d27bd537632f94dcacf3109cb3c5667886a599a4bdc04f12f556a60a295a8ac3f031cb0f56a78196027aadbc0c72b6d56e606395b8ab6b10bcada55ab828256aab52c0c72b6555b611a956cab2b0cdcaca56a38286041ab50c0c127dd51a611d9468a91b08fca46569f870a44929f9c44327e55a060aa9680acd30954b3445ed887a17b2199c3910665504612a9410ad3b116404d55bd84a656f218bc14f062d58061279600ad371c249b353a7846a4e9aa2cc15928b150a61a4942891871994461539b8e1e4e6a9dac153276922fe37988be915304ec45448a38de6228ab4cc783260d01660228058940f10dc50349bf875e26fab4bc4412a49515e3839456a6671bbc999530b886e4c2a243c439090d460621b9180ad2719ec05d828aad23506c04c818ead130e8ca605321a6425372b2fc2b52cbd4e268dd91c902f60dd29c2d31129b9176e2ed8c410caa195c61e8c43232f15b49c445dbad122ebc1c38633137626e49c28c430cb25a4461e8b0f0bb6479c1c08c45051a43cc5af919715495a264dd89b92d262c3c1bd82a725720e4c6218659187a5a242edc77d0bb549260a39248ad2b17148af52b9853209b22edc66b0dfe189437395db0bb61cd495c82a125315a4eb488c432b5a5a442b68c42ad230e3432c912518795a26b448c448ecb0e4c3b251f38dfe47cab47c1db03b2021ab46d13306c1189e31392f4ad17115c2b2854ea6df0e3c9b75689873243fc37b86f32d0f2d7cb42c859187d4e163c09384906720cc1b350ff8c6618ec87f56838e1e17f290ec25724395a062898132acff17741fc567d8862034c3ca567b837a4b72b3cc4ff08f60ffab3bc70d0bf559d602381410f4559ce11d85cf2ce307a40fd566f8e0217daa27c06700be028ca2783eaacdb0ffc00680a8acd714c428d56698bb208429dcc0e7028e4ee2b33c14d0a5d599601d88450f46001c1f4549180f614d4a48566389e2565ab30c7030a41450e12c91428bdb17b42458418acbf0acc01951678cda459a4bdc15112f547ce3be91f2a6471d3c99143338ada0cca8b6d33722da59760bf817b2361596e8d68684a60f1b9498356598d7a1b1439b48b58a361c0c45a8518acaf17242e386cf0d861464b2ac4390831594e55d8a9f0af62b1ab28c0c30f7602aab27c7b70f9e02a40048116914b)))) (q (q (ReplayFast.packedGroup 6 0x280499e53438efe24a499ed26d2f1d423e9e78569090a1dfc048837d0db6195c3aa88cd102a234c3cd88c714f20e5c899835507665dd404c933d05521d04b2985310e06430c5638a63099e0ce49ec934b211e0b4c0fa8add0e5a13bc33a85f72e16281c85c533d8db6156c59197bf23334f648b4c3c904c707d40f5c28d04d502660b1973e81230244ba691690efe2a32048d1690efe2f3c24286db0cae156c3a991690efe46641ca8a8d03ba231c43b809902c60244bb58bc30af6441c5d440998ab65ef2048c4850db6195c2ad8753118e21dc4668815119e133c8b49199072a1dfc3a08b47151a0774bdb8163220e2ea4330844d01324d0cbe085bd15fa191c152833927b202440f5826305a61f8499e57c1930a260cbc757b78ab65cecb8d8ba8a2d345a48cc57b18e0a1ba41a48738ae1b1c14397970caf5f173c1f55169872a15348b457ab8866583a8b4c77f22d15be62ad96f8a2d30e5424286570db60e1c9b08373241e53040b18ac70ab6133c3a988cf118e225c44788770a825cec225863f22d20e04bdb84a10b4616bc34283bf20155e9e2ff94a98d7a52a2bd2c4330f455e8e35e8550a33312143bf86db23325e945e797a32f555e96b8f97a50efe4664bd757a5ae3e466424286db0cae5ec43a988d30f361dfc5bf97a52f4d5efe5bf833916455ed60c696e8a3331dfcbda9199090a1b6c32b97b10ea6231c43b97bd02c64f3c5d4857b151a2f0c0ee9770af7b5cec9e78ba8af7710cc25457b5af5a4662b8dc4b12e354d7e1d291e2a2d31d3c5788b090cf612c48b491a1092a2cc459783fb0c021bec2f35199890a1b6c32b97b10ea6234c3cd877f2f7646644c18985168e02641e483392f1e2bf204cc98513060de41c0809915f94666bdd84850db6195cbd8875311a61e6c9af83c9079a05249af84850db6195c3a988c710ee1dfc2c2838723320ce42b493cf16b23bc4a9d973aa6bf12143bf83812333133c36d86570ea6231c43b88cf111e479c9af81630a825ed431f9198a6bf0dcc9b1933704f2252c4a791c926bd5ed626797b4af77121436d86572f621d4c46688150efe0a34bd991e7168e5d441c6826b15fa07d49ec57b983ea09aabdbc4cf02c65ed62a0844b27995ece1bc9750a68720545a3934317ba4f64152934b03ea5c2c5ef53439306261457e934317b91e2e06384a90f16216abd8c4850efe1b6c2ad97ab2f5e5e8ebd1839f0a995ebe5e797ad856e0e7c9bd57abaf565c7cbd157ab8cae2f3c5bf97a50eaa234c3cd97a6af532c8c1c29179158d5e9e4fe8a01070e479c04c828d16460ce41e457a593fa28041bc838101322c8abd1c983130a1e9abd0c7ff04355e7e43b86570e82156cb9d844d06ba2292bcec6fd22155e6e19c82d2af33014402985fc900320043ea579782f22a22b9dc4cf2e755e560679454ae3f0e1cb8f579183064d8a4cdc99b09515e2e0f68330af0719e43bc57578ac6060c0b7571f8ac65c760c1971eae3302a4601cc0303ad5aee3f281d6ac9b4e6408b54f581ce04129c1c0e7028653d28bed17d03ad4cf60738168a55300dc01d84faa01f15a49e684730b5e0f8cbab81a690770fac27b482989425aea242c7850efe1e0c5268a4b090a32443d3c4570e9a15a4b608471097e49a4b6496c307f21b4c102969504d609d40f94485890a133cb8c877f2f061e0cbc88b3506f60a9c371978b0ad21d1c9e78c250cc21e9c417882d2266223c41b8ae3107607741ca839710522e6241dcc250cc20f241e6833903a22e641d58829902631d4ba48cad2c9a19548ff47a78f064f3c61285690f4e0e541cb8ae317320774409881d8af631d2409c531025a22f42d9966b0da6136c25f938308311e9e59a837b054e15a45268a4b271a058c3d38ae3020246240ee8813066e0ce45cc870507560cbc19581c50d9a1b4415c82bb237651aa242c4cf2e321dfcbc187832f222cd41bd82a70dc65e2c2b4828d05224f3c612826b0cc211340fa8485105a20c440a887b27b20b5c1688b9902020eec1e387a70a822b8c276857b03ba0eac807853118e91e9e0b1971d034d1216612828d06f60a9c2b487472f2a190c2428b99103a4e341ca83bb2dfa2b8c1688cad03ba20443d386f918ea14c409685b3097e4aa240ec2a70e8e058c57181dd0756069cb7e976b020232b463a82d70df24cf2242c44d06f60a9c3a38585072e0ce4bba93d9297a205c40888150de21bf437d8ae31052207441d8c75195a0774b6585310cea084c2d985fd050e12842425795851a0dec1538747232a0d841b38ae317320e541dd816303ba5dacb7e82d118ea32b440885bf0df21e9a449c8c311261a0abc9c6610d055e463bf8783149a292cbc7c38d013146e625f96c307f10266b9e86e90ad25cfc136826f01320a5414b82032292021c238847507e6194432791b92376597c36a871729595e361469776ae9316fcba4578b8f0632babc4c8030f255e1e15c96d4a4f311742a74867805e00c493c481990ce20629a1c38d26855e1623184612cbe00cc10182f2a6d71ba49b55343927e083ca5a872d0c5218ac14b934305e15e0e3c18be2af030eac9c1577f88e211d41358455280d5df608084f8aef70eac8cf46ef8dde189abbcc0af01c15dde1c6826caeeb0e5c9a057738f221f52bb8c3ab2ed55dbe26c86d4aedb57a41e5576b825a) (q (ReplayFast.packedGroup 6 0x2aabf4cad1157a15fc54a57e78afe2e82bf2d0b1214613bc7c557e388865492bf0c66f0ca55f7e21e851aafbb1af429057db8a3a146c26d8418afb340cc84b83c721095af636596bcafaf068471c57d58e9619e48af57d389820fe2a65c3a929955f460fa826eaf9f0e3495c57cb82f25a2a909c4570aca484abe4c2b1070a5daabe3c4b32f87114c23757bf89665cb2bd3c38d056245b41378203271143ae1d790eaac9b039409d964caf3f0ec4ad8578f87165c42bb9c15f03c95dae1d3836eae830abc088834705e95cbe33885f6ae1b5dcc08c523d8f1a04ec91e56f3ad962b32b74c041007e177ab6dc1d103495b565dd96cb8e12585633c83b10ef102463c28090a953130c8db5349840a5b529a1c8cd10ca13da99ec74d0306484a8dfc159022546de22b93cca36b04ac26e80fea27f0eac563510787565bf2847c757201f206c4694c6f8d961b3c8b343a18d860adc1d096e903124a4c0c291b090771f1c42f481382ee4d223d3c0cf048a583a04cc28d0d3502463bf809101325d3457045eb88e25cbc23945b386fa1d041cb82a90dfa18dc89f8754890b0aac228c64f0da9113e15486db211d0d6621a961481330244242877f0db6323c2ad809916660e043ab88cd11a61e6c1ac8be115c25c6c2b481dd089e0eac61188132de5113e40a8b9706cb0ce49ec839722d10d6624286db0efe0244647855b01322ccc1c08757118e21dc4668359056e15a4b88839f2716058c0bb81932e765c34611835f896216ca1acc815172e4f640fa91b6813302443bf8485191e02641a482af06b22f84570835f072a467c639857b2e36308a1afc6db0ab60df43ab88c715c207748998877099e5d940b183ab2ed6441c1adcc730af6308a1acc099070a5c4204cc0910efe1214647855b0db62e5c1ac8be106fa1d5c463913301325dd21acc77f01220ac48c88ae0855b0eac8ff42ab856646fa048c7a72e9a1e9c0ee84850db6195c048837d0eaa231c89988cf111e23343bf835f06ca0e541ac86450c7e0aac1568b23054e0d9c0b1976b18ba20a48ff8c8a855b0aac1ac844b0c8a02443d384850db6195c1be8755118e44cc46688650efe156c267844d055a058c80742ad86ce0a9cb8d8b0885570d640488365072a0d7c3d381dd090a1b6c32b837d0eaa231c89988cd10ca233c44b877f055e0d248cf8451089a0aac0b1835b220e4d0c4148bfe8557133c322837d06ce1ab415582ad089d11461af877f2679113ea1482130c7e1b6c2ad844d089e1144954822f18de17ac2f491b5009610a42ff87892f622104291883a98df5c6c60f435981220d941ca835f0f4e077424286db0cae0df43aa88c710ee233c44788cd0efe31bc320835d06b25be48ff8569279e322c40997c298df02441b2839506be1e9c0ee84850db6195c1be8755118e44cc43b877f0e822294b6594a902c65dac8838c6f0392072ca1390ed2d6204840578623003a456aa54c3670d660a9ca5456cb83ba0abc1a49429233e447c2ad84cf0a82058c117910718dd447e1178c8a86cb121436d865701220df43aa88c722662334432877f2d961914225836106ca1acc15381632db6447c59156db890a195c048837d0db61d543d396cb118e44cc322836105460d7c382926d07564a4cbc756cb86be1e9c0ee84850cae02441be877f2d965b6c0b183ab0ad25d040e456db8db60df43aa88c7226621dc984938d0d6652a6a548b22ad971b6c32b8755118e21dcbe4933ca953156c2a053438756441ca14822f183d191e2b4838d2db50d7e3d381dd090a1b6c32b809106fa1d5446388cf0efe0d7c1cb8b7f0c8e1134be34647872e2dfc267855b12ce0e5489988770cae1d042a0816306ba5c6c0e481cb114a191c5ac80b5172a16f42bd8675171e2dccb8593132e2a04a40f6970686bf121436d865701220df43aa88c722662334432877f06be1914225836106ca4654359816316fe447e2ad900e86bf0244242837d0db6195c3aa88c722665e7c3d381dd119a2054467877f0c8e1904be5934302c60d7c88f8b232f7e5f3a88fc4850ab6133ca54848501220df436d877f0cae1d5446391332686058c3d381dd119a20542b481a70202462416b911f2f7152a6242809106fa1b6c88586f10efe195c3aa88c722664d0c0b187a703ba234c3cd88cd10422194467888f0e82161457894a9269615a4298900f166216cc0d3864d09424624b6586812f4e1472be7c56905a65f3608081a6af971dfcbe58a0113fa5e3abe5c48501221b6c32b837d0eaa231c43b97c98ab6133c04c8540ad970cdc39683c90bf20a4410996ca8c8f0df432b8741232a191c33097c7ae362d62be2c6730bed5f0e4148c5caf830e349724929acbe1b52414c6db0e825ef23d3c8290efe24a449287a6af7b1334ba457b7ad865ac2bcfc6430d620d82bcec5ff2f6152a636d8af1162e0aa48475343aeea4e34578508f899a5e72414c4850efe423c04888290db6195c1be8755118e2b1c1ca88cf111e4f3c54f86612f3e47fc56e48298efe2b1c2b493cf090a1b6c32b809106fa1d54463887722661dfc9a18a63054e0d84320855b099e5d940b188cd211e234c3cd8815119e223cb29853129520a341e688290d0952a6298870504d607d416882d7066e04040d385af08ea5dfca1394a923021462b9fc7890f554d0e9a1908ea67b) (ReplayFast.packedGroup 6 0x60be181821aa6a303b49a8562180a65882905c55d24154ce687b864d2671428626c982e9f1342847c484ef215d5dc60b19770a843114ca10535d91824d7487b8463304946ce8e791b3117d63fe40a93deb1fb10e420d519b8df2466a494c6e90e9a193c2318928b1f7067c17c44518e9a11442a944858dd21d3426c8709090a43dac7cc4cd0dea190a98ac22d2d05470e26793148f3b117c05b849e8d6304b4bc046af8b7a19648e1928a8d531e741b346a38d5e1a8c35486b122155ad636c96b4a9bb0e74a6e58f78cae1d521edc5fd0bf20f6cb57576f87ea11ca8cdc66523354e8632c93a08d571d34bb746a58d661aac352837d307b0e64b46d0ff307a5a343aa58f58dd200fc01e82f6a4472fd4911514188a6450284fca810ade29fa7c3cf8709e2427ac79c56f0aea2d32c3fc45330fd63c61c18268b1df0e341335705ae0a1de2c76cc292d962a92c75c43d083163a61f1846eb1cf19649e298dab1cb130c22b856108d9638e1be8bb6b1c3158c91a56438366590ac6fc0910ee163763398415309e06f424f48c1ad66464c21d88c0b1b7156c98f58d986fa0e6493e58d786fa0e6498858d58af22e7ac69c379257163460b19362b19f0e6c8e7870aa737613c20a931b273604ac8eb58cd8306154ac65ca072f8d631e26698c6b19305e4992539981ca04ec9cc58c78a4a13dab69c3992da56316154934ab1871804c3958bfb17e1de2c60c6f72ff562fe0bc9704b17b195ca4d575b8d7e1adcbad48798ab621e2c5cd7392f4d02662508098a4bf15a492f58b787320df48d3918d27a9579e373866b0dfe2f7aaedc565220946e633b8494950f15848db981b224a46e2385c70b150d4ade21d841aa4131c0c39c4bdf8c4a576c95b92f70d2e482439a4bd3888e579a5dec45d30ed2e8e3bd92d68e172e8c5de870b17a62f242bb8bdeb1630f8cc0d4bc987622ece37f97828e172f245d98bc9287e2f7a1d7c3af0e152f265d18bbd2e9a15f45e44ba397465b2c5ef857f29b62f225d1cba3316244445e458b3854a1b8c45b58b1b16662c42b98bd2a98f04b4388867b01760eac0e698b73172088cc5d94c70a3a102c369828911420cbac5dc15f010e10ec2228496b1730eacb4958b7817619ec06d8288b16b1bdca6458b3ae362e8a5d9c091176562c6b658bdeb15f1bfc3bc5553846a554aa24c7d30ffe5122c56c049114d62ae09a812f0e06521ac54c1d717ee55d2c53c4410082013406b921cb14b1ca428686d4b147420c7bb84ef20ed62861c3935eb13f0efc848589d8b7e52f29afc17726bd47268ee86d12392623a273c661235d03a607484e72b2d626e2dc819f0b616266b689257263d625e91f9562b1230df4c48589585325cdac49c4d50b65624687e8797232a18ec3aa5451846a5142c47c74f2fc15ebe21797aeaec31d34bb0515f8e9a457a9aec74d26b962363848774ab7b07bcade588ba2b6021cc44c04d092d51ee024947a908f0504423562f847658bac43c1430f495cbe383972ea4bf130c2388475287a1154aff925eb10b19bc92f588389861a72c40c70930f561fe2598494b0fb128423846358c6a5292c3dc77122c21dd2c3cc4eb1f2961de05d9138b0eb19842528680b0e71974340479391021e4ac38c13b27e161be0bc81c6a7e303949f8586d8a3610e4bed520186fa48043ab584f8e1a613ac35c299050d61a661b85731881619e64f85731919619641093deb0c70dec16852298cde48a2c30c4a50d09617e32f8680b0bb1d342e3867522bd616e43a8804a96f24fca5b94b4b0b31934239570d82825c32c2bc4350f45615633782990509614e33d8284b0a319bc143545183d251440fe584f882a1482bfdc2a9073a5feac26c70d0cea17e2c25c2e9035d103620685f6b093158cc0a584794f64ddc54341cb82ea02d40e5584582e604a40e4584382ea06aac20c45908e160fe0a78132a9b71364a6d583da1fe4c4231ec4cf0c794d762e3935cb06f19d4a6154af804260da31ec55b0c794f1e0898081042118f69e386350c7a52bc3a953858cbe4e12c1dc6570ea560e6a1e8473087e1322c1bc06d022560d612b9172b067103c1f05395a72a23329aec4d926b960c60a98132a643197c990582f82f21c3420a94cd2b3a14829e3c741116e22e446c88cd278d5f1638797c4b05b0a9c16b582b84f644e2909c66f0e9a484ac14c0bb0399609e88281952201536e2b294dab04b1b4cbb484610aa5608e466886509f14f1e9e38752ad8b5b0cb62854aa98b43c489994c4b04306042318552b03f08a48fe53318afa2aca43cc8790f2e4cc4b7c581d88ae48d2c0dc5652d814d1615393452949606606a80bcaed30ae4bb4581786fa2b3ac0ac17902dd604e06181d6b023118423195650065603e38486d485bf0b7c36a580d8a96066c2a952bf8a4210ec95f580b83064402c04c4152271601e01f803d05f160162b39104adbb053cb6e580383260732c00c61526ed44c61d59130afdf5fbc57b838117ad5ffe7d090e709de4342bfec66d09661a6a321c7430c855fee87f96b4aff3114c25991eaa4c31c3c93057f783065a2a0c5c18b15655fd632f8657262152bea5788c6afe70eac8ba57f18e9a19bc8af57edafda2a0a9efc82d27bd190e32186b5117248149efc8db2989190e32193deafdf0df41bd8b28afdb0e6456857eb8f6e))) (q (ReplayFast.packedGroup 6 0x32943038349165e28b4514958b1b760904291957d195250ac36e88cd10ca239494c853318d2544c26688290aba0b1427c48e58b8a28ac05f94f31b42074c89e8ce09127562c6dd85cf2d2e394a273c6c30da21aecc9994f7112665042738737324e1124196833111ca54846d4c1b903c923962e385c90d861aec39b85312bfa11244728da90b4254826d4c6490c9e1b3ca7f81b90a961254b2948e58d861aec39b84490b565482273d9333282224c2e385c529ee07dc3959137328a16142d185a711ca37ac6ee8d791bd2053404880d1086214bc43884e70c6208cc12a824f1b4e36fc01c98ac89cf168c3c185ff0c92193c21e849509cd23962d385a30b0a0bf46d49501019e024414783c71bc2381c70188e5086254ac1778d1928ca3322a80c5851b2235f46ca8431048605341a1882710ea02442974da98b4e168c2c282c32a560244148828f11ca0f1ca8081a30782360a472cda91c0e35f47018039029610c42978871114e012c02488e51c023704127915ab28b55f43c359438d861b3c36886c90d7606e40da92d0a26f55f489b59418b8a171cba9c07f00fa18c289bc787182a07dc89b865d0f0e1714c99889303ee024462486570bfe193c36c994110fe5b442e881f507c609a41bc98f7119e223cba98680b283233494598eb86f209b289bc7870b8e02446264c158122314244ac5c70b9263aa449c5c70b8a64cc2ff81f70c92193c146925d2242111c21e8443093255f423684e78d9e17142e38555226e139c6528ca91836305463486571125139e44a8cad183e1b6427348958caa197434188af115a22543cb931f184a230c63a593f81223122c9ed18523f5543e0af80d50d861b440f281bb2a1d290e52181e4b27754346ce59398cfe37cac8fc6c30c92193c36786d10d92171c35d991eb2671b0c324864f0d9e1b4436485c70d7655f4c8fc7350e72647c3c385370b3e16a4969854b092a0244c96cc2f17e215ec61d591f8d861aecc4bc7350e7214c43c35519812a647a890c6c30da209dc139832c99bb03b49664cab9bc2360c6be83c11af1290e32483ab2a3206dc14441f7948a07dc5f08a490c92193c368916c83ef1b0c36886bb03ee290c52399270e6e0cb419884492a4206e4570482dae9220b2521d57d1485291e36186bb0e69290e3c386058122313a301d1210f0d07de0fb8349166507de16181f72a0a09ba0fbd92f0692562c1a6957d0b8a329c2e38cab03ee180c3028b33054e095c19b992d148629245238a450c9e1b3c657989719ba064c4508551191e64ccc9b8db79b6e173c72759378c9e64d621f847099bb17146538659054e1b8419b8a431492291c522864f0b961724c9a8163032e4614647993319ba1d6c6948d990192231c0a191330f460d9c3d78261013d64ce5248a45326564d62e28ca70cb21b845248a450c9e1b3c0d385510202323c9ca99338ab232848a493ccb12f19642ff86e10aaa06840cd875b272a233440a95031cfe5a5cc9192bc9cff362c6698d630192050cc4b41f79666095c5248a450c9e0a5c043842103ee111c221846e83ef171465386e1054e0cdcc96957d195e1964523864f19be36e40fb8e7f1b3a64cc69582d30346205c44885d107c611ca73fc64f0d9e06840c98e7f0aa2323c2ac8ae103ba3282c99c143019244f2c98c0092d4564beac5826ab25b0df4abe8caeb2571cdc224925cab1b03d4ac659298a221252c93c6c30b8a171c35d824f0e6e64962248630b2471e1cc90c0912a25378e6fe8de3078e361ac8fc64904460a1ac8ec0910f0d5a0e33984152d05187622284c8881b1874206521f888a487ac8dd0330b22438ac8cd03321ce166487145978b2e16548705395a72a1d6ac8bc37d0eb164561738352a22f5da488b47718dfe1dfc3b859138c5a18bc04349858d6e1af4c814977809a014c4c28977322225b447a991312e615ecba68974b22726142988976b22312c424b590f9e9a120c86b566180a6013cb30498580a6013c4c28975321e598626c9660b21f1614c84590d8e121364c81498580a601342b98571130a25b4c85c67708a6127ac84c07100da14ea8fbc66d00a6013422991f692e325dc2ae8970b20f19c43839798b20b10ec2228494ad8f47acc7e9876a26b5b0c89a96c6b017186cb375797a01e0b5aae7c03f2b9d5d5e21d81090a2200bc20b5339a67215dc2be8c7aa67331842b98c58a2231bdc1cd92708a9b444499c854d2f2e5d5cc055903809e014c29049a393462684019580b95c22b342bc980b15355e5e99c854d15c25e5cc66cab70aee2b32bcbc54d267244440c18ae129962adc2c08a9a941f15844eec4b108e9153688893390a9a0e94c81454da2220634bcb94e329c2283c4ee9101134215e42a64a0f831a538ca7085770a9b15345075797874a4442970d2e10151444699c8be12f2e2f542bb8579177e2a248888ba4af2f158c99c8be12f2e2e942c08a8930922efabcbd79724f15c1638882b90da94ce699c83b12e0962fe0bc90f6ae0b2a241d39338a997158c93c5339a9965c14c5f8183267162fec5f98cd0a9a2b32c66c575156d62fe54d95b108ba1b14c6657059512532ea6586ff317d532ea6587690d8a13643ba95b1177e2ed45d2857501222f52a65c18d29961b1c3699704b2072f845708a49148a5382b8cc08b2e3164061e283bf2139) (q (ReplayFast.packedGroup 6 0x68c3c3872f0b0a64847288e791ada54f46955137831255f43c3864f0b8a17242f54e7baa52343a653ce831ca6173c6dd41898312171c0fb85cb04ae08c425e864f0b8a17247418e531b7637642e78ca50bc6398456b92f92a5e47ac20c4a29aa6a36720c4c4bd03ee1b0c32485c50b8e17247418e531b7637cc2e78a29194e329433f92bd1ce2058498090fb22c6376414385e32a6e39820c2c185031246c2722ce251c2e13bc68e44bd84b612f4a7b85c50b8e4bbc2239511328237ae8fa83a0943344dc6f549838da24a5a444c397130512f614c872d097a1924c4144bd8e5a171c0fb85cb04b608c425e8a171436222450c991306a254ac9394a198c920a7414380d90d39222612d81f729ee0d4c16184bd0b8e3274650865d0b8a4bbc2238421143665048fa8e45192e286450a872d0e62172c11885ff0c9255f46518e7b1bb239c4444828d01a60a1ca938da102960f14aa98e35113a36ea444c6d9111246ba722c1f7097a2e1c396825b2a1e020c1a993611c8a2f62a87c5c703ee172c12d82310b8a615497748958b8a171ca8744bd8e5a1cc42e381f70b96096c11886490b8a12f4142828b01ae22548a7951d2a1f111ca9f48958c920a2c14286c30d9e1b4435d9693112a53aca8e81b308a2146491144bd8c92171c0fb85cb04b608c425e950f0d260a1c06c95270e5a1cc473d858f1b41549e0dd914eaa1f12f439687310d86193c36786d10d765474a87815d241a47ac0da95272b1112f639687310b8e07dc361864f0d9e1b442e286bb2a224bbcca08079260254748a791eb097a06d4ac4c451244512f639687310b8a171ca93951d088e54b497781530d26644c25e9656aa4f1b0c36781b90a3939161cb8e4483ef55f40fb5523878a385aa90c97d26d1547e1bd8be2aa330e041be8afcaa1f192434d872d0d3945b6324864f0da22bf44a7916c8743193c23741f783ee0e84ac59272aa1b0b941364d5d9ab635741e38d52874307dc14c83a0a79b067c23843a1874209aa91dcceb19e60f0c67b43a183ee1b0c35d83a10e6e1ce434897772a550e861d0803f2b1207dc36186490d7648ec39a869b0f0a557c132950ea47700fcac486c30c921aec316862f0e56549c34e808725464f821d0c1f714860e842d5952094871b0c35d87390d1e1cda1d0c1f7074248ec36186bb14861cd434a950ca4773674521c6930d1e53fa1d0c1f70d86193c36785c70d7617fc91d97030e721cd429187850742651c250869514865464a8f8c9d2a4235f46bc83c1251623443cc859b0aaa152c9e65521807e1114ac486c30da203740af8087049257f4196551f83ee1aec2ff86c30e721cd43c29519007e5624c9984450d861b442e285cb042245fca918081065a0cc4ca58da92a3d546636185ff0d761ce422281f70e6a1a5436885c50b96653c108917f0662652c36186d106620cb401f95890b8e36fca8c952115b9653e36185ff0d7607dc39a86950da2653cca9c38d05e936feca883c71bce178c6df59519b82178c70055198d861b4419895890b961724a8c80f50065653e0e882ef1955290e0fb86c30d7617fcb818735328e1a543c28739329e03740af8a42b29f07dc36186bb0bfe5c0c39a99470d2a0e8439c96971c1254d41e3994d9b4e173c6f2594b8b8e1724288841ab293036c6d44da59b4a173c6e559478c9217fc9d181f69113193c2aa846c874307dc36186bb0bfe5c0c39c8649074211149d143a1ae0617140fb86c30d7617fc39c864907421a6c9f08155053e0a8491243a1a4765c0cac485c503ee1b0c35d85ff0e6a1e1464b94f314521ce429184a10d2a64bc1d08bdd06fa651c444859ab28f171464b864f0d9e3784c068c850ae212cc60d54f38b8a28a4a79488991121e5c9ea8c48b25f171456b5703ae0664bac9ec43f2a4954be2e28a2d1452037c12b86c30da21b242e386bb0872489490e952f25a5546e2e28a2d1452192432786d106fa45b45ee527fa4fe4a2a94bd65d06e948ee2ff81f70d86192435d8a4d1496546c34b8699252e1cd451380df2475546e0fb85ff149629343c2951b166a64ce1c6950eb24f0e3459a53e18d861b44197827127c154d6a9a8d72aa1f5ec41a482990da21aec17a8cab2a1e52b4c56c19125995c0e14c81f6abfb36a4198551b8b8a0b0c0fb87850d7617fc36186d10b96546c39c95fd042245fc0428081066214ec0968ae2abfb49cc0fb5521824e070c966551b83ee0b0ca829272aa035c0c65442c58b8a171c16254f38aaa15642738c84a8e7193c23953cd993a156464548e584aa573c224947289cf172c2e4993c858b2cbc3008b3083ef17142e384e7058a07dc97784471127193c9e641f789ce562c1a482c503ee1b0c35d94f311261ccc3c180910caa171ca898c5116263134a15865d11c9224e39788931d0553ce1a586c30c92193c36886c90b8a171c35d8a29145a32946248091257a14dc298892b25a631a473083fd183612ec0598498a8cb0a9c1bf82d0858b651416251379a2e13bc6f24e0780f201c436186cf0da21b2435d819f032a4b42162c4e70b8a171c16292ef0e62111c7038e7b0b1a39c2703c4e70b8e1714162958b069217fc0fb8c97193a2cac32a865d2afa328ca1588e5919e223c303c1eb0d050b160fb85c50b8e0b1464b951b19390b162738e83257a07dc2e385c51126) (ReplayFast.packedGroup 6 0x32b46548e09229a54a4ca8480b885e091419c82a5312220e41e580cf0526202c4288dad0c2537166288c491b5b4a2c80795029ac30d540c481f714760ce46fe83b303ba53fc66ec785324128ee16184fb86720624705952b04d512f62e385cb049e08c20c2ca3b1c2606246fd84bd19ba06149408982830b07dc0c481851bf612f44a58982830b1b441ba8dfb097a171c35d98f505e60bd40c2914d09f533766e48e1b1a7e06246fd84bd03ee0ecc0df81b9038635846558d832476023c13880c31b8a029c3dd87f319ba557c9d38dac99bb1b4435d98f519ba0bd270dc1891bf607dc2e385cb0606371480c82309b93062419c8dfa897b013c02884bc947706242e28a3b1b9200840369295129e044caad4dc9947655f46e48a4b166a0dec4c18be29b930e048b64db78cba1a0a6a0c5690f0d34de69b8d4d0bc6351251dc1f70b8e1aec0c486d105e6453432485c5147601c402682872afa0a6492e991e947728ec0c486d131ea1aeca5691b103ee171c179914d05ea193c966826d2b0e09dc9a88dfd1b920c0c6a04a3b83121b44c7a86bb05ea03bc8d881f70b8e0bcc8a6809503ee1924b2e817507660a2a27dd351097b34fc1818dc4831312f40c484fb0d861aecb4b873289f713ec25e81890d861b3c2e296972a4a281c21f8785324239e472f8e6d1476146427f847b17fd28ee324864f09292316041808506a513ee27d81f7118a020c042833306a513ee25e81f72a7a171c27d8cad0312231421b96972776328c36186cf18a2149428c8c74946f391472b4a159c363632462d525031113ee0c49697097a4af40c485c5140e13ea293c527086a10cc7324527a77a39e227dc787097a13ec462828d04ae1a542938a151b6e396a50ac429084e39e2293c5c70b8a329436c8659193a1e1c33e81f72a7a12f4293926b03120f8c19b864f08e2155498f88cf11a622443cd85d10c22221c50a8a3706f209ba51bc5c70b8a32940fb8b9524fe0e541cb93610e15285651d8a37066e0d4c5988139070201a40ea83ce918b062425e8649327a1a6a27dc18903ee54f425e93bb1b6e13ec462993d1c892316327987c89f7192425e8787031211ac34d825703ee54f433e8e452a4a020c1a985650aaa109c025852724d60f8c36885c50d7613ec70d81a131f513ee2cc88c501a2285427d4e459cda178c6e74e1b9aea178c6ce4db78f0e19f46db81890082549421f8e571c3615940c49525087e395c2e280411b6e386c66a80cd0aaa149c6d8803903ee54f46e68049097a397c21a926b07c6163462284fb8db6325c63f84af263e133c42f88cd0f4621940a384fa9c3739742c984e71b73491c6224db783123696038952499673914741452783125a5c29391dc9127020ca924527831254940c4843f1126094cabe950505ca07d40c483e3097a19243c383510a4e32cc6948a4d226e10fc9d14d298cb21b64b22931e9967193c2aa99352a49149e2e282532afa5414172818903ee54f425e85c7145a329465491372a3610dc70d8e2e83134be40c482e52a09062697c8379031212f419b81f70c9217146d28a2d171e149c08082e72a122cbc12b82a50d321e043c28ca9192e53cc36e908f05a5149ea89872f2a2607dc2e28da5171e171c6528a2b2a7a12f4935955725f20de46dc81890cfa31240488c971cfe54042938cb31a4e13d427884e91cea1d7465493d50c26233444d934b0fe20a946db452789de13ac2938d29276607540d08d0eaa0339fc68f8e4d09da051c72793b303aa06846c54e7f885e10d47264db79b6e5404acd8dd309de34526dbcdaf2b36372a6d2d5131b7207dca9e8da525f236dca84952f2a3a178c21481890cfa39faa84c159322939fe2e381f72a7a369425e926b189a1cbc3089509113236bc3fd81e9043136deac48db903ee54f46d2952f2a3a178c2e384bd0312192412b8699189a024464e8429009249acaab92f90f021cbc65695090aba347c6db819b034239faac4d2f92a7f193c0d18472aa7b171c2e594f0aa5f0624a94c64f0b8e1724237843909661062a8ece490b9e36c2a89d2f9097a0624324869904ca1a5c06f825703ee1b0c98085c5257a05846539224aa235534137550f8d2a09a28b6c94b06fa45b2a84c5cf2a0336d42778d12a5f34ae40c4529799a6336c2778cb6a3bb12f495e4e459bb2178c7304db9897a3a0c39781f72a1236e40418353071a39128e0c18523b93916a8481f71b72020c1a9807900e2391425e8e791ca2062471791c105d24be26dcc4bd1ca239e4216803b031219f40fb85c70b9608c46eb80491c8a4a5ca8083792a1e0d4cc8a82c305ca34ac6dc814709de554c4e780bf010d543e024842d007612f419b81f70b8a171c09c815d02b2054c6ce8d2b1a9a13bc6248c4d16ca314410a83052f2a49faa80c5c703ee172c11884bd252e38bcab2913702b24be669584ef18a2260cc7152978c920134c355137aaca021c150826c9c8b12f474187810311386e70d8dc483130624abe950505860ba425e8e451ca234ac74187870e5e161473c842d028e13bcb19810a9c8b0624abe950505ca00fc2e38e45324644dc71a837d2a36180451e89830e1544de2e285c72a0139160c4803f2a0a0b94129957d2a260ba43278a49195e260c5f0835106fa09b42378e4529d2588a0c4c26f031212f489b875d0336))))) (q (q (q (ReplayFast.packedGroup 6 0x6144928a6306ee0ce4ac68d3b060a37023a9c6492de1199632485c7229a557c1424613813204343098395067e55f40fb86490b8e0e5c57e8be30702199496082848c2702641ca86d123490cfe0c486d131ea55f404c839503ee19242e38613229a0a141458299052a0a5c026833f29ee450c6f546658b8a2f74abe8be30db219642e3870b051a0a645f086010cba1a0c8d698f68c27062436886bb05ee63d40868099072a07dc324866500a213ec1448d6106ee184a332c1890da21aec17b98f5021a02641ca8649050a0a2c0268d611162184e08791b1016a06161cb8a8c821b0614abe810d05320cfa0c2c1f72afa04340c286910f0e0b160488b64830b1fe4086c1f70b8e2e542e28b8f0132062408682c50c2618045cb81850f022e620c2c649058a07dc2e38b950b8a2e3c0c480990c2618045cb869b09420e54142914d021a1b0c35d826906f24a2c46887990e7233742918b870cca37741de81848ccb07dc0c48099058a184c0868cdd170e1b0c35d87390a4617145c785c70c920e54142914d04d20de494588d10f322e543008b970d3612841df8185830a166a309ce0b077637ba162c099072a07dc32484bd050904360c48099072a07dc36186490d760a1425e87348133062435d80990c260b14a7f8e35021a06843af410d83ee17140868b8f1732184c1628099148e17fc3324613813207dc086896712d61aec1bc876110162e62162c0991c6a04340fb82c51732026435d928c858b02640c486c30d761cd404c86130d2617fc0fb85c5021a2e3c36c865904ca13ec146896512d206247068dbb1bb24a2c738823f03d2233c46988910f3617441e6842b02920344975409983ee171c0868b950b8a2e3c04c85ff058a0de4abe8b990cb24a2c467888f0ea60a343488db7172d1d4e0fb85c5021a2e3cabe8b99013217fc16283790ccb4a2c46788912f725b42162c09903ee04341628a290bfe07dc2e38b950b8a2e3c36c989903ea09a41468691172e19748d742c5813217fc0fb810d0b8e2e544b3896b0b8a2e3c0c486bb0aaa1d9c5cc8659130606145a38b8706fa384c94583b3119e0774b8d888f19562d6414686910cca1a0c5cb409983ee171c0868b950b8a2e3c4a68601172e1e143c08b8717320b140c281f7021a259c4b5898303ee04345cc85c5171e196436c875311a61e6c46887990d86062435d85c7172a1ce42918601172e2d1c1be809905323782162c1f7021a171c5ca85c5171e25343008b970f022e643c28b870d86062435d87390a46259c4b586490d9e1b4436485c906f24a2c46888d30f321e6c0c28099058a07448a682651b7e37b434d843b0832652c0d1819b091a4b420c2c1f712ce25ac0c242c583ee04342e38b950b8a2e3c4a68601172e0b1434a826a858b1b0c0c486bb05890266324859b01320f324a6c1f7021a2534514d57d173125360fb810d0b8a2e3c32c86d9129a0de494588cf11225b442e881f5145207dc2e28b8f03121b4435d951722522bc2514c3e32a7d25360fb810d12ce25ac717880b86fa260c5a341858aaa15642738b7e821b04340c287f98c26062436185c50b921aec39a86932bfe0e82309c1890d8617142e386bb32561cd227dc5c70b96092c11841ff8c26014432483a5244e184a0c2c4fb01220434146957d030a0de42e287f9162631440ff8c488ff30e340c244fb821a55f40c486c30d761e1c34a8691058b1ce4b4b83a083ff0ce493f410daafa06240fb86490d9e1b442e585c91caa13ec6f181ff10160b141d987f9050e02bc0e081bb016a070ca7f993b006603fc4a680910f0e1cac34799132a8a0434595494d821e2c4a3fcc1f70b8e4b0219fc189323d0b160c284fb0c92395436881891bc6184c16241ff831213ec51d86492afa06141bc86c30c9e171435d85ff148e07fc39c852319ba1e1c34d84a1067e0e145978b2b251623443cc859b0aaa156499e8b228c271b448e0433f83fe13ec0c28dc5074a0b161c28a6283ff0614abe84fb03ee1b440c48de3058a36b4720861303fe192472a833f1bfa0ecc6e4819d1af9184e2ff81890d861aec704955683ff1b440c48de3058a39040fb8dad0bfe291c36185c50d7607fc4a68ddd048e1ce4b4b994d1bca10bcc918a2b0cfa1e149d981d5192d07fe2ff81890d861aec39c9697033a17fc2e28fe7145235e46b98d8b145610bc0ff87f90fe2221c3cf82910c250b162ff818903ee1b0c32485c70b921aec59882c516661ce434d844504d64534143828527960ecc20c81bb1b7e28526f1d8f5129525361e380cf048a06246f18e1b1bfe10bc720894d058a5152720c18903ee1b4435d8dad05ed386e36185ff0d763826b4b87389bc71b0c2ff81890d761ce4b4b953e9b93062409e81431a76346407681bf038600f49664dc583a206246f14dad8c92395436786d10b8e172c2e4914d05de0a1c14283b3016a070c0e093a894770614abe992709f755f40c284fb14760e1c5f14a3b94761b0c6d681890d7613ec39c82a5030a0de419c8dfd1b8a4a2c46688152a065a5c6ff4dc58b8a2f741d2992e948f06245234dad8bfe28ea6b0c03d0b96172404a80ef0065202e3248285097a390227dc2c309f6062419c8e0d03120ce46ee85ff2afa358436186bb0f0e1ce433e83392afa06141528379031207dc2e285c72d2e37fc6e286e31016) (q (ReplayFast.packedGroup 6 0xcfc725810d0f4a1f24297804f043a37fc0a280370b8a208c6f280051b5e00fcac68d6301ce0414161917f2a56372c728880b19a625f45ca40058f4a1f2419f8e4b021a14bc10e8dff028a00dc1658105000a003c4644823809e08746ff814502020bd46d782cb2b5204146b180e32b1a06f403a9121025d043610e8dff01a6031c6f28cfd021a208a3d2c33f13061e92411c2731b951e9601b833f1c9614bc10e8dff028a229c00187b1013e334a297c421086210944118e4c867f087408086d10d76654c10e8dff0f4a362c19f87a51b1608746ff88b10a5e33f2458c3bd0ea709dc71d452f8f4a362c3a98d6301ce08746ff81450a5e04143e187b7112b030c37647a58ea6358c073821d1bfe051429781050f861f6c324864f0b8e172406e87a5021a372c27d93e102a2225489081e519fa04b4875808f02d65b1c5fa47a58ea6358c073821d1bfe051429781050f921ec46f28b9519a514be3a98d63043a37fc2978145020200dc36186cf0da21b242e285c70b96172435d82cb1b5e00fc17a82112a564a548bf8de5010a39446e58cd301960124ab087af0f4650b44588e492a6e4b423a9c75312d2362a3a9c21d1bfe0ef41e38e3b1bca09c40868dca8a5f17142e38233048e090c7288de50d26111c318421d9ca61e946f28a3b1b16033c0a18b330ea600dc3968e51048a08746a188b1114e21c43978e4d148e393c27685950a5d291e6f2819b2a45087651d8d8b02862ccc10e87c501ca506408282c32a0a36bc1668e170336393c2768a4694772ccc4b4c64f12cb065423948958b5e394a3d2ccd3043a25f451d87a52b6633f23d2ca3b0f4a0e8444a8e51166608743e2804d12ca02546d7824119ba362c0a1810501c603948d88d4300ea06f4458812f04e60bf44b48dca99bb225436186bb02ba06cc90685ab0b5e1cca51dc7a50742037c599821d0f8a1b0c367805d019203040828d8b19fa038c072815d036602546a1920d017a04c42d5848d0a311e9659982c32a0a36bc1668e170f4a03240c98d8a8f4b08744be809f00121e943978e528f4b0b0ca828daf059a385c1d088951ca2090459987531c9a39fc0a387a509da28ea599cb33043a25f46b18cd301ce1f1466e8104966708744be8d6319a62e545998de499bb0174ab04b9581965582599cb331b160b0ca828daf059a385c1d0815d1ac6334c10e87c512fa095c1a99561018233f413995710342483472785ab27723932599cd6319a60874598c97d2ac51d4e02487532a7a372a523c72f1c99184e07386129477066c7274965809a08744be803f2a0a0b0c669940f2ac204ec6b1958d1a8508763e8821d12ca54f24c1c9831c9528aea3485e30026100a10ec21d1a861f444b588a88ccb13f4454421d843a38ec3328de519a65564514c7b910130304afc4665843a38ec0a986651b96012401b86490b8e17241468237050e070c09a812f004e28ac404807f0166035406c84191b16392c72481432a7120263328153043a38ec324828d050e070c09a812f004e28ac6e582370092202401b8a3b1b16050c514879e9477054c332821d1c7619241468287038604bc01380bd026a28ac6e58237009200dc36181e51476393491b8147091a1e7c2188e4a9477192432785ab325128ae36180bf01a6033c05e8e4b1b1612340f285ab246d28a62e285c7084222c472892ef0cfa0a4a10ec3950c920874142494d836e079210ec3950d86192410e8779013108767298257072a054c3328dcb00921ff401b85c70e5a253472883530e5e08ec72681470f3e02fc4c18e4b14524d8472485e3043a0e743854a298b8e172421c95c708325a4c0974983819a334a332cdcb130608ec3328e5093070bf43fe958b2c4a36ba4b5c4fd0b8e172428085071c9a4adc724496586320bf4aba8d429017012411d879e8ea701240238dcb0632350a332c72d1ca50436729880b0cca04e40a4814d027e362c7268d430b5a013c076810d036e4832332c75312ca199411c804919a600d43cf879512fa1fec10b800b013d25a60248daf2aae07a49754965901600f432782fd06060bfc6a18e3b009e03b49a891b1038606fc04d4665847217142e384211ca625346a183030cca25346a1806500c2108472895551cfe10a406f86950b5239242648477091a33f405594490f75202e19b82f510160c0c6a18d1f1b5e0b2c0a2954f00921d4c7299553129b17142e384211162199472848b1884239fc2148823b296392217ac6d10d76099417a955e9017347c0a282391b5e1fe60f482cb042e1d9e3fd882306851d4e11c806100ba1d4c6d781e90ece37943fc880b1b161fec0fb82171a860bf417f88b102a238ec07680f5329206e468f8d630b0a04d427e95a90f9a21d42968e4d04ee16ac67e80c71c95202e4058cfd0182334a458c2fd06060bfc6a18e3b02a206e4097480b8ff2362c41187531b5e017411c82771c760bfc1da83431c2e0b2c0ce8d1e8ff30ef406195591c751d4e3a98de50ecf032c6694753866e1b4435d82652abe385c66982f507860ed406680c11b16394c71d8e4b19fa055c2d781bb2419199612c86910c61184e0a18104867f0f1c6f241f784720c0c10b418982ea46c20c2d5912b2a37ea086c03d3159026619f8099072a07dc332810d09f609aa086c099072a1924309828b0ea60cfc08681890da2) (ReplayFast.packedGroup 6 0xcdc662806910c6362a6d2c893000a11ac2938d6317ca25a404e814b006e1e8c6b9c7e91ae5362e002846b19ae570c66a4d7383ae02726b3c969013a052c19b800508d60104a9280712aa233143cf806912fa218c2548e5719ae55846b3809f2bee452c68085032b1a351a662c037007200d46628cb692d325a46a195309adb00142e28a07013a0014449846b1cda0344aa5814b0a4e397c0258cdf006a583a6a9cd230332359a5f2cbe50009290e2e285c7148533fe263994099f7096c8fa4a43948618c2189c6490b8e172c126823122c60c4c06f8e3099ef171c2e5954d24d636c41188503063234d2662ccc12a9a33225f9c2470482380caa68db28a5f013c2974a47886212a49198528933f033c0648cc492d3012c0248dcc9127224c002492f9ada39b46a697551cf2564c72f409d800a0274449d9372a49027604e8daf0b4e0014449819f2a4a020c06a804d0082172c2e48db703ca02d40194893813a36bc497800500821b0c324864f0da2224c23585a71a0206540d089692a4a2f94674809b19ee0dd4038807f0106381c67f8499236207940dc812919f61de41ab8bf51ae5224e683899f19ca1b0c36788930b5e16b46808be51a0a644428c8a4719fd224e4cf88931aa617145038da51b92079468380410d86192432786cf0da21b2435d8d1f19d2650c96892cd19f60ddc09481270ef2127c29f809911c248b45f5839d31e62fca6b9c47b173d354e32786cf0a95267ec9e899e813b24bc00285c50b9233acaff993d1b3a362c6b982410072171c2e58d9108663794b4b8d95013a35e46f080d31aa61fccb3a8d311bda0934ab44ded9aea4e9c16191889aa712f46a987af172a32f204ecd91013a033465e409d9b1609cc6f284bd197a35d40248d531b3a36442198d73048200e4046809d1aa602346ba96971b2a0504698918905861eca6f2cd9d1b2210cc6878cbd019a37946f68145028e35f4c538d949bdb362c6b982731aea01246ce8241007201043cf897d1bda55846a94ded84e635d402685cb0b920254ac680331a62038ca3d8deb860a09dc6c34de59b1609aa6f0c6c30d76148c39c4d8b9bc2362a6f1c04b227937866ce993d1b225414aa682c305ca343cb4b8d95028e00dc2198cbd04da0334a07880b04e635d26e5c25b22e5372632780dd08e136be00296971b5d371624691809b7f1b3c36881b7036603fa6dbc04d0d9e1b440f28d1f036e03fa6d7c0052fc64af26d4c1b72db925a62b291fa925f00142e3892f08ee4604a92843f12d135161ce80989a3f06240f24c4b88ee15e4bf44beb88ee15e49164b0589063352497c0050b8a24bc5828a071b192c16002993d160906260b98188960b00145f2864f0c9202946254a378f6257da497c0051a3e3514c9e892f133f067c67e492fafc664f4736842907f619240528d23133e24bc0ae8a3701b60a2c020916309f6110417e83191cca351ca1287d112fa36a251bc0a50c920a22497ce3d0c9e0fec32480a50932380c49783bb1bd124be7018d2300821b0c36885c70d760bd46d982f705962c144978e4504961ce42208978933f348c3278649014a126436885c70d7636bc1388a37133e380c17a8db305ee0b2c582499f8b8e267c06d8d23008222842208e6517d613b473485693286453a6d7c0371cda01140528de92aba0914b4b8e65028e1e8c3d78da89b5b06e4b1c4da9abee335a6c5d6971ac71b0c35d87389ac314fc28393ea9a9705446d446938b8a171c3494d45b27a3642349c69324b9350e18c953c9a3f347c06393ef1979347e002864f07f6192405284a1189712640528cfd032a0684327809b0aca5a5c02085cb0b9215a4a92807100fe020c70380330d861924136920d1b5204a43bc96a11896026267ec64f08e1337632c86d924f9334e74199391ce1312e66d8cd70b1a48b25f2c5c5140d2cce88c88a8948f13b45f24a3ba44248b24c1c98309fe14046a249839cb6141c6a5496b82a24e024b4c4810906395a464c43b329522c608c87d910ea14b23d6c0c30f5a57da086c64f08d90016a39810d000a347c0cf8d8b1162052c726859f1ca522c60028d1f033e362c66981991ac6558c4be87e7019204342c281d690470324af447a5a792326c625855719111d4e0cf84728a5f03b48d8410d8c9e0434239421d8b1624ca086c0051a3e04340cf8d8b1ca61cbc6ff81a30786385a086c10d000a347c726858f043904360028d1f021a39340cc819f1ac6362c669814b2a7512f60268d60867f171c2e498fc821b04340028d1f0d861b3c222815b0a76640c10e80051a3e334c0ad84450a7613f40cc8d63007a0324af48d4301da4624966921f069e37fc0a4953a821b392c19f84bd1b1603440868d630a5e350c4b595e88a5f12f46c580051a3e14bc0d18e17078a0ee43a98de48a5f001468f80ed007a013c08692cc897b00140cf8d1e867f392c0028d1f0b2208760cf8d8a821b00140cc8d1e800b001410e8dff0202090c11f8de505ea36ba002ccd3000a350c0728047067e392c10e8dff028a040401b80cd021a041416182cb1b5e0bd4a958de51ca25554aa3410d81ca011c725821d1bfe051401b85c70b921f0c3e487cf114e1084aaa84251c92106c27e811b05fa0c0c25e8dca800b0cfc725810d006e14bc10e8dff028a001467e80450f3e25f4afb8cd2800b))) (q (ReplayFast.packedGroup 6 0x215ca0583fe89f7173cb1597ae883f52341bbc7cb2b51003e02a805d000a0f8c20f80cb12ca0ddca96833f001e379c6bc8d39093a067c68b8a1901ca51ba007c37712ca14bc20f80c100aa02fc4cf800f05fa13ec4f58d3119d637ac6ba400f92ca107c0608055000a0f8c327800f04e633ac6738d0513b61d4c67249db89de55ca007c99f06ee1a4c4b2952d067e14bc02a805d00c2017c05f800513b627ac6ca8d75142a36341e985030806581c42a800f2b4d27ae34992bd229e1b0c34a957d2c2a1e1a4edc99f06ee1a4c4b2952d067e14bc20f80c100aa02fc36186d10b8e34c46738d372a4e0cd44c18b6c933f0ddc34989651ac50dde4b2852f083e032c06080cd00aa02fc00286d10d7636446a38d011bd239941398dcf133e380c9f0830306ee055c69182f505ee13bc6d982cb15c90dde7328d470d86192436786d103ca06ec0d9851d0ef20ddc71e499f84e6373c7328d470d86192436786d102ba549c0f28e3d066a06cc182851d0ef20dde1bb850116760e6404c4965897a14bc20f80cb018211144b2899f19e233140af89da933f107c06080bf0a5e25945f58cc50d2634242228053067e171c2e4841919ce27ac9f08cf309f633bc181899f09fa057c02e86c30d9e1b4436486bb1a3e33a4968808d27d6067c29f8d06933f00142e2803f133e256a4f5c4fd02be017405f80050c92171412b921d22e6079401f8ce5304e33b49f885cf058628144f583530ae643ac04c4beb82be11144edc6c30d9e148429d499f8b9e33b24b2c41f0196030402a8ceb1af2331402a869304e628546ce8d8d009a34c422280bf000a0f8c36186cf0b8a171c290850718ce276ca9a921d04a20bd40ad921e8a5f015425e800507c6193c23985a50b46368225ec00507c60e8220fc055197a14bc66a841f097a335c0638965196912f62d584bc92cb14bc66a800507c6193c662846e897b54b419f441f933e14bc66a8cb900aa32f436186cf0b8e172420f84fd0a3a12f421d8cb7083222a423b87d50f7a02ec65a8965036a32ec056c08f0159259600283e30c9e25940e7441f8c9e171c2e4833f23d6107a4cfc055197a00141f1899f033e51ca582c7cf0231267e2978cd51972015465e8061017e1b0c367899f143f5dcc28e499f996e039400283e30d861b4436485c70d764b4c21d929719b61404b01452f9972001436186cf07f60f4c25e8cb701ca141c290852f133e287c5828cb5090625a2582c507000a0f4c05f92dd08ee25a250fc99f0a0e00141e986c30d9e1b4435d845112d22acc2b88ab0933f141c00283d307f6015465e86c30c921b3c36886bb12d22c1465a81bb03661de42288beb013114be2838cb701ca00141e98055197a0f8c4b4847b19ae16ac94b93fc897b015465e819f093b00141f1947280ab018400280c90186267caa88cb50d2609cc66f8cc3198a33541e985e300aa32e425e8cbb01d614bc201849d2a6514be662850719a912f60028cc519aa0f4c25e8cb70a0e581445440558192267caa8869319be030c65a82731986331466a85e30a5e0134ac680548a5f00142e285c7007e14bc50f40558192267c0618cb504e6330caa8869319be331466a85e30da2171c65d8055199a0dd4385835704ee3342297c5cf1981015602a803d0a5e03244cf80c3196a09cc66195510d26337c6628cd50bc600141328cc10b9e17142e380b515a501560648cbb133e030c65a8273198655443498cdf198a33542f1804d000a1b0c32486d10b8a171cb6d82651982173c02a8a1f04ee46c466883770e162b4c09387791a8a2e2202ac0c9133e030c65a8273198633040f480052aa21a4c66f8cb701ce331466a85e307a60154030803b011200543c888570fc256d4201857b02d5344e280811899ef018402f88810c1d25a602e806112d1331624685c70b925952349c4470d2525a64b4811897e70f4c1ff4be5a5d2045a4b4c7d510a60ffa497c245048e090467b8ddc912725f43e29931013d12be21288a6813b10a44534005800a5a5c00297e31ac612bc04e8e7912d208ec6e9958b2a7902762578be5047624bc6b18005112611ac04e8cc51b9e16645f94cc5925e12bc5f282411ac6091467b805f1a86331267bcda72a1a5412662d53d05fa09ccac58d13198234d467695f9223255d25f9c06300be3454661926b2a0a0b0c5f94be5925e12bc031805f1ac60014449846b013a552c6958be52a0a0b0c66f8bf3a81e58625f2c06300be0274935953d05fa0c64c548d4c925f12bc6b18005112611ac04e85c52a9a281c93581992a7a0c644b48be52a9624ba5f2d54d24d654f418c805f046609045f98cf71a6a355c2cc95e892d339e41208db4895f358c44984af0a4f55340d1826e895f12bc5f28e5b0a4e0274002889308d639940688e792ad6349c01b942d1ae5149e00285c5140e358c19b8cc5095e336c04e8005112611ac73280d10a4e25a46a98d6b2ade55826a9c005112611ac29384af19b6358c19b8cc512d2027473280d1033255ac93344af895e0014449846b2a860272690d6310f3d12be002889308d60274aa88893000a11ac2938d631ada2f946b38969013a052c19b8da5198a362c3cf806912fa218cab084af1a4206646b244af88d636bcaa68d53033212bc23e8d5719d219fc6ad827328a635626d7c47b1a45362e4b4809d0296) (q (ReplayFast.packedGroup 6 0xfc02082a506724444c59803d09d2040c82085d11dba514c16680cb21e500f632a803d007e01047b58f7b05a6173c1bc88fb051a5cca03cc8892dce01ce5b6896280370e242aa838f11ce1b7c444807500e601dc03c8659263e233c4638897111e43c493a899d11ee197cb73890b12be006c3798a190c020e54476985f0bce5a4c23d89529217222432f931f119e223c32c803f008261741358957051a15fc342895309425f0a47bc38f111225144b083810dee0e6c15296d70c7a15344f94389a4ea239c1c48659071e1b7c444803f008223dc1c084750eaa09ac23984a1119e0a3422b8453111e242c32f8684921722244f9857f121523ee32f868291ef2224020847308ae114c496438989ca0e2493a88e700ea01cc03b807916da28fc47b801d12c523de1c786df0b7a222437b839b054a46a446c96ed30ba27da1c4d27511ce173403b80790c620e245b68a3287130e24272cb6d128d0e261c484e506f62db44bf44e5871222243799275071e239c36f803d16da28fc4bf86550c020e64153864327be21fc2e884e909ca3e7a1c4d27511ce0e3c03a8077133a0d4c1c4803d008228fc4b18601067242547bf909291cf23dc473893c91ef239c47b88fb16da289247dc88900ea01cc03b80792856231c87896e7003a256a1c7c99d071d196e1099288871f0e3c01f804126e226f21c7c9550cb623ec1c7896e91f70e2449b89c912620e04945438f911200fc93a89c50cbe1954b5a89c92aca0e3c1bc826b12620a34879465b9112231c878865b12aa26e44c885790aee261c4d888fb08ba1364880818d31ba25bc4e1839d239d196e46390f11112255437b94c91112196c32f86670cc627144c389c30c361e14932491d808e4b7a488d2751221245e9c582b723ca08bc387969311ad24465b68a3e921749d44d04905933211ca47fc5bd183123de93a8a2291e3195c3ac488991122f2447d8bc911ee1bfc9b388f091ef2f2433c88f725ae2414b98890b0aba62bc1ca94db11fd242e3bd891c920b19e43b8890a91ff0df4476844f11fd23de96b8bc90efe242c5e4877d122e2f243bd899511ee01d403986ff0cf201dc03c801d315e4d9c95d8905099e15bc48e88ed11e223fc36d98bd05524504466934b122126562b8890491132db444449678ada1f2a4a5c567265122264ca894b149601d4039803f008201dc03c888926e24892444c889133a259a444c381007e0ce444481eb24fd222603a807300ee01e444498a12b99267603a807300ee01e400e499988a613224cac03f12cb0e3413743898712559249bc383224d0ff604580c106db4fb4afc401dae62259404383fd139e24dc1fe836d12ca021c4ca801d136a15f44d8401d875600745de89dd083526561b6893701760ff41d58965010e04b489881cd02f207744c8c9b50ae626e249bc3fd12ca021c49b942312ca021c00e836d0756264409685612326262c20c4991926e0ff44b28087130e16044d8493787fa25940439731139d24b6496857f126d1f2e3c0876487fb0ff44b2808706da04b41d587cb017644c40e6803f032609ba3e5c965010e0db41fe85610a6249d426487ca9317509c117873106551f2e0208475007e1f2c0d0826e8f97010423a812d075600fc0e4819b04dd1586388812d0a3a5f6c369978087fb0db44b2808700825cc44e983fd2f8e1f2c2b089ab13fa15d4c728a168ac30104be385770b022644c72899487fb2594043836d1316274c00e973113c65ac420b87cb0c6226641fe85610b02267430089a08ac329143008a3887fb00f40208a0f135628e44fe857507fa285c7cb90cb0ac213c486c4a0f8b025f2c4c84999a44a16044cc49e386da0eac4b28087003a114cb6389dd845e5a4a4e9c3ab003a5cc44e9822f2d265ac24e9c01d13a6114cb6349d38f965f2c4e9498b92ca239c04347cb8f9615f42bd89aa8f971f2c4f148e78dce5ba23e5c57f13150db64b280872e621f2cae689dd06da23fc2bb88e712150db622e9805123a638448591e51222198c3799101220a23ec1b698b711e10db6b88839f06da4d5a4eec8f70af2242c2c096ad11fd249638886e9055e1aaa473c041141d1f2e473973112ca021c49289050f960104ae685730afe242c47b8ae511e24e2ca60819b13b92b9647d91e51222198c3798a151239286632b91d4942b0e6457248e7ae62259404389050f9657342bf88f712ca021cbc7890523ca5cc4ae688fb122223c42678a190b7e1bcc50a88e7054e5bb446c8b338732473a50acb3306f20e6450a4b6d87265592492c965010e24944824b338dd20abcc034925873e0e544b280872e6224942bf88f10f9623dc8f2891111f6133c50c8a1506f2559250ac6f30c860a9c50a4ae58ab60df48d3918d26e52496b98892494331b8c50ad26d11cd28160608b332bf12596b98804d00a6259450289af2272276c1d595cc940b014cb98896500a2013402795cd075607348ce89e70aea077450d49db80a20134326828a92cb0134027896513b627ac1d581cd29c628144c6857d02f2264a502c9eb0af216040ee89d693d7240c2c088f893b7014c028804f0e22148436984d9066a0eac4cfc8f90afe241a4b2c05300a20134027867b2272117414583ab12ca241c2b9966b121d2596481857d120d1f2eae689050afa23fa3a9d5f708fa266a297c3d300d2) (ReplayFast.packedGroup 6 0x1754986983a9383094c1a9495d86fa0e648d388d921fa1e5c3ab86a72211250631d94a491c7058cb4548698736473a16ac039006e0ce415286e305a9206e3bf943e903303c4b844567807200dc1bf982c8707206c40c89ef070628c42b3883c90370e0c1c98a3090330e0c51888191382155cb4c8a0a903327044718941103228743708383146215b44ae870b054e00e401b84cf255221a440d82d706f220f240cc383146215b44ae870b11c625041538039006e4d3c1bc89c1099e1b8c954881905ad25761c18a3106660e0c518838b006a00ec01b856d232e3a6477d95a527b5238e1c183331461175626792a8870700e401d80370706282c4e086db0aba34a450e912512820e049ea88cd10ca205495486b305ad0e0e01c803707061c2c1be85d512821b741539797145d17561c1870b06fa17548928a1c8bab196494592570ba90e0e4ae89410706238c704495d80721b741c08a2f119a20549ec97ad12b928be1c086dd007600143ab98f7145e5fc472845d5807200ec36c85d49ca327bc2ad89c09c9f03ac0b44313aada0b343fa87c917a5006e00d83128313006c0c44e4d8036487a0ffc01b03fd392e00d994289cf006c273448580361212494c01b1251392600d968e9c8b006cb104e418036445a71ec01b237938ee00d935c9c63006c89a4e2f80364cba70dc01b2735385e00d95e69c27006ca634bdf80362f7a704c01b3171381e00d91c89c07006cc5d4dff8036622a6fec01b2ed137ee00d96c49bdf006cc124ded80365e9a6f5c01b2f0937a600d9706840f006c1034de5803653826f0c01b2291377600d96c88557006c1554dd380365b326e7c01b2d6d25ee00d897a9b9b006c9c44dc98036597a6dbc01b243936d600d90ee9b67006c8c24db18036450a6d7c01b2b05061e00d81869b4f006ca854da5803644ba6c8c01b2759362e00d92ce9aeb006c87c4d7380364b426b6c01b259935ae00d92989257006c4954979803625e2450c01b1141359e00d91d69acb006c8dd4d5b803646c26acc01b22c5355e00d916a9aa7006c8ad4033803600ca043c01b010d35368a682869a8f064c95c4d458f0a62126a1c4230a5d34e636c92149a6f1d2cc0748b78b7a1b8415288b69a6b006c22292069a4f04fc08b4d238e066292257c04b095d23de21888f68e8b1d148e149b5847a26d2449c0c9112513ee12084fa843b032410e46af8e821aba68fc6d931cd345e2c292229a2b1da4c6f49b1809626c24b1d69712c534263a793269487111c5214d078cb25ad2682c6dd28c9312e3b48c4a9a030354a9343db8c9a0f6a679c5cb2e0921e636d887899e31ba48a94bd382762f4a5f9c0e72aed25be06c896e88bf108c5f940b988be02e220dc43b0835245e1cf891699df08d4b12440d8cd21032676c4db306533ae15d91b499d31ba4ba04ce78dd24cea672c6e92645337e37494ac85e71ba41794cdb8dd2504266bc6b90d761af435b82ec99a310a4b17463d8db618f2666c64d3071330e153986299830e34b9c4cbb87365b5a65cc64f2d2114e629c9490996f00ec97e4cb587aa5072633c23b28c5306600d844904b225e25f5d5b90b22300a5e9c0e502092ef61ec95fe96db175c572c5f125a5292e18c92f0895f03442574a4582760394283899d2a8123de2c688f6947f40341de908c94731e5c87e82a7294a18ec1b04a338cf20a22512c6f530790cb619a832d01f25b92511c0533111272e51185590aae272a511c9b70aba27e24cfc04d00a6125c996899f143628042b889ae942f12c4a1e92da941f453430d922893fb05544fbc43b007d0c8619086d4883f07a420f42f78dd20bda4f9c7230e2e521a4f1c01b230647b24eec47308e210fc06c84c893a710b42759664939f4b14bf084c8939311dc62597e9138b15c456349c380362f4a4dec5072bd126e606b80bd08a609ea4dad6a7001607ea4d8c42910f526ae2208a0707aa56fc28890f50c564714b1649a1806a34824cec7bd10a659b24ccc23d2c4926561e9842307d9264601a80cd0f41261e12982e929b251624bfc03501821e524b7c48d017925960ad81130dd2516422087310e3a59fc1ec82ec92c7056c220853b0e521c74398961b05da516426d967e92c31c1439c495f80361b14399965904b64c723cec0bb0cf60e9414545fd803619ec38684150bfa61dc3ce822b23ae4b3c094852092b716045584957885610cc8654955812a398a4a9c94720220eec8024947878e627a4a2cad114de0e74541493d82a64bfcc554937837e5c9a43dc03927210be637482b505f120c60ca819302a203d40d8812f12d6025406a9711017a44140c746398282046205cc0b901351506418920510f6234c2a086390eb124c600d914908e124b600d8087243a096439a49118036037c8a1921d0e69242e312940c91ef051c280852d247222a2476c01b009e494a473c0c708fa02aa20dc511021200bc20d4889860255d23c1c6db0ab64b8cb7c476380561164c20951508e5173e0cd908489cb1bfc3bf91d0871f0c3436a82d925410e2637287830ec501e692781d680ef19a4c054075854a23fa039c4832d4100fe288853a803700fc4b2801a80831e049b7403d8dee0df4bfd401b933a006c473807500ee0d4c488807911ba236c46c8891111e2054410807309ca222437b86550cbe0e3c36f85bd0e86)))) (q (q (ReplayFast.packedGroup 6 0x39144bc80d5051112ae36586c10b0a12ac685804d036e35dc4fb922a9aef12ac32891ea9a1712ac3a686510c961d3c24d8d0b036206e46b48e3f1aee35ec2b98b4d073a2e7a6bdc74d0e961d3c3a48c2518162ea42ac83571cd606847104d778956342c0dc8e3f0e9a1d2c3a785710af2345e5e7839716fd342e36586c10b0a1944325849b2456640c4fbc5210a3a10ec3a587490c961614739829b8e561e1c34d829b12f112ae3a6874b0d961b04328864b0b0a44844fb851d02be12ac4fec5852bc527de2c281512bc61d343a586510c961614255c49b21f20e864e48a9e864f39cc2c88da2862f10acb0541f989563d3c78285850b1207e46cc832707420c5c80f43a1829e27da193c0ed064e5b7482c9350862f0fec2c484a11e0a07e4c8d8f4f037e070c7e98f29092e587c3dd883f062e5b3c68b431788f603b402784a12c5257b41e8901708820fe4b84872b3082081a0fcc4ab01da3d3c1938f050b0a342c0cc970903f23b147528cbd13fa0e8475e81c308f63a1cb0f87bb107e0c5cb1495ed07a23aec2208e690a1a1cac36a82e32cfd0c5e2508f051e9e07e465e8585095627f468583a10386125cbe58d1683f312ac7a78f050b0a07e418b88c91b190c5e68583a113fa0c5a1d0c0ed064e5b741909350862f070caef8f2283f316147828f4f095607e468580ed064e12842b28d77062e070c9a883a1064135de23d83fb0b0a3c147a784ab03f203340cc84a1092e3c5404f87af107e345caf696a11e41345e076814f09fa15dca4a8d1683f303340769709058606646858327029e5a5c734896309fa143428883210daa04bc17181c31e2a577c791842508f6027cb5087af1e3e3c6441f87f3047e0ffc00981f889573d3c7828585094219442c48d9b1b4606646aa8cbf08de02340668e69013e13f428887af0f6a1cac6c7883f10c6367c212847b080a12ac2f1867f1aee09c46bd4d998b123662193c3272d01365e2c68d969ff311f4b0f87c108bd3d3e782858d1e9e3b0413b858d2bbe3c9a7a7cf4f038603b4b1c84a11e0a48942c68ff91ffe068c1e090a8a44b16242c6902c9e9f3c142c68f2707fa3b02782c14f0b0a06e491281e5033e03542c4858d1e0a0ff47a752258b0a06e49a8832501da053c8bb92213292013c0f2819101aa35b482c864b050d41668c486e90641415e37482e30da9414e02480451e3541468299051048a08dc82b5051a0a6414411d9068a0a708e4123824320a5400e82c823720d53fa611d82471fd13fbe7f782392005488e18a9830a44306e4a6a503f85920b3481f4995a872265290fc1551c89487612397a49d673914224930e9d2b0f4c4b443218a1a0c823fcceb51d2a3a7c75c8eb302760c0c11c87f89e2b02340458f14a42b0c140054a45884a11ec52252079e6611f483e51fd890211ec7a351fb9d2611f477e51ed84b2354a8eecd6507c200ca5efc6e717bd385e3be8e16a3af1ba42e3870f297147562da85b123a3057406e89c2a3934afc6c842df8dd20b7a8e2c38127a939360268e4ca3870f4c41f8845286210028b2c42b019a12a442f885d108a25f48b2809ea3831094ae848b181d610c445851bd848e00dc0a2942ca37711f4b0f87c1080146d60288231052e18840434a2b8ff621345154bfd82962ff28d8c5d92b7a2ef436a44ab886612aa8d6c8570f6946960f6827500a2465e6b28652a32703d4b72518d81a208743f287e70f9e25f49ff9532a30b0394a995183a90e53528b9c50301ca580a8b6c15f0a7545ae3a09344944b0a9c1bd86dd1449459e33a9714a2c70a3447d423183e208c2578c2a705522bc28adcbc30ade2f3a6ffd6df1bfd454e06b8086a25b44848968ad0a293013c028832aa287538c0e781c901aa021a89bc051049e021a87cc58521f144d625d84b7010d44be36f86e3165d44b69988abca2531b7c2e951279fae3f8433f8fe4a2434484563856f157544862bb85731561445e3819116a1c316442c790e0a23306f40d25117afbe1cca886c6f70611062e0c585790aee2a42884c2472c3928ee5fa8a3aa1f3312c2b98a92947728ec68b8c7e968f2d1c1528afca1131b741bf98c0a08b411484482cb1f0543be26c8d36a1b31ba41a48734a19719ec89650a1854e0dec1b0492988c224a284ad64929b9424e03d8352a11f0e6c37b837d0552410665d90ff118e645a80cc6e3054e63e248bc675073e08bc9c5891723fa0254145500f84aa096c17b4fe7ad8e0eac6b382292d253e7e0598297050d3e5e331895c9eff15dc2b98c5a9ef715dc2be8c7c9cbb08bc72e4f6b87b20fe277dc2571d33094c1334e7f806a032c45348b1828222c251cc37f1471386e26c91011c36428271ec1831c7939e602881ed1bb939d62e286e70da939c61c5910c9cdb0abc1794be5806e050c0678794801708dca2487bb014e00240058be49cd3056cafa4e6581d6344a731c4810155397633980bb07560a2a72dc25105e5395e37387348d671acc1b14e53a2ce114c25998e9000920ce2ad844d0f065cec31d88328c3f4464aee4227844e187c9304e5182ea4a9270dd3772d06093c11684150e1e19ccbcc8e1b0a32613c09581551ace393424f4d2980925e2467745ef8bde4532518c6250d3528be06f94eb25ea132250ec7151031159e36e856694171e1492f49ef8dfe1cda2eac6db0ab6) (q (ReplayFast.packedGroup 6 0x3e9c33f8fb09d17011c745495781a2075c3f487eb0f4612bc4ab4e91808e3a42754cea91ec91db6af7870928ae1db2699c1431a651db68c0852086d31d2c3b683690da93b36122823d048617cc8214ebd9d7a41d4211907a9d7b10bc21490729d5b17cc7564eaf8b961b522f9c5f320a13ab611f824720753aa67b0867f1ecd3a9e0a48ef91d5e3b34b3980eb0606517c3f74ea582fe00ca74ec4290cc92bb62f18aec9d23012c0248fb49d1701240228f109d0f1fc40fe4e7d80a2092c043494d81aa05444a64e77848208ec81b4e73819a03047a64e6f811656e2733d01520a6399c3cf4e6b828a050c09d8fa89ccf3fa47f74e599e0656cc7a64e3f809a454a713cfd71c43558c76c4e0580a2021a6e8cea91d3a3ab475381e903ed367e773809d1dbd366e7fd906f078641aa6ccc7870dfe56c26cbcd9721ca10a486b4d978866109486e4d93a0fe091c8334d8f9e665a8476c42f184a2095c1784d858dd20d3c39c4d7f9afe03240688ed49aff3adc0668ff69af73c74b508eb69a4b349478e80c11d6d35de6bb8d7b019a031c7434d7b9d7e03047924d77819203440618e90945710a45154d69818657a26aac70521b135262c587ac9a67052409e8f5a9a4b03240618e8a9a230c04b26468983c2078c04346878d1218cc3434d03a0d63fec1de907099f34a2c36c93c499b302cc0704ccf851a4b2c1e283c1200932fe7de83c71f592c160298437010d287e3a594950eda521a193c051064d27f6459933e931f03140658e868957039408d440b828645f408543279b9200cc0f6915485373b6c1fe8f34813b012c04e41f981ea04ca08fc6e7223500fe2c281f9007e047c2c785910536399c69281990876056c29d8cd91ad213f428895631a921ebc07587d32a65047e01f811f064e102c2c785910e5e399a205c03f08161644702440b8e9a1d2c3288585081648ac8f5912c881700fc0fc84fd0b1e164414d8e670a2235248c298710fa20b244be8e2103363364ab18d68807f07e408f83270b0a364c6cb85891b3600fc255840a807f10ec09c898f007e34ca4c7c13f0e5e35fa205c43b081634cc28881550a75102e4fe843b1b26102c4c784330e56367a4c7c0470cca34440cc853b197e355427e945d01d62c12332c047006e1e54308c7cf0cca14ea205c04713fa364c3a5874902b6344401b872b0a6a367c915843308ee0e8491841f9823e07e414d8d930b12366a14dc5910b1639aa0fcc29b0b0a047c19381f91b2639644c78a1f19f2340c3088ccf048e102a681c0c919b133e60a48ccf8e5e3812308c04b0e961d243d088810f0e27dc395872f0cfa39bc7028611077a178c71f82711ba1287e01a8cd8931f10a4205c72b1cdd07e614d86c10d96194432584950e9a16143a58a3b0a4213f408f83270e9e16446c7847b081612ac4fe898f0e5e35fc0a28d1103f2068c0cc8d891b0a35541ab8ba90ae62e7a4fec72b0e5e367c1238d7e931f11ec212804b0b22452c3cf897d013e32fa255c0cd197d102e3a6874b131e15cc4d443a18cfa1e1a14dc6510c96125436586c10b0a1464915411f88160a6c08f874d0e96194432585850b1216348968a3b092a12ac0af83a08957014c3a587491cee068491781d91c4e10dc3c38a1f31d5102e14d840b023d10360af95f488171d342c2874b0ca2192c2c6912d147639f40ec83a1b20a14ea14dc11f081a12ac14d840b0ca216141d0920d036e11c4206811f0342333caef8cf887431d242c2874b0f0e0e8420586cb0d82640c328864b13ee1a6c28c861b29264604a72440d853616144fe8d0331d60de420586cb0d82640c3a586cd0c961ae43a480db32921e1c9069493143e06dc09680850a66103439c9157229a0a2a681c6512799287e06d829f010d27f64fe858508164834c7549fd88161b2c36099030d72076c4fe8087143e14cc3994a1f8d961b04224843d0a3127f61bc942f31d50a6e14d837904da0a6c1bc86c10d96148428e843b320650bc4bc49f78e96192c3a487870e561a6a14dc6c10d96148428e843b32061d2c32587490b0a0a6c08f84abafae1624740449b859261c21d0c651081647ac1d0440b8d961b040a8815f0a390e86328864b13fa126a08fc74d0ca2192c2c284ab023e102c1d08151025a43e4af1849a88171d343a58651225a47ac51d43a1823e15e42b984ab0e9a1b2c36086510c96148428e815f0876102c1d0849b21f20eac1cc8e3e874310ec0af86cd0b0a03541d081e488171d3436686510c961d3c5cf8a8109360e860dd80d5233e35648ed411f89561d343a586cd0d821944325874f023e456c5e78571151a2ea409684950936287c205832f066a03546bb411f89560bf42c289f71c7e287c91584fd074206e40da81bb1a9235a468180eb023e1f543de8d7b0ae2577466c4d7b93ee38fc2c28a1f074206e46a4922b09fa12ac17e81b51ad203ac08f87d10fba06ec6818d0b811e05aa50fc74d0e9619443258585093606ec06a91211a961b2c3608a1e93ef19444fb91eb0ca2192c4fb849b01aa12541ca84ab0e9a1d2c36686c10e9244842058ae3158e15647358d0b065e0cd46bbc15d1ab1342e3a6874b224214447338831034235a41ab93c293ef16144fb83a18e9a1d2c1d049f78b0a48ac25586c10d9a0e5494986cb0c96467c09691db02ba148428e824d0876) (ReplayFast.packedGroup 6 0xf5e1eb971693ef1adcbee41f193ee02ec33e89f703e20b0423a87031af711c413583d71cad2fde503852093ef064c4fb461f9e123e847aa861f1f9927de0f889f7032e11dc27e8bf7037e254e23b89531b1d2fde5fb8d03a2a6436230fc61f115127de0f88d0313ee06c4288905321b2414c8a98d7a93ef064c0cb81f113ed3a9e38186bd21ea14826bdd081240e363a681c1f10cfa187406e8d03037e14442074d4da89a363a681c1f10cfa187406e819713ef13f44fb4bf7940a3eec76c8f771ff646145fb821c93ef34cc68189f71a9353e41e383fd1dd1340e5028f331db235247fd49f79e560ff47624715a0e23eec180906a8bef06fc2f9c9531a05103e4a98d7b1f5a41c2160c0d90c3907c6b65867d03e206f40d98095038201340b9817703120c7cb96867d0e420e443c387490e2a14d43958533009a0b046c5867d2ef2021c1108ccd05090b0602685210daa103c6f482c1239251ac195440f806207bcb3f8474863f036405d861c83e3064c0bc87030e4207c212ec5f31d4d07c629a872b0a66097418f89f7037e0384a1e847503e2142c50f85f7075650f46a641f1b206148404383d503e10c7e18f851303990c7e39085350e5614cc12e80e1039a013c28680872c2a19f41c8831f0c960a2218fc1771e0a07c212ecfb9235619f4390872b0e2a455c0378f75081e142c245831f0e9607c6037817302ea062401986d503e207bc12e5157a35614d425a84531c8a44e27dccfb923550c7e3c3874906d605cc0c48391063e1b527dcd2511eeb114c89c4f318aae324278ec67d22ad281676b8fb91e6228147ba4d7b9e3a3fd42418d7aa35719f43958721088a50cc8d581cd025a461e14182892316461cc2c80312cfd367e45480370fa21f544be828f078e4da46cf51ab8cfa0ec48abc72122ad45f64a98ffaa2b33da47958fb3205629148115157a6521e1a8a9d4f9078e5a8477450d99e565a84762439187221e1a27dc4fb0fd94356840907b88f641f283acf7f19213d4e33f96a11ea53c1e8d491ab11f53bfe77f867f1e0d41ce14b8295010d3a3e06180c91d1d082e105940c9f6b2e1c19c8b2a9e933d2486a4f4f9e9e3ed4b84802f07f141a6224853aa0cf03742d5861ca0bb2e9c1bd8b0693fb50fc4fe5053a3fa643a2efc2050bbd410e06380d31e6540ee064809e9d5b3ab422a976e9d5b05d4756826aa073066c667503781960334840501f88f6470280bc6572cb663da72bd717280e395a692c46b035d263e4c78d24a02b16842d5943c9ebb050c09e8f5c9fef10bc21490cc85bf0b7c96b4f81828605247c04f4989063d227f7c44508e90b8e171825528293fa60b0853a9fa7030c0648e929e5309ac79495c4871f0e3c39a4fbd9cce3ed423a81ab07f23d3c01797089f6b1b9ca0680f128b21cd27d8c47525f611c422a83f88c270ce43e386129f373e6c8434fad877a41aa7d4c6bb0da21b3c6b9498f819e263a7d3cfcf1f7619fc7e54f9ba0aa178c83e4d2983d234a2005c0c500153d9e11c905c9ecb1cd407882ec9b373d54b508f08863f0c7c1434ccf999e366a7b1ced91e1619fc7814f5b9eee3e8c33f8f9a9eb319e43bb4f4f8dd20b9c39a4f439e86438a7a5c6e5072220627a1d0850cfe43a278ad0851eee13c483b42d98daa1cd416c929e9dcf035c4964ee19ed20f1c7c04ea18c46021a748d1591ff53a262ae8557158939de0df848e9ccf5a5c0864dd1a26e09f407042f7ae5e5d14112827d01c23912118d14d04620bda449c8932c3103fe36886cf01fd35d66e491708b9303b4c1f42df8efe0b7c3a587150e4217240ad8e690a7601c4222846f0c9e09bc22c8455143a03c410180328b930b7c33c98af0e421c543978ee1034a17248f4826f2c2a0bd43fc45c985be09b2234c4690ca50b7e3bf82df0c921b0c3bc85c70b924adcb4b864f0cfa44eca25838d1aea09dc89c8ede85bf1dfc16f4a1f88820f64b3f42df85be1c8438a93672c2a1fe633c874b2faa5cd227dc425086641ea206c15503f10b7e33c913b0e9619f416f94850c390b7e39087150ef2287c395840d023e512c3bd872f22761d2c23a846f08ae114c22a95d7071a0e1c0d081a305be34cc1d88e9704d6025c6bb973104e21fe427d8ea107fa028c7a58f430f5e39dca1644fb9cce3a443f287e70f6e1fec4be87f11086028c6e884fb112a08e47444e9183ae12945498a97153a299c53d8a5315221b84c494e679d2216444ab47f99aee34cc74b87f91cce3c549f34ee1a276057ca1d4ec788ce194a750cea11dc113ee76e8ec709f63b9a16fc2df2bf600b4b7a4edf8c3a11ba766cedf08e93a9e7538ecd207209048344f359dfe0ff47a442df85be3aba206c40d1cd23cd27a6c4a3094e2a5279ac74b0ca611a40d34f298c920b7c1354f2584b238fa791c45308e53c8612582309cd70944a0a917f27ad34ce6998e6a883b10ec20e4a1f82aa287a78cc2b913c5005eae38017031d3c4633c82869e0b219c0968ef89e031ebcafb4edb8cae533c764c6dd31ed3afe0148eda9d2f00dc01d80351d2d3abeafd94151d5d3ab60b98205006535fe6bf8ebe9cd739ac7ac813f1ec53a9e7668eac9d433a847648ea71e0135fe0678d7e9d7f35fc06980cb1d7d3be6015972a863f07c418f82c09dbf11144824edb805a063a07fc0ff1ab5219e2e488669dab))) (q (q (ReplayFast.packedGroup 6 0x29e267cc90d2c1d0c86384874b02aa521c190812e99db2724bf490f9153d2fae0688bea865b1b4c1964965ad2e25921c7c425071d334e0dd8e4a85b3050c16c4cb9871a38220bec56302f927f696389fc968f196467c4af195e22d1a5fbc0c71cc528760a58e6492ff01144bf495b8afe256a502c23527e9278e3848d1493430df4b694953827651da255c13b0955244611a9670913b19b4c3f47f982a26522242d90d0909082e315820a8ee7116c676476da292278a3a9c4451221103e1c68dce87af03244d0438f819a1d4a170c6dd27290b66064971883031ba46f5417d8e9a5bea070c2e1159e2af42ad8aa4802f0b6499680e1002e1cbc39882d919a60604922877308ea61047a18fad0e521c0c238826b07ae3ee422a817d040a362a16cc0170e521cc439787030cfa103c3a684d9220a0b04a198e5705b20e3c76a86aa881f395c20780170e5e4b5a207c0170a66103c3b682e7295e1fe23b6c40f0302005c39785330eda3a047d687f9896a369a3b6c40f01c214d4a5880170e621cbc29987730eda3c248198fa1210a43a40648143048a3f348a98665091a10a486d47738e5214d4691831131551db60708535296206040d38533081e12d400b8fad1ad6567444e8086881f19f41608181002e1cbc070840e85c33a245518559155906066e8801682fb1c0c72082d8802f005c0cb816f0e0606040be818125ae005c0c0819d2fb2038400b81810e060b848fe876d096a14d42998fad010e2fdc791476d8cfa0b04207d1532fd227247448a8e831f340c6c74181802e19f43908ecd1cae1e1c3a5838d143903ce05c80fe802f005c99680f282fb35ec23a40f38a6a038407981e5002e11d40be86e90dce06020bec0170e0605f4bbf873482fb0e4c33e87870e4214d439580e101e6079403581932bca074400b8475248a610473384fd071a11c413584552b46287c1028d651b1633ac3b6839502fa063c7448f35140a3d4c77f418f94d229544458aac82fb2b3c52d888b14dd03ce00b972d002e11d49229841287a399c38180e10cfa03cc0d3817d031e1b9c39297171d223d0c77c836b0ee6162cbf4418f81c2005c7339841248a069c381941b070e063a0bec7030e421e1ca0d818f06d662ba079c0170e0603843728471071632e40d3401781c214d4a5881a70ff2395c0be9105002e1ae437380f306d612244a940f39df25c5c79140178ff205f425a910501c214d4a5881a70e0614cc39a9137002e0dacb804017896a19f400b8ef922ae5c5c079417d9cae1fe40708535296214cc33e84c9081e05f437486e730360606ad1826a82fb1c0c39a81a7030205f40358d3730ba5d4a69bd81b0d56527c26c874d2d2a0fd47208f28881f19f4a1982c101c214d4a5881a70ff234dc37486e71b360dac207864d0511103e239867d058214d4a5890f5081d366e75f8f1c9a6f038429a94b1034e1c0c1c38cb901c214d4a5881a70ff211cc77c87030e6a501c1354a1f8a6a287a3fcce570cfa0e4c3c3870326ce19f41c9878701c214d4a5887210e061fe40d34a1f809e62ac2868e4083e3193c3248d371f5103ce791943281c303840f882e70e5e1c74398872901e6334c922881881e703840f882e72e1203cc8c4871d0cfa287c160848d0a41287e07081f105ce46240ce8197038d03866cd81f101c203540d981b7009a058433e84fd0a661cbc38e87310e52021c1298a1f224e3d0c7ad8f6301ce023429f816b0fbe1f843e987b1115257c47e54a1f836e0b042468521143e3c8a6cdcd9b03e21cc47568e911eb6050c7a18d7f1ec6162c7a7c1d71e9754843f34ead81c219f418f4d9b8e5e07c2070c1f101c205842998d9b03b63564a1e82869b3707c4397853302c219f47ba80dd0eca536c23b8d9b1f5a541c043489d8e621c74791820b1f7103860d3889d01c207c40b085331ab20a0c0bc81f10e621cbc7a1871d037e3d2c7d684751d5a3ee27a5cdd103e122760f884450e521cc444e81cd025a541c8c3489d83e205841d5889d04d53b5618782829ba31cbc3b24d378a22127a251cea90cca3b521c8cfb71ee641e474e907e85c30b8435d875e85c31d247a541f1a382128c0ad81f10cfa11d492284412a4a6104381819d240e01341708f4f0e4a1c6440c86d30a1a362c17781c91ba207ca170c4412a4a1cac3908a1d05de0b841c88a1f1a6d481e0ce91fd038d1c663928718a383128c33e91fd063e47028fec38d231147060f884a3033a071a38cc71905c2206278ec21104d51d663ac86db30453b363a487031e96395eb4b9472894714d429984a31d9a3c740f884751cae06ec0db8bf72285454e7aa83fd1e11128e381853322a63b3478e81f102de069c8e090e300b23e8484b90851e123f8c6cd9043094657c401b8243028a48fa8e0c4751f5a39248ab9717005e00c4b7751578dce18ac39a51539e3a1d92766cf1d03e219f4222915729c6069c0af80dd010e454c0db8ecca2a707c48a9915708a6073c2889138a2af07c48ab81bb034d46ae9209562a2af3c740f8915308ee11140b7867d034e057c06e81b90eca366c7d680871d9b3b345fbc7031d4e1cd43158bbd17ed454e33e8f75034d436609d86649f735c5c50384db0a410f5e238820b07ad3eb64e589bb1426156c4f44f1dad963c727a9c4a51ea53dd62228f0581ba132272bc1f1034d) (ReplayFast.packedGroup 6 0x9dca4284fb99c65a84686431f8cfa001c222946d08a60c7c3c3401781c2005c3ae84a38cae596c47840558cfa001c222946d08a6144402a87493055015627d94b30cfa001c222946d08a60154af78787009e144406f84a3305513ee33e8007088a51b4229851130ed128e6db8da324aa383a02ac5110cfa001c222946d08a6015218fc74b1a6e4b0a02ac2772271005e32f865d15b9001e003864f2d2e11bc00b819b002e001cb4b86c30d9e0154c81841e80ab005c18f867d000e068c0d085330a6a1cbcb4b872b000a00ec27e88c9125e0b047268477046601546bc8cbd1b3a343c8098d8d1afa032c0a284fa80ab0014251842f1aba01541e38d191c02263c664405580aa28cc5158de689470154002803b1a56397c0a184a2925f001c33e80170c921b0c02781a30b8e1b242e581f11ada50cc675939e91cb013c09481c31ad9006e22286c30d7614d400d8734863f005c00381a1063e066c27e8d6f19c236841d08d4e863f001c18f80170342001401d969709fa23240d18df31d0636846968e61019e24bc7fb814309f50c7e00b819b063d107e361864f0d9e1b2429081a308de33147d4431f8cfa005c00394f70892650489b85c50c92239439881a31c1a37646dd8d6f083e34b2003c0170342001a17bc4252375063e0478bea800f005c0cd82f70a22001c395818f063e408c76280731e550c7e0c782f70a22001c398872b063d0da61e9842308050c7e6a48d4c831f063c17b80070e621cac0e1917d000e063c17b81c3002e068c33e831f0e561cc47c0894721023f5c1b48ed885ef005c0cd82f6891316440eb43218fca1f9c3e7897d064257dc3328f1286433a6c4548ea285ef001c0c7801703461cc4395867d09fa071c18f8d331afe0c8417b859103ae1f943f387cf12fa12247708f76891322a47d295f11d450c867818fcb20560e847f04231909a100a0c7c23109120c8400380170aca14d4726872b0e6219f42248631031e4c5c4e44489802e08c4235867d000e068c0cd84670e4a1cc43958255049e50cc67c8d23143e122404d4d239bb635c46978e0f083e36f267cc0070e5619f4118943308ee1cc40c794330e06123429086cb09113366229809685ef3da47628fd505ee3eca315c38d22fd08c600380170c561444ad787030e561c94118856519d918ae003872b002e1c0c1908fb90aca5f0c2344321802e001c395862b0a6a0c843988cd90aca11a266cce4d08ee063a190c0170aca001c1908cd8931f012c4c74cf3894a243a66cc72b08d34b1c6764321800e18ac23b80070e621cac0c780070a6a11240268cd9010d08c61908774800f005c0d08231002e11a428880071d2211ac67990131d8a40d4811901b1e56120c8e18f0099e73a4433e82c108ee404c76290351ff6408c80d80cb238632fe3d780a29467050c0a48f7089f7012c3cf80691086215c27d4a2b80963a5c8a5879f094625f404f8ed08947012c6a140078cfa14cc00b84a30462068c2358e9708d2144429a80071eee3b6483e90771d7a050c064804b1a9a0b047268477046614ba003c1a308d6144429a80071e163e8c86e90d30286012c2118a2b046639341fe8f569457033c89e498f82860a3c1eb400788d6047c0d1819b000d13ee1e994310805001e74b8511000e050c7c08f5f1a5e3a6c7ca8f991a46558c1e995bd0f5e3dbc42297ae800f09142888ff7019e14d429984fd000e012ca1687950f5e0f1c1df8a2b01463b3c6718ee91dee348cae08d58800f3fdc7ef8efd219a558c1eb87af0092001c02c884520c63934bd782492099128e11884690a22005c0d184fd1b2e3d6c0a18f631afe263c251908121aa164427d498fa1ca43742c895c88947091433f8de321ad11a600b819b002e08c40d184fd08d23ecc33e8e9109463adc7e88f6111521f443ea897d10a6558405f898f0c3a11ac23b848d1fe6117c7fa44a39faa3b140658ec505ee3da2234c2310cfa005c23484fd094602fc06480cf131e18747518eab08ee123423580eb1da63a5476844a3802e068c25184688ccb1f943f387cf12fa4ffc08c446988d23d8a251c5350a6613f45198ea31db23ac409e867d01d654cc3ea87bd051e3a6c7858665112a10a474984a31df928ce29a853309fa28cc65f83a11fad32fe27e83a1027a19f41478fe51ebe19941fe84291e2e128c7ef4a339f4a3d74ab187ab0f6e1ebc01a867d1f9e3eec122942d1f92202478984a3891a0b02234ce9109fa449c7d383a1827a03ac1c8d1ab023108c600b81a107425b2c11843698b2254ea17bc8a92482558212ec0eb2a6508c61d0874b0e4214d41189731315508c61d0874b1466005c6bf81a30e421cbc29a853309fa369c3b782f72e5e0da41c88f4d08d208cc828825d075a08c2234cd33197e128a12ec46904b932fe2c8890919f10e466998d7f072232fc1478cf31d52407474e90288723364c1c84cf39a6632fc1e38d9f1ef90da622991b885ef0e8400b87211466068c0cd8da70ede142c1b4838d0a16014c3a585350e0614cc17b8ceb19e6465a17bc74b10ce0bdca4284189b4f1c0cbc14d9b87c64d0a6bdd8211bdd28ce00b83a10e9628cc33b8ec694670e8433e82c11af628ca50fc50d0a220f8450f4d7b802e119c1d0874b1a6f1dbc3294d15950215c453d475da56a2b8a1d0c0170eba0e82681ca670af2)) (q (ReplayFast.packedGroup 6 0x1e94c8690728f4b1e94059800706f2089c55547a5ad9602ca38cc04f053b0a7449640b381661a7614c801a8543235463b429f853e0a8404340b38726001c00d80b30a6a14cc48d90728167006c29a8533000e02cc4e390728167006c059866d8a66598429a90728167001c1bc80b3191e27d46468bcb0db663045bd8e13002d02ce00387490ae6288200dc01b016619ae3be94be816702cc00396f300350c7e3be928681670e1c1c9801b0a6a001c059831f0cda2aac335877d0d321a7447e87188cdb006c8f980b30036001c1bc822685130eb4a534227a5762b7c54482272e6229d2113d3d5119a2b0c15486db099e15c49a58a9b15b24b0c395937681675b2c00dc31f0036251c4e280b3154615fc3d28a8e8167089c1c58947003627146008abd0a6a14cc1bc8ac527aa231c8788c4b152619b49018ac1239e0e541cd8a6d05120a140598223003930064a3801b138a15cc2bf87a51529089e00d8c01044e2a9463bc5731545089e60089470036259c46a8227157930263318c78844f14d41bc857f044d23561bc857318962b145498a8127aa480c1cc88c711aa2b02600c01b128e27164e287a5153d27164e28ad091a31b74587401b870e006a2cdc0af0511006e4a38967128e006ca6d859b11a230c43d2857f17d1234646887a50af22f9c2ac8bee935b0e3458648d18af223444d6908f0ae626dc5f38e1316b926b63d28b9a91a31e945f7459b988a30ec2b887a517e1006ea6d89470a6a0de400d859b11a2089e3d28c1118022e8436d855b26e60e6401e88c7169e43c48e782271819234629a83790f4a15cc6048b9f0db64f541cc803d118e2d3487891cf180a089e03b86690c36089c72284c70d351e96948872b2ff9166e00d89470b36199c29a853306f215fc63e89e9178a1b6c01e8b75135a15544d487a511a231da3d2c39918fa337442c87a4935b00f45ba895d0de6216463c48d1841623424d4c6252926131c23448d1810e131c3ccd43d0d35166e2bc801b928e33143958cf300365ff4609401b99e6331439589470a6a14cc003852319f20de4bfe8c0b184a133c00d86db27aa366c57c401b86f2006c34d864d0cda11bc61283e31991006e1bc84a10966131c61289a9135a26bc60d80870db64f54119801b11a20f9c3cc859b03aa074c89e9455198e3b5c23397e099e7251c1bc852319e6328c5ec8c7f0db6133c2ad9373119a219440a84f707c62be4337838d165609ac15381f50c560b4414283ab1f6933ce662872b128e14d42998cf30416346426385711402021a679c947198a1cac6798d198cde1a6a67cc55d1e6133ce345857106f2324436d93d5119a20541c68b2304d607d431593d9050a0eac6794cc5928e331467c9291182533e666289470a6a0de42919291181630944d784cf0aae1b6c9ea88cd10ca13dc1f18cf92926498a67cc4c728ea1a72662c9470a6a14cc6629263143618bca498e49098e5de2662ccc5128d33ce2b88b7e998b0de429a8523245218946624ce1869e021a662cce10bfe524c263869d28ea0f8c6624ce18ae22802662c477198a32a46428cc98db6006a662c571168e324265ed4930d3132ceb308de49467185c08f498f825a263a510c0172566313c64784cf1441251e4a383930f0d28ae1538744928f0e1c18f8007128e27265618ae10ae62b324a3d11d000e1d244e48007128e001c00b8a2b1796323c4fa908f1c262dea515c007002e4acc2678a211423187c2b98a11211e384c5c14a218db60de46508be127aa233452485fd1c26525c50fd8c5172d2726c348c4e928f156c2ae8c7a802f251c00b498f8756529a4a3c92f0ae615fc607492f994215c46114017991e005c63d461f97aa187c5f04749b0ce32ba38cc4c72925187e2b98bca83e315cc561401b8aba133c27b8865119a15c469c8c1a802f15e46034007802e12f400380df088a005c33e800507c6241400380170cfa111436186cf28da006cc8195ef0d92066c0d1827703e1006e003801704ca006c33e994480371a4c00283e3194e1a4c2e285c70d76006c46480531966288200bc393002d11a638c8470864301347734017802e187c00340178642005ca104321802e510419080e10e920c8423447498cfa1e1c33c85350a661cac19080070e925bc483947498cfa1e1c146837904e25d14497874920e633cc47c492f8cba198454c474989462a745628571159d0c8600383210c3f013429a853320e50c86a6d8017000e19f449787490642036c0af819d199a11d42208e7d0516057c220870301b639f427e87f91f723a9cb8a892d23023eb430f47498cfa251a38cc4552eb90c860038017125e0a341909251311a0de40e6874920a604b41c68c13169e2c0c32f90f2864324bc00b8749000e13f46bb943d08ea09c43818719037e065c7dc9715230245647ae83208e331c0c23a8441248a069c0e38fbd0a1a1c62190c32103ad251eb658786925f06840cd81c70a6605540279073000d1d7626c980c8c3f3d5486d90e308fa187a3a4d91b0b12162c815431f89b2115cc0640178726005a02ac2790ca5005e33e8007088a51b4aed8055063e57bc25087490eba0de400b48c98e0614d43a9475d84e647323a4d5db2bde114c00383793012005e146801680ab19f4003844528da0c7c02a80bb3006073a18fc67d000e1114a368477063e) (ReplayFast.packedGroup 6 0x3d12756cea12e253aae21884a924663a5a754c24506b13a9e29a8533010d31561cd86f718aa62d2750c6211d413a8e81f8f6d058e3de274ecb5f0736311274dc24d23153a5e218852c9d2b163c2c690069d2301f48494e8982a252226cccd992b9520b637184cd10593a1687e90a09d0718046424e6792163212314c6e70c524bd2732c4ff0a0e3f02731ce630afe15f45fd4e63980e160462c4411812230ea03ac6fd00e908b638797c52b7610441164e618cea59ba72fc09117e1395e9b78b0c9c831ba47204e4ba87a11d48e392da844b089431197129c83302439b4e2b82a65222706c39b1679232e437852c8d67084ca1445418d4a0e642a088cb231e1aca704c8cf111e225c37985e708f6617a703d0a50a023efa700c1f52819374630b8dd1262537fe14697369bd7083cb85459b8cea166a5d8c6db0db22ec2359c6b32ec937963399712874b1b1c39b41ff83fe0e94c4789db1c0d1186231846113b600ca0c6c395031a538c6f24c7798ee42c26f3ce5d1fcd378e154986522191ea626687a89bb31b748b548d18db623426e8d30b023d373e38086e7297511b634b846c9b7b1bf415488b89b7319bc92d4c0f8af6303a228ca3f2139061e36786c30da2061c2284da799760ce4a1a433f8c920cfc24f46978c9a1a5a6cfc6e922e21b1c39a4d9d8d7a1b1439a4d9b8472090c82a4d979fa603047954d9391e24dcc5554d7f84a60caa6bcc243048a422a03dc08300f613224e2c9c51aef0df41c08a509a6f35dc8708d369aef438481741718fb605c26b9c08d011e3a4a6b7cd592c59357606e914e9a9b4c2c8b784729a931c1438c4d43888644da015c96f0056585a69cc83d0f0d1c6e393871b0da934de2c6902a9a671c5c39181532bb134aec80906f077241c2693c6950f0d348e1808d269a330aac8b84cf989fe109c2964ce199c23e22679cf392d423baa670cf8709d613b47c246a98dba0a9c3544cc99f1e42da663c4f11f39331678f80c11d711b068738fcd0a06436a197c6c10d9a0cba65ec11f04211c7e21f84728e271c7c38986d487b71c041ed4c018e0a39d2508c6dd0db62c4a4e7c22f06551c6637494b887c310fc21c83e084030804179469f8d3e3002335c83d0cd51a6e4e787188cd71a6c717869b142219aa629c6db31ed19ae62992b90f0e19ac55990b1035e5b7463bc5011f85314e95c878711912716545837b14c1164e2c99918919327144644c4b840a242a604c35119c1300e35e86c50e653006600858f0b22437a600d02d0b1a409a510c4c70982021a508c1790355165e12288a68b27165c81785932055271e3a691d88d3f161c2c5858920491a6e34d81ab02ee44b234dc69b0d3e3dfc4e38c74939f161c2c59008938f15bc83a49c58b0e162c817469f8d361a7c4d4c8e122b52326819858f21cd1a7e34f837d0e3342bc2c7900a8d3f15742ac8c3b0aba15642bb8c268d371a6c742469d8186300c9df469b8d361a7c34e871921661e1c4648c6518fe135462286db0b662e1cbd88ce9128d232684788c918a62dd437a97b112ba186c60448c9a11e42cc71586e9225a28ec2be8b692f621c14157936b19d20954316861b0d1e4b4c6ff47199d0a36e44648719177523264648c530d4a30c436d85b316ea5ec49b68ce90f0e251e31689a89193156c464492db12a30f234ec69d0d3e42cc472d2b90f0d1a7634f869d17ae1d265e2855b175d1a7634e8c63165231f465186f509aa0a9c1cc86430dc6310a34ec69d0ab61d24464c57d18511a7634e8b188e93156c62247198afa2f1234fc69b06fa3a1234ecc53144a31fa34dc8e117b119b6c0997eb0fc919aec0b8a828c7b5f9c5e2461f969e15fc5ba44e78d16194a20fc3ab06550a8606c89ce853b2f541cc8ca0844f1124222869a83131124222869e81ff11047f74099800a10bc2118e5e80371c44bf94017803655f400b401b802e1b3c3819903002e006c29984e68037005c1138099003614cc00b9525053a1df4be397e90a66005ca92819b0342068c36786d10d921aec381818901fe02d46b941898b9623940e5869c813314cc00b952501321594a394099870e006c00b8189083e1df415080988313006c3358017013214cc20f818909cf5494a3941898e5e005c38186cf3206006c29995250da215540c497c7233e15e42b9873d173e423c5a6441f8e06005c3679903053b006c29980172a4a192432786bb0a6a11bc26388c91979006e1c380170036159424e42278aca139a00dc0170b8a171c003801b1882327c64c8c9317aa1b6c32c96f331b2026200dc01b000e0de455582271391006e29980172a4a19243678703000e006cc8198af28e606260c488e5083d006e2e38099292e1d24379866330d262dc30f4017802e19b400d40b38dee0e6c152863c802f0e1c0598703002e006c29a8533125a1b943c08719121e0a7238cc017125a1f2c0cd801b034214d438185330dca1e041908719038d08b61168032925b006c00b80b323e627144a39203125a284c50d8977141a1bcc7cb49c58a6a14cc7d6829e928f02cc00b91f3128e286c4f4857f132d251e00b801b125b14d4299829e802f02cc0038acd000e02cc620839318f6327c2ad96f31942284400b48d5877a431a3d2d0db2946419234ec04f0a1a144409491dc81670e1c34e80b3174602cc00d85350a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a427694029cf7575c8534daf872e36ba732c6ff30f538d677982d91f15365638286e91ac6529a4add6531b2a594c4ad857d152138ae9a894d122e138361cc8e0c9c4b329c962921a9be70e6c53648bd84060bca0e5c8bd0da61c4409683ab039637ca705d6e71679381e0a1960e9be7362c11483349bcf0e34a5b4dd782f63a926b3c6732636533420a931509ba359a6e0c6dd14a936fe3818d8b18d936ee1cc837b2031208e4118ed888b7116c6f34daf86fa113a6d0ce651c0d36564ad8a929b1b17fc76d4d8781b24b72287c57f15390016002850e9b0700147444d7d800a38aa38dc0050e3534ce0028d329af7001482b4d49800a3522389c0050e25139e00284e6938f00144e34719800a1c626b6c00529cd015600280549ac70014aec4d5b800a3d926a7c0051e31353600290589a7f00148c14d3b800a43ba698c005234934b600291b09033001440c493d800a24f24dcc005137127ce00289f29a130014684476d800a1db2150c005054134a60029408924b001449246ab800a1aaa68ec0053155343e00291ca99ff0014c474cfd800a5fc2672c0052fa93356002948499a70014bb04cab800a457a653c0052fc131b60028ce484f7001413d4b6d800a506a596c0052c69124e002849294870014b0642eb800a0baa186c00506190bb600282ec944f0014b0d468d800a1a32501c00529f9260e002948692630014a4740f1800a03c2482c0052041194e00286528dab001436a47618cae617a368c66314291ace46390f1119e225cbce91cf117e0e5435946cf87a6100a361d0f10d251aee33793a28d532234b094693a11e633a327cab90afa2b12324c39915011876a13870a8b97024461745c58db65fd21d2c6bf0749166e37a8ab48a830244557452f86fe1aa2293c37d0a8112f6bdf8d4c861f1b4c6bd4231861e08c224ec74d2d290cfe14b859a803704b400d410d81060432079c53301e50cb6362832c862f16aca5942258cea089217dc0452c110bd6c8191c880f3052c03c42cd806e0c5a118c24b2369061e21e8b6c830b15a4498410d810a3aca079cebf222d026601c8d28808708c43ca400f81be11146db4005800a0f8c3278473001e026402185a100e21b0c367990322d9026624e800f034212f479480990086014c02680710c92193c1368695093e51b204cc00507c651cc36186bb0e66003c0d0852680871274021800f033e026436891712afd010e00784bd01ba02640ae8043088a021c4508e988087003c25e85a50c921aec6ae8195033e010c6699657315e061c51d4099801e00141f1864f24ed010e361864f0b964a946ad8da51b7e0cfa007c00500760bec4c182cd0b8a1cac0798071009e010c028805300d601b40078d3b0ec2026425e86950b52187489e84770a5e3352079c0f305f604342e28983000a0f8c0c2844501be1a54482418599fa03ce17a82cd01e606643498cdf030a35b23b0c761048e08ec6e047619c1608e46eb4185930603cc166827703091a4e4c1955f0d250bd6166898305ea1a4e079826e830b06146c38d7d076a360a086c2fb0b8a00141f1859f021917164c186c30d760b3439a869309790b3616680f32a210b3607981af13060b3416182fb0e5e095c00283e30c9e53a400283e30c9e11bc22288ed0b3a3fa427e8d2d30e2353a166c98305f60584976955f01e61cbc39897110d761d8400283e30b8a38d46968dbb194e280c1668b2c93070bec4c180f30e5e32aa4c1c0f3144e3682079c0f3093904362d4810c8d9316042be899281e7068c07940178a62005a079c2fb0d861aec4c184bd0b3a111400b86c90d261cd434a946d0336642429d815501e51b2617d84bd0b3a005c521872b04d6512c00283e30d861b3c36485c50d760e347574a43a9fe260e17d84bd0b3a11142e3c0171fd1149e25e869304d90bee17d8d63097a290c349825504d50bee24e8527093a171c0028d95085a39ec68782fb097a066c137957f2a92562c1a88d8d1b5e45cc69845c7aafa33fc39682fb097a3ca436885c70b96066c7128d2704de55fcaa4976b2b160d44a788daf2a5a260c68e8df32b1e31b268ecd1d18c60df45dd4d1d9a3a3c8c0728d3e9c4b0bec0cd826c9be7163c7124cff8d861aec39984bd0d260bec0cd8a27944e37ca17dc1a70ada0bea513c3c51c690bee0d284bd1e521b0c3248a271e86095c6938779071a0eb478582fa944f12f479486c30c921b3c2e285c70d761ccc513869304b64bbc9928cff252223b4a9692d514753d0e1c6950504d53ca625e800507c61b0c32786bb1e523d0c39b4f29897a00141f1864f1e523d0e2d184729e6b0b9ca574f31838e240a794c4bd0d8617142e386bb0e66289c26192ee9e470014712924b1a393c7627592429e1701b41a942fb8d861b2417d82771f5139ee00283e31cf53c0612a99249dff09541794d3b9a7635f409f8d309a7704f40a48d3a9dfb43042cc90c49df34e5c4a94d9b9b36400a774d7a30ebd3b9e35f911b2b793b86be996c092bf1c0c28d8ebf0a3a014c88b895e9daf08ec04e4ed5818a4852768ced121013b4e5e5857f17493b4683e8f3320ee3fe47eb4ecf848e3d9a766d7fd08d658f48c04e959d2a42a26c8c51b00a63642763ca0721ea2c148c095991b9d3afe35b86bd0a393af60638eb789024efa287c50f24f53ac67a4847b0902) (q (ReplayFast.packedGroup 6 0x4214841814b154a3eec2808ed9188b0324332821c954b4214841859517fa37dc07a8aa51eee4d44b6e814f1db21c4427e80c900f2109c83e85150e32044a552c1d10b6a2ff484290830b2a13b45524bfda10a420c2ca814b1db203240eb87e712fa2ff4afb8f3298874c2c83e4bfd837a3eec2808664948f23948428a471f7624dc0de8f330b162ff43f287b7014e022c76c4bfd83ae050c69581971eed291e0b08173022628be09e90851eee162cb5481d71e2a1f943e7918509fa141c65a907c8c2318443f249bba10a420c2ca81bd1e66030c03c49b981a2030c8408e4d1e65241611d827d84fa4152472c0c91db1105e6fb814b029204f40a1908320d63eec7bb83dba6a203b4b6e831d0622335c28686d486df333c49b8d2a857b410c75b429b8a02291a0f3c25b1aa506162c5981282f739ccabc8e5881470e1c6da818506de343c014947102ee05ec482805f0146479c3a781e708ce3a940d793d3062e484434a876501c25ffc7d0909721660b2452a41e7870e06141b78d0f28e205dc02f80a304de08148f381e7035e11a4041920c83cf0e1c0c2947102ee00a48f3874f137209bc6da836f1a1e05ec482805f0896058c102856d057a0a6c68781e686e70b24b26429b870e0a6c1ed42bd870e0614a3881770052479c0ca817b06de24142b68db500be112c0b182bd04de08141ed83731a1e34dc0b092ed2d1233b21edc041159e296c55e8ac90cb20e043c14373874e0e1c472429b91ca5a2414d8a9d0ae22b1214dc37313760e0419c829a86e729642b88a5283cf4b5467640a3870e51c48f3826f040a05ec0cc811302b25694b84808308ea51b4a7586950e75017e0c28029070e51c40bb817b06de241468791e70e9e26e415e826f03da08140f3803104a236d42c2856906e65c8c8c4811302b25694b848083027211d426184170c620f6c2f084fd145e017c0648f4e80bf017c8008ffd1e3e33147ff8f1d01164f9c436405f80be028c7938faf1fda57dc18182392f421eba051c52d00ce018421680a31fd63eac3d783032f41017e439886d100625f405195f700be3c6cc178f0e945f04e42c28a2f1d863aec74f8ec11d6a3ae478e985b03ed28be7458a2f07863a3c7768ef11dde3b2c01d84eb085a08e49c34a2f9dba3b947468ee309d610b40618bfc882f020c5178417269a121a517c3a70a36256a1b9c38704de06141b78d0f057a51c40bb91e704a236d40f08de1074e078c0f0838704de479c128856908ea2c140bd9711025e59ac4ad436f870e06148f3827905790afe13c91e6830b06140bdc2bf02f64cda0c2c3871b9a479c3a7818500aa0dca0c2c38727b606146e691e70e9e05fc01992b919aa01541fa836f08de1afc5174185870e37348d0826f23ce09440c2856903c261640d583f51bad282e6a286251415310606897aa987f005c904450b8a164b6261ec4ed0a5130c603081d6985345340f6918b2cdd2fa61ab8e4e975f03ac182811696bf3cbc1818f12961f10fcc0d49bf930645ea4ddca6d0ae2299a4a5c53105bd24b62b485b491a3119c65348afa546358a3c0c48105b11b9677c88a88bb7013c9584207a6da3554780936a80832a9402098a1175d01060208781188501061038b5f1e8a31140208c412dce2374447865f0dca2c3c2ed8d071bce30f23c0c6e506662c3a377d6cb05bd081e10385ff008231043778c3d0c021e02377c2070bfe1b9449f8b0e840f2a9410389bf2f963c8c6184207840e1b941c68b0e840f31143728b0f06925d443728b0f055e0bcc0fa804118820e642ed88fb1e0e22bc350887f0ba64b9461e4041808231143be82071549196e6aa937d26da18b4a504207808250fc6224041853201041be83990cb61b94587838d040d196e30d8625187e337461e42078cde1b9458782070cb62d7c11397b08cb701043728b0f1a0e1bbc61e42078cb6010455286e5161e26ec496820716be39246838c3d041a242a32dc39900820df43728b0f066e0d244688b5f187e1bdc32d8de2840f2a943728b0f19be24b41038b5e925b33a4bd8801b0a75081e55286e5161e26ec8478d070aaa30f4c21820691a31da402086e5161e0d2474e8cdd125901063728b0f0082310a3c0d427187d1b963728f45188a1e0488e8c428f031e04620837b28563d2455247818dca447462182c311a219f41bd82a70bb6529446688c711a62054899879b0f022d7c1cb833922564d049ec82d31e860f223c0c37b0586234437285db116631141cc927d2d091b9616185db1e8a31143c086e506f60e6462188d1211249f4b4347819e8a1e1c372c7811e8a1b946228c410cbe0e641bd8aa5054e252c618857d18522fa41d58b5f21e60ce4a6e829118aa237c84a879b2ed92fa67a28c4507320dec55289bb0afe2fa4709969316be084c37b83391bc53d2632f83990bb6233c463888f21e232ec8e78b5f055a30fa7a2caa52f961bfc618979f1e453d0e11e80cf0526505ca024f298e061aaa791cbe90afe31142bd98ec98a70df46294f19a246328a785c3fd1de5072e29881dd039538ae26c892921ed08b6be2805304590e2e353836087130e2c1c44137826e03dc7154eb38dca4ca2757c17929951ea6157936d1aaa4a3c83446f98b7e1be43d488c2917b0acc45e4ea588ca194a4cec0c708fa267274cc555222a0382744c14101ca) (ReplayFast.packedGroup 6 0x3e6c7108483235a101245ac14b086a163cb07485da0e20c447fd8ed90192094c81e803900fa02140408d5920aa07a4024825b210e08cc0858df710ba3eec09e8305042e1fec40187950fae10d42179575210641dc4b18f7690bb08cc03e80850102356412d8253207a41540f4803906223fec76c907110ba3ccc0de8fd7116a052c0a190831eee03b471087af0ffe085c10c82fd02123e6a45ac23300fa02140408d5904b6094c81e905503d200e41888ffb20e2217479981bd1fae032484388b50f5e558a45ac0490ffe1e8ca168217043210d483e82fd0bc2106c841485d8192415402490870116029c3dd87ff042e086417e83050bc23e6c7dd841b2106052cc2b4311862220ee0d98f3307fa3b62188c491015a3eec03e80850102356482a8fd71df606740d08f771db2421409d808d062214fc799816b03761f7c83887d3175d12460568fbb01d603942488fd688733ddc2108445087e10e48419077314641f40a383d3090613fc1ff9401109d1076381873721ea22d21b6c2c920dd0d5e7eb82e78a7e05aa14dd06f03424212056c1510216253405681b9296242046c784811e6502b6085894d1e660a6c7bb815120e20b9c0d88fd701ce023c0ed831120de0d5c0b487df0fc21f1c3de8bf320d602b42408483210241f421c8d5905050b9e085894d1e66054417343119fae023c07381a11db2421429f816b146e1f82173c1e5017e3b64045836c85370a6c8358df701da054417381b924424d448bb8d4d064a3b6484190551b3605340248035037205440858d4b296202fc06a90811e6649bcafb42e7a0e20a6c835819d076a41ba14dcdf703223f5c076810b1b5a41c414d935107b6067c0ce831121064214837837106ae161c541429b81da36b483881911fae06dc799819f033a421476c906f0a7e03041ab816d0fc21ef4376410b85363eec08582e72106051c7bb80ed029a41ac0a58ffb28b2067413342e782160a6c7dd8df7083a3fec0a4814320d63ddc076899d021610747fd814920d60a6c7dd81431eee03b4911918905ce34aa20ec1dd0ad2421420e8fd70a7e16ac840829b1f7620ec0b7851120fa11ec50b483b883a15a48428fd70a7e042c09c829b1f7604c4071883a883b107442e8ffa883b107427e829b1f7603d408580650ad237dc0a48143082e26ec8358f77133b144c442c50d05d92176085829b1f7606444188f771e663b640a390830b56577c840441d85363eec07a810b027215a44b581f902623fec2da85b7029241ac1a48a46821715a414d8fbb0b0a37dc085908302aa21747fd88851fae16dc4ce8f330186604c3f287b7198a06fc68581f9015611dc241907d083a575c38783dd0e32291c2f94d0b85363eec4428fd7198a06fc42e8ffb0ad2042c84185850b6e267479998130fca1edc061925120fa120c0554cc585363eec0859083110a3f5c2b4885d1ff616142db899d1e66604c3f287b701ea51e483e8483187b577476c499d81b212c4b3d488590ba34dc7fd485d83ba042c84185ab21020a6c7dd8c3d0a2241f423d84250ad242142c288850a7e3f5c4ce96431e66410c2548d4510b92216085908305363eec61e851109fa33144428fd6933b20c424b48858b56420483e847b084a0a6c7dd85850b0622144ce8f3301aa56bcb3d4cc58216420c2d5908105363eec61e851120fa11ec2b4816302de285e50b8a92987b042c84185ab05363eec2b4908512d63f5c29f8c3d1eee039c41d4c3d85363eec0ee96dc821715a40858f770a463312525c447226d042e29185690b6a042c2b4908509da148c14d8fbb009e16142d891d5210e10d468584fd2b3e30f47eb887310da03d40d888030f8a4bc452582fd20aa08eca2381069a17421c21a80dd0ad2421414d8fbb0b0a25ac7eb93b901ce14fcacf87c309fe1f6c83e84391ce606dc6854e7382a6535409a802f063a35ba085c569210a13b48358e7327723f5c746810b0592064c8374e8d8ad23a2e29185b49ce741ac7398ed89a17342c7994e738ad2421427685850f9a21d4b3387c50fce1f243fa829b1f7639cc74580610192030461e8ffb1e6613f40db802b09fe41f2745d08705363eec2c281d71ff6111c0a880dd12f644dc12a9055207a0b2c9d34e738a4615a42d84e59848e02726f3c1a31a55063e0a1818e904706644118fd685370a6c2b48de68537396414d8fd701d639cc2d090830a0218e43e8897d1db240dcab04e73a10a0a6c7eb80eb1cb214fc41dccd71db10a6e14d849183223dda14dc4911e660a6c09d80e51ce5124614d8e5921021614b218ed908ee064481b8f7702760394248907d084a12a441d81068923590c2488e59032a11c214dce59032a0a6cb969642853706447bb8e5921023ccc8218a4520fa0a6c83b81911eee065484284ed2106110472c83d51d1613f4b1b95d69d1706447bb8f33115235143e8429b87c6064414d98a30b423c5214dc1911eee039409d8e59210216147458ed9206e459484285a10536420a745c4772c863ccc739ced9271e57da72cc5ab210614042d290851cb23a247bb4e598b5616946624e4f83223f5a6f3cffb210a3b647a5821c812b0254246918112de4c2c0e08173290237a26ebc13d210a06146dac7e71a8b25f4afb8ed89a6f1614687d53b1db1335e81b93e4998b16d40ce826c841b0fe41068e6c954b))) (q (ReplayFast.packedGroup 6 0x6160528ffb1db22cc40c2427d82da420c21880a51ff6166476c80c900223eec2808078830b02947fd8ed901921f9c0b6908300223eec09e858f03ad05b60528ffb02da06142c89080830b05b405281851e660c44726815b02c217cc0088fbb030a3ccc0528ffb03823f5c76c956306e61eba0b6c0111f760614799831102da4204726815b02c23ddc835836d111255d4838830304f90db60528ffb0f9e1f9447280111f7602944998ffa82db02947fd80111f7604f4068816d1eee24dc0088fbb02da3ddc0528ffb01a20614799836d038241c41de906b02c204f4085850720fa075c21d861086db00447dd816d1eee02947fd80d102163f5c9c195a1137a57a483e84fd08763fa419c906a82db061479980a51ff605b47eb81c10b9d05b60528ffb00223eec09e8d0e8023061479981bd1fae02940e1836d1eee0fa47fd814f0622393484085910ebe421429f89b920e2042c6fb8ed92a76335c03281492ac6004483587af0f561ed44b188450fb6218c41a907702da12a42af83b907d60d7423f84790d5d1d7e6f38ffa87d3061479981bd1fae02947fd908302960fa221cc4ff00f10db60528ffb11ca0db40c28f33014a3fec0a181c30622075c2f9858f0b22054c8418e4d21010db61b687e687d3163c687436d830a3ccc0de80a51ff625f4713418588720db47eb80a51ff6030c0c281bf1f760fa40cd8197210a3ddc76c858b2d520b6478a84770906005c62143e9814a3fec1b68fd7030a06fc7dd813d0872030c085875f03323ddc76c808b17d6420422283e91fd213f49f491848ebf02947fd836d1fae06140df8dd71f7506161b68fd7014a3fec0c285cf832e34aa0c2cf771b6a02947fd814306da3f5c0c285cf1a5517de4548f76887302947fd90830296163c3d68ed887d302946674373814a3fec7bb814302161f1c3e9940529ea0974141852505860ce427e82fd210641ac0b088c50a750db60528ffb112a1ee44be80c32ac23b6214dc15913810a0e09e93c0814b02b47dd83110506420c0af883b1fae0294799804d01aa39347228087210241f4220850720ee58ec41f885711061f641f488a9286d02961419083015a3eec18880a50a0e41f4029843b1c910296052883b0506420c14d8445088210ec768429b8622392441d80ad1f763f5c07582832106042c029907d09061ef43ea88a912fe3ddc8358fe9015a014c4fb883b1fae042c0cf908502de14fc4f4875f13950a0e14d8fd703220764141429b815a3eec28080eb0c720a6c3e843578a0216344584283836a06cc79980ad1f760c447bb80e511ee420406e84391c0a0a0a188c311015a0dca188c5f710ba3ddc188836d210605341ab8fd7036a06fc0e08ffb1f763ccc280858f018624de926918490bb0db41ab8fd710ba3fec0cc8bfc90bb0d5c72743d785861b921b6ced907ae0c441b685111f760dcc09f885c86e73eec1ab8fd706220cdc0da819103261c547bb837320dd21761eb836d0a223eec1ab8fd706220cdc0408ffb019221740e08f3301162fac8408ccf0336065c517436d8216512a1abc3d7062202140858357126e3fec0568fbb027e0db40cf8ed9210a02344ce916f1cd211ca4cec4fd0a7e4faa49bc35706220cdc08581d1126d0db60858f77289613f400b836d30e10d5e1889083029a0d5c7dd8ed9015a3fec2c7953a86af0c4484183571ff6267418883571ff61f4450e435781d6053414d87d11a250a6e4be87dd1db257dc79981bb20e202b47dd849102c602341ab8be9053526ee0468d6092ff02b47dd813f0a0e046242ec1d10bef0c4419b85f287af0c4419b83d710ba02b44bf85f71fad25fe0568ffb06220524842858b015a343c7fd4969809600ec211960e90bb0f5c83e885d1ff625a47eb8fbb12fe09743e8899d92fa38824bfcfbb021613f4281944b210525a67dd8ffb062204fc19b850712d23ccc0e085f292d3421406181850cca3b6242ec3111f7604fc83e833710ba3ccc4b48fd7036a1c542838483023a1f543dec7bd187925a642e83d7210a41f4799808f06223eec09f8d6090bb0c447dd813f07ae421483e8337037606cc38a8fd70a0e03ac08e87d10fba3b641abcfd7011a0d5a1f4d07b2c4d0f5e83e804b062208cc76c803507ae3fec0568fbb027e0fa48409037084a229c3ca885d0faa1edc7eb961f01d63ccc69181bb20e10fa618883d71ff602b47dd813f1db200d483e8337010a042c235907708460f4c42e8fd701d625fc0608f33037641c42838d2312d21f4423b88431e0a0fa44ce819f31452676a2589f70c5e1c0c39a497f8846012c119810b114e1f54ad58119210613f4a25485d862202b47dd813f066e08cc0d981b51e661c54060897f0906593a1ebced920fa012c18883370466042c0e8814901922174840846b20ee108c65b83d71fae0664c518937a896005c667485d819200d483e804b084a41ec2c8970e862341ac1888ffb1db20324129903d007201f404280811ab24154024825b210e08cc45a908310ba10bc214907720fa0f5412d8253010a1ca4b3f485d846641ac12d908700fa02140408d5920aa0124129903d00720c447fd8ed9019222d4841885d126e042c3cf960f12fa162c8428e211fae06fc0cc8fbb21b23dda49bcffb00ca04f40a581431f76420c7bb8937062a070c0768fd70b92042479984fd20fa) (q (ReplayFast.packedGroup 6 0xd4c1618bd330e21f242818ed71ea21cc47ab40e981d23cac08581911e2e35cc74981691e6e0144797817b05860ba43d98f2c82f752bc085c37902d23cdc0298f4700a23cbc0278f1300da008c78683131e5a042c0bd92952cd245147ab85e3138217ec4a18381146905ee012807107f23c340278f1300a23cbc1898f2d02d23cdc16d837926c9042e0748f2b02f60b0c085417b809e3c4c0288f2f06263cb40fb92948217014c7a38f410846013c789813b1d262f4c3e187c90f9a21343d8887502f6042c7a8850309de14aa085c0531e8e013c789813b01ca16aca3780531e8e108c0b48f3700a23cbc08599091eae13f42f186ce83ef3d040278f13027603940b48f3700a63d1c2e682830313265408340e980a63d1c0278f13027a03a40c48f2d252a17347498fd3295e3c340fb8f4107a6513c0298f471e82108c0278f1302d23cdca2d82838216047a0fbc0531e8e014479780590bb23d5c11d8429227906260288f2f01d2013c789831306ad03a67e982c3009e3c4c0fb8f0d17a61f243d887c5006e04f40e880531e8e014479780591dae3d5c1418f2d058e1e7c0288f2f02d23cdc0298f471d2605ec0c480e8858f014c7a3802508460daa141c2c3009e3c4c0fb8f0d17a61f243fa8051274e3cba0fbc2c302d23cdc0288f2f05d23cb47e98e93274e1fcc65f4197809e3c4c09d81691e6e014c7a380511e5e008c76b8f57032e1cc411a8f511e5a13bc1b7419780a23cbc0298f47009e3c4c09d8ed71eae05a479b8059114e109c074416980a2013c7898b5f067a0b1c0b482831e1905a67498035067a014c7a3802506da3cac6cb81690852108c7ab8f41280e57fc79685cd03ed05a619e8051009e3cbc789813f02d203ac1e18f17032e3cea1b6ce93009e3c4c09f80531e8e06440cf8f17059326ec7aa42c78586008c1638f2d067a01440278b5f1e5e08e4789813f00a63d1c02c8e93006a0db478684ab05921f5479d82650022032c73f809d08463d5c1b7d6691e810db616194ae858f0cf40278f1305960b1c7868f3b033a065c7958e9307423c5a1b5d4071e810d5ea578f0c867b014c7a3804f0a0e3c4a0fbc0511e5e07a40278f1316be0cf478694af0586566c3f787fb03ed0cf61658283a73212aa0c4c4470466109c0c482371e6e004406f88ed1e26140c14184ef09da3d042358f548507111c06f88ed1e26039468692490b0a09f666a94ea8313109c79581431b2e016411c913c82d308e4181891c821713bc074c7311ea102b600b913a814b0f4c01d804b048201a442597ae80570124973401181d23ddc052908300563fec0568fbb0022042c28088a91d121f4484287c5032a06847eb906f17e60d5c8358d5d210103a6085802b1ff600440ab80e900563fec0c88fd7014a420c05683571f7502960158ffb014a42140d0826c814b00ac7fd815f0022042c05280e9a9624202052c26d094215540158ffb0022042c24881931fae3b6466b853d01fe3ec4070402b821637dc0e880a5210600ac074828302d215540d7896308e905a6842856501d2421413e8fbb014a420c0b48fd703323ddc0b0802b21023b640648011082e042c2c881d70c2206242998acd05be44b2141c1691fae03a405290830216066c07f85c681d300ac05290830022042c074908501fe3ec499680e081d30744667816903363f5a015c1691fae07440749039005609f47dd402b814a420c0b48fd701d206647bb84451db20324008841703a2042c1418ccf02c218440eb833d09fa141c2ba907d2d4200aa19ec0e5023254843e8428382d23f5c0cd80e9a10a162c0b48fd7014a420c2228ed90192004420b810b1bee075c0748f7702b6065c69582831f76502c332428382b6567424793031a9903a600881691fae42140529083088a074408081af01d23eec00b848e81d30de476c80c901d2004420b81d70fce1f143f287cf02d23f5c0529083021637d46f8811501ca575430881172a662f4c27981610dfa0a9483587150d6a0ef41b5920506c62a0a13ec0a5210600446fb837282d302948418011021637dc76c816902b60c447dd827d20d60a0c19e853a850702948418421088a11248409109210d09f66fb8011014a420c0b483111f7603ac76c841706da02142108445089210ec8d59081210e045cb0e824104760bf481e8c2920a905a676c808d02c602948418011082e3ddc073836f1f760a0c1b68421088a10ec840907d1c4e58743d787ab0fa61edc3ed81172b6e05a413e8f3286db0294841810b067a3fa2141d06b1eee3b64472836f1f7655843d7836d0fa60a0a1b7cf7702c6029484181d10022042c6fb815506e641ac1b788e502c6029484184490876421c83e8e27237a1eba1b9c1550e3a1ca44578d1d0a1a34a21b7c53b002e06921b6c6130f5d0cf60758011082e13f41c8431182b65b749a880ed231245dc286871884fb0cf41cb906b20e224143989086830b520c9df40a58022029427e85011f76163c29181d11db209f47eb919320722a92015c02b1e650296291858f0216004455980a5082e07440b681851f760c447eb819b06dd0c4676c827d8022105ca9d4185904617da0b6c7d90f9e21d43f28c310a590296008810b210a2a940b795eb1fad00460528ffb00223eec0b690831db2032413e9081030a3f5c5fe858f0a0211ac83b842d00f1) (ReplayFast.packedGroup 6 0x4b1c48d82df0a160df447a450b80a6013c8538fc32162140c4814497a0be0c0c846411f8986007a012c00b260e29344e8800b003e01b40358053009a01bc03880e92b9a152c500855b096215a44d7848321b5002e005801f00d601c48fc91f309910086029804f0d81002e50d911d149a047c4e8800b004a279a005c11f14360084500911d149a1564028806f00e2125c0058571135e47348fb86308017286c0108a01223a29342ac811f092e17fc4e886db00a6436c0278fcd00a2419402680e90a16439c2b887310a3e189484b85e5149204fc181800b235d142e29185da892f014c02896770f4a28f208fc525023e253c88e8a4d1436007c2508a4908d6195c4e8949b119e125c44793590a1617fcc398a3c823f286c0108a01223a29342ac801f09421b7424b850b147a1494524846b3076195c32e88cf111e1a042ff811e8a4b125c00f852508d6047a292c625092d142e00f846b1465125e50d8021140244745268559003e12845168659263e233c4478571135e47dc52498c30a3d0096292855d3212439a010c06d00d601bc03895cd08ae159450d94db02f2279c77489d13212482c526401f8a16173c2f9804d004a288c4d780211436007c25280e907fa3c0a012c02100a60134a2084970ba2264c2b989968043142c2b48021009a03a43b293cf134e0ff401240218a1617cc02680530042125c82989ae804b014c02691fb1e0500862859441009a014c010849720a62622010c0530a16013407485850ad2008451185d1132500862ad90e321b615fc21280c70952216c3db88e6803f2924010801f0046009451189a30afe51044fa45f38a164b5a2e8c50b00a6013482943a7874e1d2c4ed86790ca5173e2858db88b8f566c9fb8cee89e71dfc279451f80a601444d78a3d0ce64d52285c51f0efe013402984970a1623e40268053092e142c4cb851f2d9626342b797cb1325142e28f8053009e173c2e885f30aea142c28d85c713a9142e2e885750be647cc377850a8be7241cc868575120517464f481f70b8f05e42e345cf8a3e15c42bd81f72d96275a2e3c3b129c5147e2e791230b8e147c2e88571143517462e391230afe147a2e7d1230b8e173c28f8053009e1744b358053009a15a4758855b1365174689185c70af6147a2e7c51f0afe29322e3d1230b8e27e42e7854b1241171e2e385d1008226dc2a588fc8ba316142e8899f2f9626da2e8c565136d171e891851f00a601342e3855d1d6215942bc8a008b8f171c4f485cfaf9615944cf45c7a246147c029804f236e28042c0966b13a9152e026804f03ba61ba295c053009e59aa28fc04d00a6125c010801f004600944d789a70a3e265c29589930a961e144d1455f83ba23e22a5c04d00a6125c4c4804d00a6125c2a5898d0dea1b6c32f865731ae5c7c4b6454bb09223e2295c04d00a6125c4d7804f0afa59ac4c6451f809a014c24b89af0aee15cc4c696611325142e4ef990d13e913ce04889d089cb11742a5819527b912d63309860895713643a687031ce9124638686732f324ddc22491cd049e1244c278155010e479439284b5092a5b7c3288d1c89234ddc22491cd049e1c3433997990922021c25a850a8923143494d447fa6ee473412785db024a44d46b344798962392a1e9c4e507a5105e229865287d31ba46e486d4840300a46e48c0904010f9e026805332150f4e1d88d9887431b8cbde4391af96271202ac74d08ae01541364373aa32547a1b7d51916690db62eb86d486d723446dc435788a6342219ec243048e1a0a18fcefd20210b261cb8a88850726fc289933e842b19e41d398ae83ef448c16481f715060a0c52d82a7159e0df402086db2e6229bc1cb83393122207c41c912b0792033c18f8acb0b7e1bec938937f042a04f40eb87eb101a0a4c32b93091bb21334af4431f83ee2a0c567837d0506296c02082c92e6229bc19c83970db6624441c83c922560c7c566861b0efa48a218fc0cf0506296c537833903ee2a0c1538acf06fa010436d890d1212195c629828f119e2334448881527b20b4c0fa81032e16583c56483e70c161742164c1f715060a0c52d82a7159e0df402086db15a25fb401e8a252d1a29bc55986f31596592c8f28ac91342238cbf4428383ee2a0c567837d00821b6c1418ad12fda00f453791251592337456588590cea0b245664283a5ae19e43be8acd05062b2c6f58ac9059307dc5418acf0082314c46788910cae0e3416485ff2fa244a2164c1f715062b3c1be9713284e29bc1cb826d04e209cc77583fd1e710a0e0fb8a83159e01043be8acd18a6233c4488657224a2b243009129071a5f420fbc1f717460e1c141831f159907de56882c9159a39c40fb42c9870e0b24a38890f1b9a33fa164cad103062af43a7857f1ca62a52141c1f723d22b420fbc76903ee29bc15b8283058f0e549bd42838ed207dc5378acf00821b6c1418a19122e2b2a141d7f701c107de5688acf00821b6c487839b26424e141bc85551c5e03820cbc0f5266905ee501851e82d317645de8d7a821703b40999681110903a608580531e8e03a479d8e9303263c5c0278f13033a3c3409d81a10591042e0748f3b02d23cdc7958fd302163cd4786410b809e3c4c0728037027a042c17e95732c9a045c16181970fa9042e01b81691e6e014c7a380511e5e013c789806d00de)))) (q (q (ReplayFast.packedGroup 6 0x208c5d6837d0f6630ec32f8d07211232ec6198b0d115652da3d9c50b076319e43bb83b11545142e4118bad06fa1d4441a8c370f6620d461b88cf118e224441d8c3b0efa142cb6c8c32907720ec46c8823175a0df41cc91cf197630d442c8b5c9077208c5d6837d0ea21e5c3d9d28b1866142c3d98c3a906b208c5d6867d06fa1d4428f8c3b0f0e20d22b6c56910462eb495c856d10760dec1be8e57187120ee28f8c3b257215b441acaa3008220d446392af0f6515b628f856d0f0d20d64118bad19761ec63d88b5c90470e1c9af8aa2901b0a9c1cc837b31fe330a28fcbc91545017e28f805e8f7b2a8cb758bad144a072c613447f882a124423f851a8e1f5ae45d68399224a30cc32c928b19ba341c4678c3516ba223c387822f1cba0eac3de82af2dc2476cc2a8e628f7b198c3338c351cba2f9a3dac7b3118e2a8cc508bad19762d741d5838d0ed25f3c3c392848f6730e4020928b1866449458686dd1d921d5c61b85552f7e15e45f347b18aee15e4613852517cd047609e924d0239124620a84908f4b05542f945a3adfe123c27093dc8b3f168c2d3859f275d0d8615483608ecb009432943e981e246fa005c00b07d10806005820080bf002c02f41cb8016072a051c00b01451d7e0058e2a88b7002c22d4753801636fa38ac00b1a31003e005800e8ddf002c72046eb80164742364c00b1d591b060058ea08d6b002c75346af801660d234ac00b181119ae005866a8d17002c51046898016251a14fc00b053d19b60059072861f002c187465180165bba318c00b1ae9184e0058d4e8c23002c344460380162f7a2fec00b226917ee0058e3c8bef002c67d45f3801634d22f2c00b0bf9176e0058c188ba3002c3a945cf8016270a2e3c00b1b9516be00594928b53002c494455f801639222a5c00b1c7514ae0058e308a4b002c709451f801632e2285c00b1c2d13ce0058e028993002c6fe44c38016604224fc00b1bf5103e0058dee87cf002c6f64181801606021d3c00b1bc10aae0058cc0841f002c6ee41c780160aaa08fc00b1ba503a6005840e810f002c6db4071801636ca037c00b1b6101b600591f480d7002c6d240538016362a028c00b1ad5013e005892a809b002c4bc403380162282012c00b1ac9008e00580328043002c043401f8e96335200ec6553185002e0058021003a007c01181dd1205008e026804f1e61007e011804d003e008401280e90016161400e8053009e146c2d5859d038e05bc47e89071242156c7f190331ad23f32012c5a90bb5008eb4c80208017002c2c08021003a008c2af804d009e071c47c4023804a0086010856d1d660086010866f003e01ac038867b099100860058769003e3954693804d01d2007c035807105320ff42648ce319a90076011801d004201440c18fac80a30144010801d12e22602028c021003a058c005801f00d6014c026807107320144011811f271a481446f91cf00da01bc26484530ce6127a08fc93b129215644758179127101be14c866f1ca901b651a8a0d0ab201b2011c021003a15540058769003e008c03793290eca0e4c375950f1a7101b64f8817912250146028838d003a1554ad6800b07320084026837d1f5a05e4c0e805513d611dc6794051804200742aa95ad1f5a05e44904021ad320074029804f00420144b3589e080a301442ad852b136501460128053009e59ac00589d50a9627aa010c021004a152c27e89eb00150096258801e8043002c00f84b10d91007600f806d00d6014c027801d032206540128051036a0c5c0f2851b0b5e0084481405180a601340278ef51f223f1485d8f3d01160304072813b0a0e120c9e880a8804b00740c9800b004a05e40bb839500a601441cd839912a225d48ce811e804b0e6c1cc88ef2e2223d200ec00b004a00741ca839b073223bcb9288f4803b0094005876900da01ac0378071041e241c0c18565074e00741d943a780a601340278fc521763cf428384831206441447c420f804a002c10783538ae607da107c053009e083cb358902841f15f400540258016014c027817902ee00944bb89750a36047e2be8972804b5bdc0bc8163023e15b4005801f00a6013c10783530b3a146c012420f93f2423c1d58958823f5bdc1ca800b023e481446f820f07ce0d4c1d343e7803e130c107920511a6002c029804f07ce59ac01243e793f227d41be88f0804b15f4012420fad32481446f800b041e0e9e4f491cf13e201442bc8577132647344ea420fa40a237c028857d0afe15cc4eb8997239a473c506411fadee0e54005820f023e0d4c0058573271a56b449d43538a4e15cc509420f801601449c689392b5a0e344fc837d1342423c82d89ed0b8e083c823411f8b0a047c005804d009e03a48198fcd018615fc09e866c823f002c00f8053009e16a428d857d004a4e34ad68934804b149c4f0400b801613cc012801f023e12cc00583530bb6261400b860286a700941a98a01143615bc4f34353804a01b4035806f00e25f2cae6411f803e002c035807109921a543458e54804b002c3bf877d003e01ac03883e70991002e0058025074e447428f811f06a650fc48d43538a160e3400f84a1116650fc037806d06a662042928051009a3c42292c2df06f2641c14689130cba405c36b89ee8a17142c88e851f823e29044a58569228e2482285c11f287e) (q (ReplayFast.packedGroup 6 0x1f4c6e148898e6238b40328063110b16fc2de860e863b02f402e805b00ae170c2e08ccb011a0c7469e80eb11090c766659351036e0ff467a41418b8616f418e40bd80ba018c2e185bf05fa02f471181470282053468d8d3d1bf2064418c8d5f1b86086c3fe897d11110c7616182e906392226ab08cca817b02f469e813b1a36017402d80570b8617040c88d5f199603ac04688858f121eac04f4883811a5cfcaf9481d811a332a200c1911abd0c760fe8daa817b02f40db8cf5025a0774665916d2bbe111470f40bd85fa016c02b80630b8617042df80bd19ea0c7407180f501da357c68d808f028a1e346fc87fd0632086c6e1431d85fa019403181391962170c2e085bf29aa51e48bb84fd0a1a386438c840310aa200c10d831c817b01940318139196217042df80d5017a5354a3c917709fa143470c87190806215440187d3063b370c18c8df92312051468d40bd80ca018c09c85c30b8216fc0178027025603b405e8d1b08ee05146fc8319063a370c10c880510ae100470c843b03ce35ba3e9c5c30b7e0862358c1b701aa093418c947d1aae39149ce94f11d36530a336c6ff16d91326336826c85030a0462441d38682074c1e544138cea08bc87686b10516104c05a84c8831b06348d347cb8e06625a3adc531275d1ade8eb942721da1ac472e83dd2d5d18ae9db81fc8adb13b4a0c4541811a03349f144f989c2008a226d5e918a90dbe13897128143028450585cd01420dbc1bfd8cb11390dcec2a917f24e50dbe050896706e60a04050836f0b9a44bc22684f91612309432c875b06fe028c5d444f9850202841b9844d31b615c4651444d889a18ac651444d889a233440a85cd09f215042abc1f524e515060518ba90b9a341427d833916b113ee14c83ab04d645fcc2a44f9889a233440a912f0ae2028c5ec837f053209ac0fa917f27b261541d58b86889b2cac2b88b0886e714f4676436f8aaa156c2ab87cb1945040e1b9836e8143448c27c80a10502028c5f0865502062f8c1b98783089a13ea081c5cd225e058c5f18be128562334432810309f72ea49e7878706ce2a32081c57117b22a34048856903ba5f3408144f98142028c57e40a1a2460a042e6912f0d6e196405084fb0f0e156c1be875b11a61e6c46688150a7a0d9c49784f90ae22cac40e8bf506ca2e1c3e9888289f3028489182810b9a44bc35b865909f61e1c1b3853d147614f42e686b706fa0284140912f0cb213ec891878706ce156c3ad88cd102a234c3cd8b0906ca2d6444188c710ee44cc27c8163025a15040ed81a103b215b4079802091070eac1b3826f27b628ec8bf976689f3156c27c481d86fa1d6c469879b119a20545958365170e04b45fa47d3800e03cc2b045418b9a44bc32c855b06fa1d6c469879b119a2054584836516b20eac0e444fb8ab60df43ad88c7226621dc466886503ba15a49e78091020604040d3816309f313ecb9d82a71611040e2ad84cf1d1613e2050c5cd050244bc35b86590ab60df43ad88d30f36231c89988cd102a298c1538365020613ec0b28167014216142b493cf0a821d8c78491532a76606481940a194f20df42ad82a70206448c56887870ae22a7c66a8e3919c63a04b5080a1034234343d78da30fa61ffc08b8d51103a391c1df83bd002234141398cef1bb5207613b831500220f1c70746b7a2462b8c89186b703ba15a49e78c150b6a3094298881c8d6f328c3c383670c5715c4612436788ee0d9a27dd7630f050d9e66a80bb09f50a0643180a3176e173458986e10cb20a04557837f05324ae413581f50c5647c41d58b6527b2282c40a8041119a15643ad428181462abc6278bb716260dfc32c86e12856233c46688d3112220543cd836516ca0a042e985ff0c02509c626428196260dfc3a88c4f2856233440a88d30f360d945b288c72266233c44782a703ea5e1c137826b051a0d9c441833705960a0402087870ab212d45f88cd51d02068c6974281875607742b481a723121adc1404883851a313c16983cf020207440d38d4111050d9e0b1817303360d9c32886410942405a441c28d0756069c2b48041096a2fc466a969303920c6470741ff867246620bbc17703fd21d60ee892c8f231e44ab34863a2463142170c3e50f11040e1a0810305c1085e10b880313210d4e24894cc83e30d4c0f88c7a90bb1364c10800a90b71b6c53e483d8ab6526241dd1e522591ade35b9640906b19ec7cf48239cba149462b47bd849235fa3dac2af0dd25b746b1831d22e11ece1a282091cd91ec638887188eef0a641d580bb2431184e2c29339191e15bc639456d810a50cc234451f81e2044a1d8c15129610cbe0bc88c086570e14b8e428187561c1419581c529ae0cbc14086128727142c1bc83930762147c61d856d0f6a2c322b6c3930762147c61d8c3910462eb4551804121121ec21d8c56d076230ea387c679075a1dda2b6c3931872282c61b86570a160de44118bad0cbe15b446788c7111e43c465d8b5d0732473c61a82ad154515b61c98c39141630dc2858823175a58fc4d643938726142e2b6850b107a30e2285c70f10462eb42858b5d0f6630ec683908918666254586450b8a161ecc61d87bd161a1c3c4118bad06fa0e6414c94b518663374551910718691c3e2858823175a0df43d98c3b106a2d743de8b0d0e1e2a8a41acc370cae) (ReplayFast.packedGroup 6 0x10342e48d5f1a3608d61bb834281af01b46fc80630b7e16f406b8e230882176c02683ef1c5a3b3c1288dc31b5607f42e48d1b043f0b2ca2841fd807216fc2de8187071e33dc42a40d781b605440368df91c3e170c2df80d71cfa00846e1823304b238b40cb941f1131035e2e08443086e38b470c819711322134b3c406d9c3e018c65885c10b7e054c12b806d0bee23b45828e2d0882386406b8d8100ca357c49e82f7036e33d206bc25711da108403185c30b8216fc2de80d71a36172427e918908060b0c174884f1b561fc412081fc81af332c0808e231c3e16640e880d719ea44640e8815300c6049692c81a481af11f416c406d9c3e036c06b8d8119ea332c045805717d5018e02b80631c4604946e1832902a6087c70a8235046608ec11b8e2d1bbe01b403780db01ae387c6c08cf5199616643d64235843e385419481251b8601240318e2305fa015c2e185bf04361fec2448253046a377c18a8e1f086251746654315887e037c47642358652122412982fd0b8616fc0928dc304361fec11a8d1b006e087c70a83151c2201240318e2300ae59f470f843f12f60efc6c0448985fa170c2df81251b86086c3fe87f10b7a24446d543bd8fe225f42de89b519950c8e3078e2c846b0ca40928dc305fa170c2df85bd01da4624a2c82c31b5608d49fd421f865204946e1821f1a3603b4191823528b236aa10fc0631c4610b40928dc305fa170c2df812b1092200c10f4329824a370c0318e2305fa170c2df8df90472086c3fe88430652346c1de8e15088f10b409543bd9bf204946e1823905fa170c2df821b0ffa1fc41948d1b068636ac9ba80631c46201444381971c5a110c2ec966900620fe21a1c5c30b7a0b2c0fe432980c6388c6fc82fd0b8616fc0928dc30472086c4028887032e38b465883231c2a46240b4ce6d0e0a05a2191c2fd0b8616fc0928dc304361ff442187fb0092018c71180570b8216f401d842d0f2a0fb42758e29033e09d66c0824b8192332a0cbc5bf0b7a091c21a860e824b0c9470883191bf2018c71182fd00ae16fc2de81251c5a091c21a860f1136221c4408843104e0d0c1de83bb058636046ef918902a2036c1258d1b0042332c0958e15086e10fc70c8e1f00962642095c5c10b7a13bc1f64125864a384418c8df90912111c095812500de387c0cb85151c3209d40668cca832f018c7118447024a01bc70f843109fa065c12783251c220c646fc8329064632c42e185c10b7e16f43d886d52312175c68d8dab059607f43f7884d080638641de8d5301b63602223c197063237e4194832305fa015c65885c30b7a111c36a87190bae46246d58d1b059607f43f888250685111e194832319621af407c844704ea386421e8ae4888f0ca465884471c3e03440638d8119ea06dc69f4447849e111c4bd8d81018609cc67a427580c6388c213804b032e0c646fc80571962170c2de8d311cda36ac8c480391a361e7c1658e86832f0c646fc823f1b56065c65882431bbe07b413a86bd064a0ca43b6406382aa018c3b38dc3063237e412382431c5a377c2248297226d1d9e031823904760db66fc87311c59018e0318d1b006e055417e80570b8616fc1b68dc30092086c3fd87e51112360444a876719ea030c3ca84210a76161402b98128ecf225417e85c30b7e0db46e1821b0ffa01240318d1b006e1704ae9876691431114a09489591120bf42e185bf06da370c10d880510ae018c2e084fd025a144470c9629080e387c23b848319ea361c0d2488985fa170c2df836d1b86086c40288571962170444484fd025a14440c38e191c5a58a420384491c3e11dc24185ab054233d2444c2fd0b8616fc1b68dc304361ff402480631a3600dc2e0896b0ecf357c07384e3903a1e321b6c319064a37e4708836d1b02138c4b58d5f02aa17042df83bb1bbe38cc06d824b0b5a39142f9894d1c32387c17b8cf48d6314fc1c944e386da36041928e11063237e40318d1b006e015c2e085bf09fa04b42888e190096138c70a84230806213c42688430f2a01cc05f84f11c521684bb944e388820fbc244c3bb1bbd0fbe125804c871f144470c804b00ae061c214961086db0c947088319063b0ef46fc4197996208e4123823f1b8638b46d5832306520db20c3c5c10b7e13f42888e190852100a09fc5db04d901ce2e085bd07dd018e8c4818700c637e417e80570b8616fc16180731b861d9c10d407380c639b40c3813f1b0203b40cf8cb1065207b438c820f0a1a138c6658da907ba33d40398e18830f018c6fc8155196208cc1218239048e08fc6ef8dc31c5a36ac2f98323065246242248d7b1c3e008471f850d227633d40c38ccb0b0a0e3c70c413fa312018c6fc82fd0b8616fc09f87fb0436370c1928185877a384209fc0631cda37e40aa80570fca0f1c6ef82510be604e670f80bd81a21222031c315063250a48c440578b8616fc03180571b02050c0a4813d1a3637e469e80bd05fa0c648c48dc327f2050205ec0571b0204f469e81431a3605246fc814b1c4604e4658810a80af02f402b80651a7a04ec0c88d1a80cb06c40cb4057817a017403285c11abe015c6fc814d028a04fc7118d1b1a7a4d442e481b709fa144467a8e1900b7120c0c240579abe0c7468d813b1a7a051c71180e700b6015c03181390b86170444488990ff61e240478cf50d62))) (q (q (ReplayFast.packedGroup 6 0x13c471488a11c3e02f423d957b0fc902c60008e150b8216fc2de84fd0a22020670c8423260a1b3a036c0011c2a108c2df86cf107e00b46c081bd19ea120cb28402d9b02000470a806300ae16fc9a8802d00da388cace933f0a2213f470c84230d9e07dc42681a90fca167409c406d805a018c9a88d1b0002385402b842d09de04ac421884b10da1f34294940509fa477c6af402d805a163c711402d80c632c411a917a8003000470f8125005a16446c0402d8162357c031808126a2346c0368ddf19624e7499a802f005a009c07b81351c5a054c0c38df90c621fd4b3487c9030904d60408063273a04949a88d1b006e01b46ef80011c3e034c122838f0b1a388a092c06301024d440008e1f00da377c2df85bd024a4e7499a80f7026a22343fa81871c5a0914219867f0c19061e013802d005e346c65881531bf218c412183432cd236aa09ac08100c6049499a80f7004e00b4017939d0162357c9a88d1b19621f2409a8e2d02a637e43189669030b56a46d5415389ba1c6a09ac8710102018c092939d09fa4d4468d803700da377c0008e1f01a6015c1228433071e14b47114125810201b46ef8cb11b020efc1e38e111bf238cc4f996388163018c04093511a3600dc0368ddf0002387c069805700ca4bccace91df1b0237e471184fd0b32090c21882d910e621c43fb8881095e229c1a181971c3201246d58e2d1b8607b4b00408180da377c031808100ca06fc09a8d808103357c0008e1f0102388c218858d016206dc67a84810f1502c66af80011c3e0204711858d086201b46ef80d300c6015c6c080b1038633d40c78481011e346c05485c90f7613f446540b1826a377a040c06d1bbe018c6588155010236040928d5f0162346c0858218824b000470f80630b8203d420681bd021213f467a8e192c521f0447340b1810236040368ddf0162023c0fe40b181ce02046c08037088205540008e1f00c6015c2e185c1024a33d405e87e50f12012c0248e191b865d5c4d580b11c090496000818f1c3d02060008e1f00c6170c2e085bf00ca06dc6af8cf505ee01140478e1917ee04243dc80e301da1e3401b8d1a800301b46ef8063087e000471180811b0225ec03282331abe04940db8cf5018a023c05387bb107e1fcc3ff87d31b860934124824f1bf236ac7168343030e172468d412580ca4d4423581ac81030004711815500c632c4194808100da377c06780011c4616fc2898e330e5e1cac7168d79261e0e0c1c740818002388c0aa8511196900060368ddf030a360412c80010102054c10c40438b8216fc21380428103018c9a8812480030004716843500da377c1228081030a3604067843f06ee38641ea858f043e048c01080d919ea011445a421f80ae585c67a80452c1d00060c28d8100da377c0318cb1043e00046e1821b1c3209641bb8243047a37e46d581ed19b617bc69643778096033c02b85c10b7e1e5442684ff0805096601a8cca84370f542f6821a800308dc000421f80da377c0c28d81019e015c6588067084e38641ea85ed0b1e086c6e187d30ff65aea10dc5f1090e194a040c06d1bbe06146c08081043638b412d8218843708cc21a80011b86093410cc3c71bf100060678057000207f667a81c3026b0efc70840018092170c2df82190ff61ffc3ca87bb0002029a040c233010201f40c28d81087e01b46ef80630b86170492c812f026a4d446af802701c613f468d81fd006e37e42fb8d591c5a370c21a804904362f9467a808f0f11061621f806d1bbe018c02b85c30b8205444bd806501ba08cc6af8185273a4cd49a884fd004e038c68d803703fa37e42fb8d591c5a370c21a8049043633d4062808f22a1086e2e1896f19a238620fecd1b0b7e16f40fe8e2d04aa292c6d5821f1b8507f668d8d5f032e226c3e293b90629061603180651abe08cc0a8806d1bbe170c2df81b719ea031437687bb0ffe214410c8dc3049a350c6fc81971c5901b603185c30b7e01b421f80df04b237e40c28d8102a225ec0378e7d046609447168dc31b5607f471181971132226c3fd87f104360d0c17f8d1b1c2206e49a841fd82a2018c65881fd065304cc11aca431c65061603682591bf2018c0c285c91a360ca471187a5081a08cc1288d5f046a36aa194c06d00c606142e48d1b00ae0ca42358e2909da332c0648892830b01b412c8df903fa388c0c283298b2a0c562358e2883fb05543d2806f0466094471681fd1b55096612b8314830b13f40c282d9086a096471642d980ae14b212cc06d196209620c2c52300da13f465888731102065c716818504b3109c70c83d50bda3a920c2c1d10496061206bc4350d52065a036c0d704b201b427e8d811c3e388c2cc843101a2061671180791b0101b606b8d811c3e0964711859901a2018c02b85c30b82172468d8037030a33d4022806d01c603d46af808f05b101b60c28cf5008a018c2e48d1b006e035c6c08e1f04b2388c2cc843101a201b46fc805728ce015c65887a3047e08e46d58d311b85061606b8d8100da37e413b818485b31e24b5d425981ae36040368df91c3e018c6588155088209647168f2519ea332c16c893102650b662e084fd0a22386473787c12c5109660aa80d100c6015c2e185c1048e10cc12c8dab04a238fc67a8ccb008a00d4a2e808b071e1e24071813284b3091c0318039071e) (ReplayFast.packedGroup 6 0x360208ec259002a38540008d3d008e170c2e0802f01c603bca038d5f1c5a02343c981968213019c00a8e15196208cc00c8df9048e090c11c8e2d1bbe370c040d407005e34c200cc15928b203bc00c81aa8087005470a8067087e010c11e823f1bbe37e406f86ae8087010c2ca8d81032202046af40438272015c0218e2d086a035c6fc961304b2005470a8067087e000469e804700ae229c73f80bf0d5e377a021c25900ce005470a80011a7a011c2e185c10b7e04246fc80431b0203740ab81911a86357c6e180eb011a5e2450240438272096403380151c2a000469e804700ae32c40648043023a3864181821b1b85042600a8e1500ce10fc02b81590dd6171c0378d81017e377c0eb83bd0fcd020609c8259000234f402385c30b8203ac046970c80cf096470f81251b0203440848e23002a38540008d3d00ae17042c880811a3603940eb87e50fce1fac42687cf0fe2218480f95331c3213f403340819c3e04946c08591199604d406880151c2a042471180011a7a011c02b8cb1033203bc71481d7231a1fa427e8e6912ca16dc6fc872b243a38b2033c3d5261611dc3f697bb00ce38b4a038731010104d66af881d000234f407580470b8617043c687e7024a360470f80570179049670f80011a7a011c2e185c1024a357c0758ccb006a220a092c0151c2a04247118441000234f409284fd22da16842838e192e5a4c2a092c0011a7a064468d80e5006e011c2e185c111521f443c6819519965cb4045964319e904260848d811c3e049468d80011a7a04d40758400826b387c0848d81024a346c09c8135032220746af41398002140469e4135800234f402385c30b8218e43e882590f1904ae2e185c125c1049600088f71a79042670f859901a210c400a8e15000234f402b81d70fca21340398e190fda11dc98584fd0cca332a039c5c10b7e140c20140158b8216f400a80731c4610b41f540b18f1a28a2040cdf9068636aa039c0150b8216f40228e2d085e0faa022c72b1c65005642488411096200c3db87cd002a1084033842d085610bc7118e1f1c5a011468d806d01b233d44048cca808b1f3c022406d800234f42e185bf02b6171c89b8df9305e370a022c0011a7a55d45e983390e6237e200ac0451b02092c01d884b002a388c0008d3d008e015c034807300da377a039c0011a7a011c02b884b007601a411980151c46020468d815b108602c467a8e3f089238b44058072816321143d795f71995020601d884b002a388c42087cf000234f402385c30b8203943c480b1010233d40458cca8163011413a4081800234f4023805700d201b46ef808104ee3842040c0011a7a55d4182807384e6370a036c243048a0db200ac0451b02212c3e680011a7a005468d80e509de5a8a00ac03b108201b46af80451b02210c4368057002a06647148595248501b60008d3d008e170c2e0806c802b210401d80011a7a011c2e185c109d638a40cc801480db03ac40e8788808b210401d804500da388c277802d1a3501b642287af00da387c03980d519ea5a94665407380da387c0af8849100601cc420884d0076000469e80812c763862040c84b1092000469e804700ae16fc2de843b1c8a08cc03480c701a633d46ef8f2519ee38b2036c15f1092200c0398841109a22040008d3d0b7e16f406e84450b5600848b6823309fa183c1b48e2d1c321bac89b806c80e7000469e85bf085a10ac21784231c46387c7168e1902be037452586eb00db573c031cdc31bf228146d5404590961f340008d3d008a506468d4045908200ec016c0011a7a011c2e185c1032200566658d5f011a03ac3c4400180ae17042de80630002385401680151a3603b42e484fd008a38640848e23085a01cc1f6884310da14a42c3806c80e7005468d80ed00c6011470c81091c4600b40008e1509d601b60cf8e28808b00b403180151a364d440db8cf50b9213f40328d5f000238542e0842300b60304665401580c600b40328d5f02a2000470a803b0b861704073806d036e33d4022808f0f121e3442087b9088e388c03984f11c52168400a916d114210ec70f961f1c3100560008e150b8200ec031802d00ca357c073806d036e33d402285c3011e1e2442084471c46005442b85bf09fa14441b48e1880db018c01680651abe039c0008e1500ae16fc9ce84fd00da213c1b48e190a22388c2779445088d01b6031802d00ca357c07380011c2a00ec2e185c11086111c71185111c32012c271402d805a01b46c080631962163c7118e3302aa290c099402d80da00b46c080011c2a018c2e085bf0b7a13f4094858f1c460424040406d805a018c0928d5f037e38440588d1b0b9204e427e806d1c3102c601681251abe06f467a80011c2a02c4711842d1b02015c09588430fce604a092c0011c2a02c4711842d1b02049468d84ef025650e4a024125800238540588e23085a00b403180570b7e172427e813519ea070c70881250273018c2e48d81196246243748a0305ba0c7209ac0630b9213f40008e150162388c2168d810076015c65885c30b8216f402280c323120b0c374805b1c32145c28a8a031af60b746d58df9047e18aa092c52d1c3221ac42686ce8163055403180b103f2357c6c085c91a3604cc071802d0002385402b81251c325d5c23b869d017633d2092c0570b8216fc2de84230312)) (q (ReplayFast.packedGroup 6 0x38e4166945d042e428c4268013165a59e48534131851e3482097c96b00b653549ce8057216242b421896dd1f16051c01b8fdb276a0c9413b802d20be004402480d302821e7a062c05b00ae42c406290ad0b1a07da062c05b0761023e04787bb0fbe57742b8816a80db11acbf2405b836e04aa02bc05703ba015c2d090b300b625ac7ed853f267e5354b6e802f01ee03e47c591151c72142c27890a318025c5a02dc53100af04c409a805702520c5a02bc135088a25ec06e806d00ca3f6c09885130a2213f40a8812f036e06e479d909d0272016c7c5819f216605bc29f8057213a429c84680950bb639f4a7690b520be0bfc2f18b7880b73cec04780dd088a429c080814500220314053805b0f7610a43e390b50dd6095484695a92091051685382570bb60bc473e801929da423485a905f25060bfc576405b806e3cec0478233009602a402d87bb00261e8c0a2908d04b6093485a8c6720bd04d603680651fb604c428890a7215a04d40db8f3b018e587c3dc814192fa558477941358262144485390ad08f6109403680650096143428984fd1c7245ec1419351005e03dc7c581350ff2004406981412146117c42b80371c7224c43948d79211a051403441419cea5c5a09ad0a7215a11ec84e988d06e22514ad78d03153e0e7453d406d826204b40a081531fb63bcc04681310a22429c27e847b00da428c22f91ad2be501b6098850d0a22429c0968ef302a63f6c09a8f8b084a023471c806d0e5234a2036c035211a01b40a282fb2bca3cea0a9c15302d306548594153826204b40fb858902830c5c8564135826204b471c8310826304d40a88131026606dc1d781db02820536be58a3a8283512c279413592d63f6c01380f9026a0504c0c89fd09ca44b20a0cef3005e3cec0a095dd08ee120c73d41419de63cec06096310f7104d64b58fdb1de603b47c581511c7206dc09380591e76030409c93bf0f7604d484687290e3a360a09cc47709065d5c8534135806e0cdc0a2802d0f46108429d402da11a08e41218247047e01b482f906f216a412401690a281af5b7406b935082573c2c79d41258e4e42d208ec43b0e621c746be83191a520f74b16411b878e0042084cf3b20be09cc837406da11a08fc036904881df41246bd918881af1ec48c440b188d6428a04ac3bb0021015e12980568103163c213843880e740348468149006e1e7c3e287950f9e05547e180e517a63f0c806908d02920ce408b406da11a38e411c8243048e417c83780812169019e11f960e80c703247794061837606cc84e8fdb060a2ebc400899880af4124126905f03d2012412d90b5010a00cc008803903223f6c779808d172a1ebc3d587f3113e59cc48882c3214617348c48fc301d61e241e883f8809b067c8594045abba3cea021c427085a429c1ea90a2805b038c2eb83e304a238e406d85db216210b40218f8b2fca00b4846815d03ce429c02289831f86140c1eb8846808b0c6c2f740438bb642c406d815701da03bcae7806f1f863f6c85390ad04e6140c7fc8f3a805b176c858814d066e10b40718027005e07b41f182511f1618c4bf282110b9a51141f8401984a2013200ac4450b5645b2000c0011a7a006468d80e5005a388c09c86390fa2000469e80191a361f140168e23002a3854033856d062900b600c8067005a00546928e14805b01140218cf5005a386466580151c2a019c0008d3d00ae590c2358d5f137638a2022c02d1c32000469e80191a3617042df84770a0e101c42b87d91151010e2e085c3000234f400c8d1b01ca09640238ccb011602c2016cccb000234f400c8d1b01ca096400a8e15008e170c2e083d5005a575c27e804319ea022c91e4043808a005470a83d51996019c01695d709fa11ac0218e28808b332c03380151c2a00b465880c9019636046ef84650d1a419a021c0191a36000469e8057115219943e8821d12fa3604ab096431abd00b60008d3d0032346c072825900ce011c23b848d19ea0304045812a8033332c00a8e150032056c033843f000234f402b85bd008a00b46ef800f01be01bc2f98e7d04a2018c6fc8e2d1b8636ac3fe880308520c0c3f887d71c32566c65a82c309fa044c071811a805b011403080151c2a096403380011a7a0a340218e2d085238642358e2900da1eac4be802d0fce08746c0406d80ce005470a809f2bee023467a80951abd010e021801902b6005470a8067087e170c2de80d70f7e01cc010806d04aa1ff46d587f103f5035e02180151c2a006412c8067087e000469e80470b86170440187f700da037406c8d8119ea022c03987bb0f1e038cb848141043101ce03380d9101233d2022c043003209640008d3d008e015c03987fb00c6377c06587a11102035c0228e2c81af010c44240638032056c00a8e1500ce10fc0008d3d0b7e003c06f85f31cfa094403140738086006412c80011a7a011c02b85bf0b7a22643ca80c9019636046ef85db0645010e00a8e150032056c03382330be6377c1218245047a37e47168dab0bb2261a00cc067002a38547118ccb062a155403380151c2a010c6d5807304a60062039c555008636ac08480151c2a000469e8cb10b8616fc6fc811d01ae38b4a0385d900620f641ea82e3278e336c70c86d502d2109c03985ef10aa370c401982e81af04e412c805701ae065c2ca8899005a) (ReplayFast.packedGroup 6 0x1f9479287b7008a3bca015c013201a35548c48f8b0286075c01587e880d3004c806806300b642c42ce806d216a10a4034814300f23e2c6aa918880db0554009809d201901a602d90b1001a004c80681d70fd201a42e4840d00d901a60aa8013201a0274015d0b51aaa46247c58037237a00ac033d08d0632417a02dc013201a052c291800d005a016c7c597e509da42cc03390a7084e33e4438886108d601a48564067a616471c87a93f329de379202dc5c926da4622006ce3900b6003485385170a2a01ec03397e5231203b437482ed0e6d019e009900d00b642c42c7806700810116016804480f7003485385150a2e004c806805b2162163c27e802d1c7201ec856846b035606bc07a82ed083901ee0a580d11d550036009900d00b642c40a5858f09fa00b4213852d10d621b4426897d07fe0034806903b1de501a606884a880b71444853850d0a2613f4009900d00f6020402d85910b1642b48598097025a018c0348423016101a60aa8013201a01a485a809d8e6201bc9644069888a012c0aa802d0026403471c8069211a042c0078f8b002209145f2914b0f6e34ac05481c31e7501a6123804b005a004c8068069078e215c837840501be39f42f1905e812f004c71c8311012e56740d240979c7214340aa8013201a020402d8591215a1114047908d0622144c28890a70f62025c39290b5078e41bc3d280df1cfa53b4128905f2506178c52e409782aa004c80685d10235023e3948d2905050206009900d1c7205240a18079211a3e2c09683da80b7004c8068063010242b40aa802d0026403404780670a22429c0fb8fdb0d3a3cec726823300b625a405890b2811f019c0fb802d002640340de8f3b0186016c85981991c6902062888081214d01ee71c8037007203bc7c54067802640340338f8b028601ec2dc8511214e42b42c28081884a00b400987ed2019019e03d90ad002616e428890a7084a012c2868513201a03442c28e3901da0c441769189025a42346bd8ef300f2412401a806680f7004c4968013201a018c2c2859d2166016c0098e39062216740d7405b89fa04b402d807982aa004c8068e390292050c846810b1f15016e0168013201a075c3f287b7100e160c29f8fdb037a02ac79d402d805a016c03c807b011e14442ce8081214e120c79d81bd00d9023e009892d00b50206016807b00f2016c23b85110b3a429c2418f3b1b0e06b203dc07900b6004c85685b908f61444853407980b611dc0098079125a5bfc03d802f215a575c23d90a680f700b4009807900b6123c2ce81a880f3016c2c28013201a00b47c5814308ee01e40de8f3b0186120424190ad214e4c2cc0990a30fca1edc496859d2166598c00480a680f3016c016856900db004c0d4405b805a004c0d2805b00da11dc0df80f5037a05e479d8a3b09020ebc8f090ad00f604ca036c05b005a004c80681f70b1e42c424781a480b7004c806805b00da42c42c781f680db016c23b8e390a22429c23d8483215a3cec22282a080b700b4009900d025a016c2c790b10272446479d405b825a048c009900d005a3e2c0a1803708ee010402d85110272429c79d847b215a018c06c8e4d0582075c11985af0fd6027485a405b8e063e2c23b90b12fca13b4859805b140e460487a931880b7429c23d805788d642b2021c0d1086201e2016c14f01da004c8068e3923121ba401690b126da172438187370e660bb428a90a708f6020485680bf0b9d00b68c4802d029e11dc0098e390086429c23d8483215a3cec0e18e4d08a20d1408540438a22575cbab83dd1a9100b6009900d1c7200b42c78311216100b671c96dd08ee00b485680431e76120c853851501ad010e0098d87035615a40fb402dadba004c250847b214e14442dc81f68027015c8588013005a42b42c680430322016c23b847b0902429c79d851501aa06dc04b855326a222ccc4d97e880b7010c0c88fdb00ae42c401690ad0862163477980cd13365582021c05721623e2c0a3802d215a10c42c6801309fa14b4436897d00863f6c4188ef300b357dc79d4043a1623e2c0a384fd215a10c42c6852d10da25f4af88ef2805b015c858804300b23f6c016808f033e3e2c036814701ce010408387c700b63bca047c043076100b602c801300ae00b4047918926da4d42047c0591fb642cc29f80572162161c009816f008604b40dc8b75213a623463f839d23c62f1202dc1b7011e3cea016cf8b1fb642c401690b280b3010c0d883b08087004c27e8057216205442d290b300b63f6c0c88f8b006e051c2768ef30b4a42cc2c283a7096212fc119964300b23cecafb80c10f5e274c2fa90a3086a109c02183f9216a429c30c841880b7015c85880130b4a42cc0168f8b02c605bc29f81511c720e9c25f91890a16077427580d726a2428c1ec8345041900b60b1816f0059004e02b90b112d63f6c02d94d52dba03e47c580c5002616948599115005b13b43584013825604bc84e805b018a4e74b8888b300ae16c48568e3902a21ed42b58ef3002623a4493890111e6289448f4013819a016c062939d12d65354013981908ee015c85884310b0a5b747c58147006e3f6c0098011077604c484684ad063208dc82f401380b653540139819273a19ecb6e8f8b1c720bf407c896b1fb6015c858827320be004c016823b024a34a2009c431028e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9419d94d3211a204439882d1048242d2013c01900564034031858500063f0c0048f8b01ca04ec01b804703ae583c3f280270f9e42b4454859d09fa42cc2839663214e428c258930a804f0064015900d00c616140018fc300123e2c09d84250866429c85a81d70fca1f3c454957509fa009a015c02b03ba0062015c01903c616842d590ad1de6577c79d8cd908e100660018fc300123e2c072813b005a041c01590ad00063f0c02281f70b22403401a80091f161f0c3e487cf1152141c2ba8577214e10ec01d801914a647e4531404580063f0c0228fdb005a00ac85680091f16039409d804b201a041c9fe95730f861f2428387b70f9e429c21d803b211a348c181909d20be06ec1f782bd1e7500d60018fc3005a00ac85680091f160b0c4a986e50f861f2427e85070f9e429caba843b05fa00ec8468d9f060600d2022c0091f16000c7e1802b215a0114016804b201a06cc79d80c7148a429c21d81b5213a039409d81072ae61f24180803b2119012e07280d10b22565a022c02b215a07dc2c8858902d24032016c02b215a000c7e180091f1600b40428421088210ec22490a3214e13a427a804b115255d4284804505fa42d485390a300063f0c0048f8b027638dc000804d20be30a40529048809b04ec01b880b0f8a0294a5e8bd2809742d485680031f8600247c5813b006e1f443ea87c5008a3b5c4d8905f209207b45e982c3197901160668ef2805b00ac85680031f8600247c580e5027600b48b684fd02321f5401d801930e100ee0018fc300123e2c09d8037008e00cc3988011216a034c21985968033000c7e180091f1604ec01b8047211a4a0c00c801101a6090c4538433027e42d2016c02d1fb64034779802b215a000c7e180091f1604ec2c880bd03ee1e043f28f3b0f9e07044549575213a13f4180803a805b00240b181a48057002401596db005900ee7f4908c805b000c7e180091f16039409d900d1de6005427e81190fa225f401d802d213a06ec02c403b862e4032016c44501ba057c01080031f8600247c5813b005a003c0288d590d2a2704008905f20923b540308f3a805b000c7e180091f164234688928304a20252015c02d032a00b477992af005613f40018fc300123e2c072813b216604643e8897d2bee3cec0d9981d01c100b601584fd201a3bcc0018fc300123e2c072813b02321f3c3f287d510a61f444be8e392bee3cec06c821d216611ac23390a3005a4b740e0827b1a5500b623b848d08be429a015c02b1de6065401690a708d6428c779900d0192111471c88a11fd200ec85a853908a6122c329403ba11a00247c580031f86011c217824700e500b680680c900063f0c22280091f16039409d80371c72141ca9987d51fd242346678e5904fa42d2015c015035e0026004802b00123bcc046819f216600ec0018fc301d600b43d587db05cd00b60018fc3013e01740658117023241bc63b802d215a00240018fc3088a003c1f784968077002402687d10fba3bcc0018fc301d602341734035a2ba417a016c009033e42cc0018fc3005a3f6c075853f0a823bca016c191001100ae0c88fda801340340018fc3001216142c8858b0b1e42b485990b1088a06640ad853b1fb613f412e87d116623bca006c6b50e0627dc290881909b608040294009a01a018c0018fc3027a075c3f287e70f9e25f40068009022d0036006801309fa000c7e18507214e00b4806813d00c6075c3f580470056583c0018fc3008e38e401390b5048e21ec8469049144e5162016c0351de500ae0ad8027216a10bc21990a3196a42b2013c2fd00063f0c398915d092d004e0018fc3201a04f403181d70fce25f43f287cf2a660026004809f1de500360018c77216240340018fc3027a05b412e8fdb033242cc6228ef280070034009892d004e000c020400d804e000c006802d002640340aa802b267e172420681331f163f6c07181430d3a565c79d80d1019e070c856906f213a003c51f402b804e000c0158537008100ae013800d0026403471c802b06321cc402887290692417c85a80bf023a4624024823b214e3e2c21480371c0d00ae382802700060034009900d211a05241e3906f00561ba437391891f16018c20595972506039c7358e771fb500ae0aa8013201a174419090ad1e763bcc0458bea804f003400980272019000e0068013201a000c013c5910b16163c85690b3216205544504003801a00b4009900d00b642c40aa80032276512c29d921f084211042228449214e428c85690b5009600ec068802b081a01e47ed89570d3a091411d81088007016c858800d005a004c806804500061cc49f9806d211a428c856814908561fb2001c05b2162004c8068063008a009c85a8d5500ce46247c580370286075c3f287e70f6e25f43e2806900f60f5485184f1085e42ccb07859d000642b4af98ef280f751e4006802d2bae4adc1168089016e02a479d4069802640347c581431aaa1c1421d800d1c7200bc07180f701f2049cb1681051cea023c034402782aa0034009900d1c72172420681332eae106c7c58fdb005e009c07b80f9126219cc3808de5270639d4a45800b00d345fc94140458026403402d90b1005a429c03490ad084a011403c87ec808b429c212804480cf091c11d8066808b004c806806302aa14dc0158731211a05241e381d720de) (q (ReplayFast.packedGroup 6 0x2314748874d0efe1df4c0d83f90aca04cc666849c805315941078029040a05ea014c02901061c8c26f872d2cfe606a0c2c185030e42e42768f8c830f13bc2758f90830b332486140298aca00a20c1cca71a8100a605f87230e2e1d341f484d91a661b4c397820f0052030a0bdd81b1ed605b6587944081872704af081f2805300a426f86d30e9a5e1c1148265040a0cd466983ad02da064c2a485eb018505b60d3854f3032193414340c3a24607dc3c384e70d3d02fe06180bf0efe15940b697cb229e083cbc38e9082db448c2b296c30e461c5c3a683e9017e1dfc061816d07221cbc396869b00823384b3f9731118905d6be581f681e31d3426f8866817f448c67e8d412d9e448c67e8787018602fc4629787023d02fe06180bf0066099a05fd123017e33f46a081ae8187448c67e80c31a8203c40f7820e81e3448c3978cfd01861e1c6a080f10e9a35b438b872316da5164396816d072205e435584df1a6639e40ba805511ad05d64629585076658b484c909b1f0613b40bd40c38e2e1d3439180f116da05b406185451ada5cc4ae240c3a2461cbc078817902da0e443bf80c30d3607da061d731018503c638b872302ea06b43a680f128b105ee8918da1066a172c6168b0b175642245ad4175a24633f46a0872303061dbc0ba90eb02f505d68918d410ede167c3a686530e9a150c136830d27a605d20c1d12319fa2ecc6a0417b818605d614d81a482db5c748918cfd1a82060cb90416982ae48341364161855e4dd4b6e975882b70d240ad838d26e903361ef84e10199056e0ad82ef19d2058429d82990cde089a0b0c34902b60bbc32d87050dd21ce4348826c82b70d241c68e6c82b30ae4bc54155a2462b7a0a9c2a70e82236c46c88b90f2e18d20a8c7090efe61ea0a7c09d092247349bb8123275e093c2fe4149a24a2a9a0a2c77f258d05068918ac5158e2a0404f8a6c827f067c0c88550827b448c57140b596e615bc5bf40538756476c114805302ea02d4898413b80a6002a09cd6eb03ed04de0508b2e826b129c3058680826719dc20b413182c65272095c2c914e90466ac294a72b01025626686df012901961ca988d025a01940cf816f0256204c0ce8001025e04a41da811928b209ba097ce0d1a2d04ae09481230225049e382874d0dd2249445794a6814b1bcc0524125800e5aca08ec051187d046e4708525004e18f208ccfd90a7e425a08bc02504f502a605497ff198e433a086c0910efe2aba085c68502920cf46204109b09a60dc1158de8820b02d4b4e4069855e01a48eb90ed045e05ec19640fb958a143c57140f9871a000207bc773004503d636982b901f6127a077d1f90ef60f4a076c7030ebd03ae3bf8604811f1c24b61808e81c70e343d980dfae7a0e9cb94865080ff1884041807f0cea398436484090456008a06bc08d1581034e49287b481a32f3c2b88ba8819b118c01140cb819a03440658b8e819b2e040668a0b171503360668b8f01a31bfcb0a8a70819b448c06880cd16822bac5c680d32c7d03465b08333171a29c406888c718a65ae45a040cd819a032c5c040cd819a23643cb8aeb28560e245c640cd94e203341ca920e81a7231c068c65f21e229c4066839507322d040688b771966063437a8b6a81a303442bf8b5081a343c42be8b6b14e203341cc8b410bca1e748d18f212321033632f91cf234e2e2437a8b6b019a2ddc2bf85e516a1033670d8b510af261245c040cb94e25f2c2b98b76818314c443a407d810a01f480780878042171c77f4005800a00361a8811119cd0016345862f000a0d3c39d877d1416339c042807d010e0ac41ba8d4701810016158800522e245540b0800f04a639349be872f141e6142002c15b22f2111415886e90e9e0c449b1817f01960014263800c81971114505853a8193095c72d40c7927e17dc9994081810247aa062c20f0052607c114864d246a0cb4c0640c382ba2702060c19902fe1d4c33540bf82b25d0a05ec441089211b205bc0b7180e15bc5fd40b78aea15c462c40b1b19a2b82055c64f15c502a6bff84ed30f1029e3da8136814b1804783409f873a0aa437b9040813b1054248851a812f03cc34a40958e8e36f2047c74d10b9023641d8cec81175f3c1b9408780620802040c52508b501ee1ce909480f31534769404d8dee0132039c5250ac101b61d5841280d30abc35b40678ea20e42031c2491851018603f810c80bb0f9c051405b8e0614d404181232fb5016602982f480af3b84996404d873a378a025c6671c11011e0bf8022808b32a40508c908077028456b4037804a1c7c238403580de17cc39d402d874a1afc36385db0e6900ae7519044804f15ccc6a40138e06005c39b40098a62257a001c449010d0006000800318ee004c00090b100063f0c0048f8b1d124ff485997e51de6033402b4013800242c400980270b1a42b2013c013000242c40018fc300123e2c63b8587216611acbf293fc8027000485880091f16009c01584ed21665f940018fc308d642b47798431002600b47ed80350f5e217cafb84a91e7611dcb214035800242c40018fc300123e2c09d88ca805b0394ab092410c7100ae0018fc300124ff47c540278002000c63b400180063f0c0048f8b01ca04ec71b800100321614015900d00c6009cacb81d70fca1f9c3e787c5115255d45e984cd0dc6) (ReplayFast.packedGroup 6 0x63405b8c8f2856233440a88cf111e2f3c04986410c760a9c1c086dd022a0b5c5bf81f5023b181c2ff9427281a3a0c64540ff831a02dc647942b119e223c04986410c76047464580ff16fe0ab456340ff823a322c0c68bcf054e024c31d86dd070202dc07f9309191e50ac469879b119a208440a825f04c219044fd89ff06724f6408a888b079207d4073814305220a3cb858c850246514c184830702af1bf49f541239db62d1c2158be505c2621a08ec18d179e0a9c049863b0dba0e0405b80ff2612323ca1588d30f3623344108815119e225c1308641049604745bf833927b2045444593930df60f24185814306120a449f5850528a6179a08ec18d179e0a9c04986dd070202dc07f8c8f2856234c3cd88cd102a097c32089ff023a0cdc1e483cb1a0a0b4c14881d10286182476d84a1029616ec63f913f063d0476382818d016e323ca1588cf11220474091814b882208fa091c18d0e6e1cec37385ff2da2321208ec18d012618ec05b8c8f2856233c447864103ea0e4c150873b0bfe181a07fc18d016e323ca1588cd119e223c5e780930c8218ec15386dd04960e5409791ff1916052c5e780930c82063405b8c8f2856233c447812f0c760e548ff8c8b158e233440a81cb0a4a31fc60584b5094a61d41dd801d0bfe34147008c84816f02dc1c98bcf01260ce45bf885919160cdc0c683810dba18ec3aa88cd05320a9c161882918ba09b400b80d909f62b1a06cc6e70c4a258205bc18d07021b74049863b0eaa233440a8123179d024e5e7818d0702024c40b882f119e46548508b7f031a50ac647838102ae1c145638395243602ec0579855044619bc161818d03ea45fc68286e70c4a180c19b89610f0a1ad405b4093979e0a9c0c683810dba092c44780d903ea04746478657285614bc46688c7102a44cc9ec8d0505ae42845bf833706820eec07383950e0a2b1c07f8c8b0cba229434180930bfe18040b58c850fbe1b9c3e387350542041a08ec897031a0e04161819d232a42845bf83950532615490d8ac70426447c8bf80af0176302c8cd8c5d04da18a43738625023906760c6920511a6282c63f91c5072503665e780d921424814469818d2856323c1c08157a516399a06cc88f179e0a9c0c68395025e2b1c9398c8f285603fc64580d9119903fe0c6865723fe397407f40d9831a50ac4638657111e0e0436e824b0cba22942258157181609ac146901701b261f20abc24b0a4a052e62e8129a7625d22091c5571a090456152979a8227056c11f4039802e00e487340ff8cc2302a06cc4b50ad231fa05bca3b05be47cc054407d80fa078c89d407d816e013c29b85ad02ae067406c86bd0d961b4c362851f0d2a01f46ce40d9816e06442d680d9202a4b5206cc5a103ba4454027822508f2256a05bc19f1cd2005423a40a9816e31ec6078c6080cb512c07f80208087224444785d304c65e4a01cc03903a2232201cc043206600e4375858d21c500e601c81152555010e01c81150e063afc3994039808601947e68123025240cc01c9097022623547e684fd037e1074054403980ca40cc873814b00863f34096812309fa2704af092ed29f6413c832801121d200e402480cf11923aa2021c0650e063f3409690e72066052c02181df01b23c247aa88c90f59010e81990e709fa164c02190e280cb3f340948123025a06c40dc81b705ba13f48738fe3218e3d54871858d1d7a1eec032886f1f42051c74b42dd8e0613f406e81df02260b7435e86e70a32281c054d0e71fc63e8407390d1015210b4b0142dd8e6e1bac39941df8dd21bbc98087368013077c004420f98de31b2014c0290aca0e34b94820e85b30b94c25400b8e9a13e400542cd869e157a164c74126a503ee89180fa8157448c05542c1a246350215ed1230f95011689180448543448cc8e4103a246040a14dd12307210a0e8918e9884ef448c4e24275a2465fba070d12301c10976891905c84b7448c7bd4259a246619a12bd1232569095689192ac84a3448c953424fa2461cf2125d123256509268918dc6848f448c4ec4245a2462822121d1231c39090689189a4847f448c3c3423ba246325211cd123172508de8918b44846b448c5be4233a2462dc2116d1231571089e8918ba6843f448c54e421da2462c1a10dd12314ed08668918c9e842f448c63e4211a2462f02106d12315f508068918ac483fb448c5e641f9a246316a0f9d123191107be8918aac83db448c5c241e9a2462ca20f3d1231935075e8918b568387448c5cc41c1a2462f5a0ded12318c506ee8918a8a836b448c56d41b3a24630420d7d12318e906ae8918be28353448c6564199a24631c20cbd1231841064e8918c24831f448c657418da24632420c4d1231919061e8918aee830b448c59a4183a24629820bdd123162905768918b208267448c64140f1a2462b52061d12317b502fe8918c2c8107448c5f740298052632438b80290106150c891874d2c2a060a041c7230e2e1d341f4802902f2069c891802902f2153c326852b0da605740ee80c321d61e1c62584fa80531d340148d6d017e020c15c980d3042083c2a3840e8107448c39187170e9a0fa40148d6d2fee1cbc39688c5010656141d980f11dce04cc0c292731a8104ce8918a7d14d229545569089155d03c6078874d2cfe57145b6932481071c8c38b97f701e2))) (q (ReplayFast.packedGroup 6 0xde401788e1006a1d240208bc50db615fc5d0806117aa2864990870b23ca2cfa030d89524062f4490b870a806b2384013857307261b6c2ae8035312a480c5e393a10e1500d611f807d26da3554157834926d6479416e402f805a002c131806706fa0de40498bb717b2456c2ac86db099e009c5468e51005e2f84c5e88cf119a223c432803526662f74be185e50942007438540358e060f8c27b85232e5201aa017d89506fd009e01380d0805b4f3c016826300ce0de41a78351069200bc2aa91250556037c1d3846908ea610408782f9140e110cb91806303ba5d2a017c37906fa019c01693cf0692002c95c802504c600d403083490e5a24fc5d8802f012201f42bf807926422cda03ecb3d26422f2a030c569218e21d41d94035869e15a429b804f0c220b6414b8266805f2edc59c9321176900b62b498eb00ce0de466f829501bd0096131806706f20e541dc83b7076a0094ac282af0f664df41a494292f82043c117802d1416081c2cf80de805b0d249be81691fe2021c802402586f209b403e826300ce0de4043808903b2009466f802d01920bcc8b880350406067c32840258112036c0ec806704c601f4043800b06f20d2401980c7025e5b8c2ad8025005e09cc8a9402fad7e09bc01b898702e606b2012c6e9010e00cc1a4806101b60764063834f072a06541379729004a4534b49802f051606dc0798a3a805f192c326802e80c31c0431080610e6500be66a802f053200cc06d86e9013601fcaff94eb08dd026e2208ede80ff1ccc3818a3a804b0094069809b00fe008c8a683f3051611bc325827d0be6300c1f040d384f602ec0db80f324550226033826300fa021c1da83b906f2368c802912504de3b14b94898707fa06947958173022d021e14c823e80fb0ed41dc800b04c6019c1be837903ba15a4c21807d010e337c800808901c65b8a044c55b01c604ba043c78503ba15a41ca83490e5a04bcb71893f0122156c1cd857d20622d0c0658b3b0c026114084870a80fb40148198349025e156cb71400b84c6019c1bc800b07720edc1da807d010e048c9b54087ae9a561203ec087072a08fc0088297011256140bc80ed00fa05b434a407d99be0604802802d00f9022649287a9024d021e3a680890052337c043408985320042005d8d30015021e0c08ca680e31d3467480d28017098c0338379001601c4160802919be060407440718e9a1ba4043834f069224f40bc80ed1afa1b14c64400b84c6019c1bc82bf010e0d2403883b302f2632436284df04de080c0669587001501c6033826306fa0afc043874d06f23f1c038808902220d243a686e901ca0b6c1758f290e361c04864870b229a41842f190bd238e606a072cf9306a21ba41bc915520961b1c189873320c208c4133408986921ba4398871d1ab61b541758f93056a0acc825831320c23a6c3b2407180ce098c1be808707020de409f84df0d8a1b4c29e91551f26080c5e980e500e2002c3e18fdd011205c209fc06706f20446174826e810f1ba41bc8cdf0302021c84883c307824044008802d1e5201f68b8813f00fa5962043ccdf03020b8c17081792d56071c87b87152cb23674088913b0892021a170c3b3055e249417042e399be06042b180e885c34dac9b68d5502c20b76be08f00857f098c0338a87047d098ec6982bf04c60df454442bf857e098c1be82dd17aa03bc5d297cb0ae22f2a16ed7cf00cd0b5e26e80252d790b2e2ae855907250afe3bf826300ce0df41bc82ab279e5ca48f7811f25722e945df857b1795098e15f84a100ce1d2c1be8379224a098c1658041094a0b745cd42cb85561dfc2b491ef0595098e03382bf0942098c155877f0ad2278c165c2df0b61098e1be8067224a0afc250874b06f20b2c13182d705bb19dc22997c3140e126413d826c85af510468a426386fa0afc25082cb094a510433e80ef04c62e7a165d4410cfa2f140fb80ef174215ecb6a42bf80ce0df48928bb106fa019c1bc97290e961ba413686790eca043c15f983b0aaa19b40d642bf851a195c467888f0d0a1a1c32e85ff0e165d1438382710ef1019e1be838100ce546415f8af7103635da15fc0672a32634c1be8381057e2bcc0778a5080cf0df41c08067059615cc13a42cb86fa0e0403393cf0afe2bca15fc37d070215c403342638a7a16142b782632d962e72131cba9004e2e8204ac5bd0129077e2ad9372837f129425141b989724d6a0d8c5730aee07e20ceca7502aa2aac55b812b089d055e5e582a7163d052e1d1972482531bfc3bf887c80cf019c57a41238406047a08ec7210a9503fe23b88cf112e224427e91e50e161804a5588a3117e5b4422f946119dd02de39c80290e65024e05b80932f9e2c8a05bc18d016e2f3c1be809316460e4c15080f8816f024cbd4405d857e0172049c2c30146063405b8c8f2856233440a88cf111e22445e7809304be0984320863b054e0e0436e89fb13fe092c07f812302ae4f646828b7f068204740a58001002e099462e801107764c2407381290bfe5b44642964b19165d2441484d70f2104a612594270252322a0abc18d016e323ca1588cf111e024c320863b03ea181c09182cb03ea063405b8c8f2856231c89988cd10422f3c0498261054e0e042ff940d190a180464586750e02509c2fc8b7f025e084cbba888b06120c1c0a181568247) (q (ReplayFast.packedGroup 6 0x2c7c0ab86a5144a18dc62c86f30a621d6c64384c500a2373a06dc0970cb218cc31d81df0afe231c60b876b224a036a06ec39901ba15fc02f8bca81bb62845d2409181ca03a4048974d191d024607480e5012214f406e4091812203b40ee80f7096216da07bc09700160774000819b2e9d037607280e90122030406e809281db5d3404b80ed0ab60774c5080f701fe02445f08daf018231ca07fc0970016156c36d857f0afa00f40ef8ba5177e231c0a786c281ef025c0058b43172e0e642bf857d03be2d545b788c70bca43c48e78b9081db025c36d8c8f16f600f4c508bca81d3206c072c0e90efe03949638ab681cb0394074812915121dfc04b800b09fa22cc0ce40e9812e2b8403e8ab70afa2b0c2c0817d00c1039604b855b15865c7c04b855b15865ab455b87411512039452f8a25054e2b847ac94df0ee20e540b18671271a20b456c40e5818e2a2404b855b15861d342aa86db15c200f453a8d4909c2038a054c17501ca07dc07796cb015103960748bd501ca025c650829d0016423c9b98b83118e43c48e78c992c96324c4d081632d1607c4036933881d3025cbfb8c7b001603a4650823f00020e1459380b302722e0a074c0e5012e5fdc63d800b26e62334074814b1706133c04b81f710262c9c1649457193103a61d481f681cb025c2ad817518f50376731835a81b7028c5d240ad82c6191a00dc1dd0756006a04bc097031202b406d81970afe15c40c781450431036e06e809701b6063c0aa8259018202b206ec0db031e025c12c80ad0a620b040aa81dd06bd036e0778154815b02b40c781550332036c10c85812e36065a06dc0ad031e15dc0cc40ad82aa206c04b8219033215bc0c44097af960552029c1c107323c6200dc2af003604b438891db00a609341a381cd0a4214740578e44810b0e6c46d88df10421e6c88683c904260a348f840658e0a509c4e7975b25461b02031c6e7008900660fb8aaf0aba037a00ac2770001003e00785ab0a6e1684308820b08d1003e00c80150032111406e815f0042094c007801704cd00660af8019241a0794056826c80330064299806302be006400b853300660b344e0826680c70d2c2af4019a88245b422080192f8628ea00cc72f0e3a1dd4031872f0032005c89d80630e5e006400b815f03420192031c72f01ca34040af806303ca036c04b8695010a13cc0a6409781ca018c6a5809681b7018c0af944280c7076c07283490e3a1cc403197c930f5018e06e80db0dd20de468083b30e9e31b49b182b1032206545b6817f19e250f4143806307ba0c9a072c72f2f66039406d801081cb1cbcbd9815f01ca4bb400840e582be0eac0f240df813e04f2069c07d1561034600580008193230c030409f813e031e33c8770813f026c6728200813707dc046c74b011315c466a8060810f002cc7b406180c22a7c04380a32f92021e0308a9f2e6202245298061153e19e410f808703ee2a3c2ae874b14f6299c6d786ff15220e34329845908aa5ca409d4089843e002c04381f7151e4f54469879b119a205436d8061153e29ecb98836514cd018610f808700c2062a043c21f010e299c0468a7b01362a7c044803c8137021c046877f1eb2458496a408d951e021c533821f0016282c54d86db31ee231c87896e702522a7a043d7ad010d022636d8a8e810f021c3878a9e810f29ec1cc80871526282c54d821f00165ab454886f50b8a2a3a043c21f14f6021c5298349071a023403e8160810f087c5128a9100fb018403e96ad013e021c044857f151d0226030807d2d5a027c043800b03be15fc4638a6710ee43c465d839b01661bdc8d38a7b14a618fcc6896f8810f002c53683930db6630402f8a8080fb027c03e8089010e15fc54c408780fa15fcb2580868133177c07b4089801601f42bf85e1151e02340ef82b7118e43c416391ce810f01f4030808701322a9c044809a8133021c1cc800b19ba0262043c0872f5a29ea04cc09f00164a2c46788910db2196403e82fd00c22a3c54c97ad0ab629ec293816702ca08bca1386750bfe347c2e983e503ea0264bc3856920ca375416b876505761c4a04fd3cf00c1026e54b847f15a502362bf8a7b151e2a64044c6f30da1021e04397ad1509021e03082fd00164a2c36c97ad01fe282c544407d80fa5eb43248061010e01e455f408780fa0e4c36d97ad0c9201840058a0b2c962b0c56086f32fe901e6005928b19ba233c560888f045e509c94485ff0c42188c56187610c2201e203ed6ad00c101e6250875a80c30184bd681f700f243e40fb807901c20184005876900fa08fc03fc387000101f603388c721e215cc9018ac110d229b203cd49f00c1019e00593d525162a9c9a38d93312a2952030c1f70016018446c90fd0f2e019c9ea8a7d073215cc9bc839302c613644928283013e29a2030c1f700161da403c80e100c202343b48573028101e60fb8079073215e4aed8a7a80f3002c8e7857900f24f542ae88c7226601f4c2e8a9880fb1364880835302c61c2c349938d14e6249452e40799552386c547406780161e5c9ea8a7d14aa0e6451c40618ae6002c1c986491582474c9ea405d81aa257a01ad2d7066e5964531833914f21c1439b86e7007649a4049402f870a0002012c1630aaa4802005c00b004a00b602e9360804b028c005c02d004a002c131806706fa) (ReplayFast.packedGroup 6 0x1bcc8e788db003a17fc13d8349030628ac0f7401d81f6335436680ab008e47940da867b08a6058406f91b32756084c41a88bb003a03c4314820b004100761fd80df239e2374447801d0942125207dc09f01f505a6bd6804682c3011c06f839507325c940dd40f784ae037a071d3cf00c102ae11682010afa037a042c34901c60e3466f404d87ea008a023c047009a08b406f805f834a15dc0fb404d808e01343a7805f0dd20ac404281f71e52080404ac17f01ed021602381a480bf07bc023808501e2013410d818300be132c267932b0401017e06f86f70e8622dc46c805e808f07bc10d808501e2037c37b839b235223643a18047030622dc15288db0b7a01343a284cd0402527c116404781be086c37b839b23522374448808501e2195402681ef012a05840da80470bfe02aa0b0c6550c0202ae89481f531e1011e02693630e9e1c043748b6d05621b5433a8e612e260f741158046812b013406f821b0dee0e6c04280f10caa0a340528f07036a17fc9b0827906dd017e06f98b50cce01840cc845d04ae027c06f839b239e02ac07d805f03690216026969f0145013604f821b07660134042828d012a0584078973701be06ec37b839b2352237c3cd828d11b6208440a82a903060ce49bf911104260a1433d809704d6018437181f50b024ff4167416182c2025406f821b0dee0e6c02691a90376021414688db102a0aa41c6818306721b84bdc82d082c35d440424095af66021610d804d0376021413b81ef01be1bdc1cd91a911b20aa489280f10b7a029436f81b52dda19d46558200810b027c06f86f7073646a446f879b11b6197c15490ff079243cc7838337030617fc374893f04f603c4116809503dd013610d809f01be06ec14a8cbb106e0e6c02683c90672060c1d98129071a41b2026c0df043606ec154809f052a0e6c1d9828d009a06d48e7819d010a453419c8269071a060a026c0df0dee0aa41cd93df104206940a681690e02084c0269271066e0f1c0c186e90e72058414195e51b12096214ac37903210a2e40d877f042a39920dcc55b14a9017e0dc805e810b021402f417782ee017a06cc0d900bd083e107805e82b7056c02f42838d76017a002c00500bd09f633e82c0817b02f402f427b8cfa0af2139c67d054109c6518805e84df1ddc02f408b8116017a133d4a900bd098e1b5805e84bb47c402f42599c4a017a02bc05700bd094e766805e849b1a5c02f423faff2017a118c4bd00bd087e3cc805e8433271c02f42078d16017a102c68900bd080e14f805e83e3227402f41e58cfa27720edc90b00bd07366a3805e838f16bc02f407780ee017a0dfc69900bd06dec00805e835b625402f41a59416017a0ced85500bd066667f805e832f484c02f419599fa017a0c8d2b900bd063ebe7805e8317329c02f4189a3e6017a0bfce5300bd05f6313805e82eb216402f4171a406017a0b6caf900bd05a6944805e82cf4a7402f41659056017a0b0d21b00bd055e30a805e82ab189402f41538cfa08fa0a6c61b00bd052e3be805e828b1e1402f41418d22017a09fc68f00bd04f6337805e827719a402f41398c5e017a095c62d00bd04a614c805e824f12cc02f41238982017a08bc1f701be06fc0304111805a028a052c6550149043e36e815281c715a407141098b0a26a2033c37b00cd03fe3bf993e81eb1dfc16240ef8efe397a076c00b202d03ae005927c80d31ba403440bd888a02f2074c00b04b9036e0058cdc801b0e1400640b181ea0c3a04bc37b06c9019e1cd8da680bf019c06d809700be5c6c5f6409780ce03a406d80970016017c000838d070e2c445da80b1018230aa058c0970dba02c402f8a253126313c1d78b6281d3036c075857f0161036e06d80672d9602c402f80410ae6313a06dc05f1556017c61580db01d203bc02f857517d903a606d80b10a7a184a06dc05f008102c6058805f072502c6be580679556017e04b80e900be157403388c72266233400589151232036c1aa86db0e8203fc0958a7526820d84154825f04c202c456c934b099e134c2688c46816303a405880ed0cf203fcc57809700be157403388c7226629d406d800b06aa04ac9a08163228201842b8949d158503feb9880b081ef15c403040ed8162025c074805f0aba002c06d83552e620672058c09701d2017c2c28ae100fa02c2074c0db012e017c2ae85850db65f2c5e480e9191e002c1cc8757118e43c42bc91cf180e525c2f2861281d3017c5e497cb0c26133c02f8bc901b6025c2ae86db0e82002c2b98757119a15c461185e50a4a287c88940e5b162631a06dc0970016036a06ec4cd29a5036e2a6809700be15742c286db01b62b0c5e58757118e43c410a8c8f267215e4b758c0716f61794434911281b7017c2c280db151215bc55b969b1391036e02f80db0e9e15c42b9821519aa308a06dc05f0ade2efc2b996cb17c100c622b80310ac617ac102964704e209aa054c34902c10246028873680bf02a407280e901da025c36d800b0122017c06d85631d5e6054bda80dd0b022e941cc97b724fa307206ec09700162efc1cc927d2f6e31aa06dc0972e36036c0ee96eb01ba156c2bf8ba517f65dc429340dd8396316206dc57d0b02301a02fc0a9279e02a4072974d012e196405480910016039407480ed03ba1b6c06e80db1902017c89286291796)))) (q (q (ReplayFast.packedGroup 6 0x5400e807d151a22cc0a84025803e00540058385003a000200fc0190aca15a40fb912d2f92427a00cc019003e0094086857f01c5006600f8035004a006400a800b01260e6400e839315621b6c37a97f50349007e01a80250032054c00f81f719da049c01f401f804a00d40a981f70032007c04a8ac6803f009401a8019003e0054018807d022500d6b98801e804b007c45980150032009401a803b034a197c4ae86f501a600d400a803b004a069432f895d0de61bd400f857f00c2012455a822f284e089431088350c22013c496404980fa005201dc035004a006400f81a5002a002c000838d007606e452c403b802a0e6400586570dba0a9c51280eb261214fc55880791582592c55f4035802a006456380e5004a15a400c8ac71246249c01280150016000400f838d14c600ec1538abb0a62439c00a800b268e234c3cd88cd102a1b74000838d0b0a16d401a85b103a206940f081e305a6425c1e785cf028e0a3c148835921d100ee26a801500161d0453186dd054e4d1c466974915ba592c01d40258032009466a8cec806307dc00a800b073215cc52c86dd054e5a3437980d6804b009400c80e11d01009600a800b000200940fb8019003e066c0d181a100621ae43668d2f1ae2368c67180e703aa4f942b9803b0ae2018405c9349224233ac0268098806300640fb912103ee006400a807d01122b1a012c0150043002c07c4019b0ba00640fb856319ca005401081952856231c899801f001600940188001220a0122012c0152856233432b82a70dba009400a874115ba2aec1d08aae8093158c0b780c502c60e549c64031803a00540ca865700421b740868025873228940758ab4803333940ca874d0b0a054c22b8cd50aca079403091530af20062010c195003e00540058025009200c41c6809f0002237446c810d112e1e5c01080868063155402a8f59023e02c40184055802a02a446c879718a62952024c025002a07dc2ae8a55003e0e3402a8048804b007c00a800b11e2231c89980c7012e190432f807100920e541c58024818f005400588f1118e43c400f8563013e1c3c054c0150cae0d540058a632b0246a435086ad0dea4c24baf8a56813f007c00a800b124a0e340248001072a043405491a9239e166a04bc015001623c446388cf111e195c04b80250d421a9c36c86db298a01c41c694b7154d025e00f8395073201c4024c74d124a0e346748d94804b005400588f1118e44cc3a6801f004a058c1b186ad2fea01c4492838d009233a455d83ad1b2900960fb80250aee0124038cce514c5012627e80150016012400f4025803e00540058025124a01261c6800100e20a240894025a93a295a00fc02519ca007a023c00b2266465412f82610c8218ecc4888ad1072207c15483970e820ce489581d3022a4f642b383c9019e039c11e816b0fbe1f8c3f087c70fe6203c08381fb0526037409a93eb114e0124183401f804a007c06381f6803f005400f809f012e0e5c01298911072011c046801500161d5c466881503fe296204bc015013e007cc488839008e002c06f80f10ab2296404b8811102a44cc4668941232903c6012828b03ed037e6728025802a027c00f800b3182009455d85b3099a2aba012c01f072e005404f98911072002cc60804714c60ce41e4828d0552037c0308025158e03c43ab88cd102a5ee468240f1802a03962ad8aae804b4404012910481bf007c1cb8015013e002cc6082a901be5ab400c81312401037e23b801f072e005404f98911072002cc60804714c644ac0e88ced0a620434496401f808e0054527801f14f22894055c07d14d5007e1aa80df14d605440fb801f00c215c405540df803e0184145857503ed033608080c98ad2069a055cce514d9011e02380ab019229b406f8a6b0af6033206fc047019229b4055835502a2026a066c01f00c1032600a800b013e011c05580c90eae231c89986e9019a29ac69d84850546058c1b183951765033606681f7002a002c04f8047015603243ab88cd10ca039453440cd808e02ac3b480f525ad032653480150aba07dc15587708157011c04f8355002a002cac28a7900fa29ac37a857d2fea29b42bb826703ed011e04f8355002a002cc6083970552011c05583b3158e2abc267855b22161bec56e838d1bd600040868153011502ae00a800b071a0004055809f008e03243ab88c72266465432098c102960054005826d003e0a3408b40ab802a002c05540c9802a002c07080ab8efe03e2023cce5002a027c00598c1071a0004086874d06aa0ecc0a98029117a337c023409f8056005436d86d9029100ae00a86db1b81008600a86db0db22a9c03e893f1bd62a8466985ff01922aa200ec01500fa043200ac015003a0084116875d08ae0072010c02b0306037c07b8020808f11840c5402b871a005600e874d008e1c1400a818306920abc38c807126d60cc48ba8159019a09fc32940158042037c1618015073200aa00ac02106aa00740148014805702ac161802106aa007402380df04ee027ca6b93d703de462480c802b045a12ac8bf409f80420d5416182770002011c15c82bb01e2027c010801d01be054cb56822d01ef36ec0f740f1803a1d34261818a8157015400e402182d206ea00ec01d034a03da00ec1610156027c100804701be03ec8f2835719aa06d40dd86b90b7e) (q (ReplayFast.packedGroup 6 0xe6be58bc90006024c32f800b0cae5c6c00fc01931ee233c463888f21e25b9c5a696eb07562e7c1cc80eb23fe301200cc6db072500260058657270a03ac5bc400380125c6c5e4801900862c2436e8039119a00243a080ef17e2028406884cf0ab6306c1c3887517520a9c5f888650a4613dc1f1800316b24d2c5198c1e8007000c60f83a103962ffa001c3ab2dfa509c00f822f067e000c090841e8087006400480ef004100e632b883d17e10066004804d0756077401c80190c8e462406440398012013402183ab3142197c32b8163007222b446c91ff0396014201cc00b21fa1e5c04386a700720e641b140518afa2e745998bf880870eac0ee80432e9d0136c5080092e36197c0ee8657009a058c02886db107a15f446788c7111e43c4b738b3716960e6450a80eb0de214c43ad8b5300ab128433a985f0bfe4d3411581dd0c8e032408291891b210146026816317362d24844864715fd0136005804d173601ec5a4404d8ab621e429388d92dce2cda01cc87917350026c5080390ae62f240a9800906ce2ea2025cbc9009100e6c508bc902a600241b38ba080130024009cbc902a60d9a004cbc90016005c1c68bc900122c0c2b98b088013002c1538bc902a6005c0048013006a0ce45ac8573169d00d60058ec911a61e6c46688150dba45a4168401387320e5c5ac4009875600d41d5804b0ae6002c00480130ade2ffa009cc1f0ab23b244638657009a19142978163025a1c141d580390142068460d81c50dce4bdc05780510025013e09680f300e5013632b8741114a0d743c18bf0801315cc0058ec9118e44cc9c681630ade2ffc09680088097002c76488cf111e1b7432b8c130cbe0e648ff80eb181901261c68016808760a4b4981730086020200ac06b002a22f2021c223024217f201dc7050dce082c02792f7012100d6a13833f0c42014403240318dd2018a017cbc9000900ae101826c804b0d24157977b02b5005e0a98000801f04a41434009800a005c2b28009221e28ea004c017003200140e780090342067c00796cb0049003e06a84fd12be003c01580008013169c004402b9f8e424424d8f92804b054c0c84017800a00640ee8025002e006400281cf005601740a9851b01aa076405d8ec7005d005e01280190a66005c0af84c8805f006400281d90e0611d42508207005e0894291986c805f00140b68763003207643818473005e048c1038203044a09741108058805f006400281cf01aa07640e3821f217e14cc101402bad960012012cbb3000a073cb6780bb1475008e0bb8004803f43b4a1385f1067e47b4a3f40198392001200ac4b709761a52006c65f21fe0f341e4810b1e0d00160028195001a00140d281f70032005454680930e9e025200ac015000a0694006807d225900360c48005801a0854002801f021a054a00fc015001a002c03f4005801a085400a801f000a01f4896839f0bf50016002802b002a002c00f81f731ee15dc46390f12dce02aa00fc00d002a0014005807d005663dc01188c721e25b9cb8f801e80475eb4006401f94d615f4536400d802a006400f81f700462a342bb800c804700643a5801f03ee339466a8d14803f0054002801914a250ac469879b118e43c446688150dba002c00f8a6527b25b9c19c81f5151a3d641ca81eb0791007e00a80050032294436e800b0e0a007c2b48537129614c45468a7f0afa1bd42c08a812fea018493c80b12d860e5433d91030b4603f446b898b04522554011401f80321c3c546865f0e0a00540028a512856233c44788970dba195c00f8a852c961c2c37980eb072a00942ff88fb0bd2012c146821330a60182012c6e7002a006405b8a810afa003200fc0190e1e2a3400a800514a250ac467888f0cae00943009163003d009600c870f151a197c00a800514a2002c385861d21da08942ff843d1db6128430893ae803f0054a1588cf11221b7432b8601003b5ee42e94005802a002c00c8005005e2a1494588cf0db20094546874b003a195c00f8cd50086018200fc019000a00bc5428025151a1bfc00e86e90bfe180438586712cde5c4c01881f7003e02dc0468a80803f1ba400e8019000a0094546870b0ce259bcb89803103ee007c16f808f308e15c454040318efe252ca77402f803200140128a8d005e1dfc01885ff127d00c60fb8019000a00c46f5870a80630064002801d002a197453e86db0aba37fc8d7402f803200140128a8d0dfe005400e86570016000453e86db31ee233c447802f0bfe185c385865d1bfe1a0a017c6e90e6a0b94a0640258ed200740028019002a002c0128a652b0a216c9c24025803200140248a7f0dea1da400e82c3002a002c53e86db0afa63dcbfa8a81072a16043a6811900d201842d186b30e15007600c800503122a3400a805f001b01f453f4005800a005400583850002043400e802f004a1d3c00680a700620e4c55886db0dea5fd41ca94a71be500c600a800b070a00040178005021a0074018928b03be5a7c5534031918e43c42be96e72e2229aa017c1a5000b00540058005042a054c0174005870a001400a800b03ee009400f803101c242ac2c8900a80630e1415881cd06e90096195801f80625e4400a800b004a00c400f97c9070a000413e8703041e33b2018c025003e00642b28a810136006400a807d1519009600f80250032) (ReplayFast.packedGroup 6 0x16c0ed86e710661ef40b1817d2285006615383992d1a1bcc63c857f1819005e0178f19036615fc10b4015800205dc0208015002e07040f681e90dee0ce4371880d02525ee200bc015000205dc02086db29b6005c2bf8019007a08fc5a7401995ee02cc59f4017978a00f45ba4015805e00040bb82751e322f645c38b2b14220e5c00981db03ea4f644088815226623344a090a0802700bc64b80a129b6024a008cc5f144a2c92006c041005e31fc78c855b18ca092c0888bd91b5e2e1c0ad8b2b001a05d464e400d854e002c1d088cd03bd00260d2800180020012003c6e72411000e0d781c31ba200d2000c009005e000c0068f1900020e34ba3973d0ad205ccb94803709910006003802f001a00240018f192e9a006c1398011030a011437198a10356040c15393cf0002064c132974d04960304a06970b035e17fc37c81a8801b0444006800300264f3cba68244801b00340048003002e006410681fd038215fc00a82268033006400f800d0006002400b815d279e15fc10e401f803207743ad973d003e63bc10483a6803f14c4381806f1b0a0e9a00ace51071a07743818531002a1d6a00cc0090732000c0068017003607a4892823b014a079c2f2824e802f5d3426c98bf03d21c0c2d4400d801200bc003800305860034b7580192e9a0a6c0e08053002e406409281bc80330034b758009000e000c00c81fd042e36ec0e581f88033000c00f824f048a007c003800d2dd6000c00c857f044d006626786e307320a9c1bd864300da006200fc007099e0034b7586e3058600240178003279e070402982751b760a9c32181bd0de604b404e81e6801b00340048007000662840f6974d046a133c0ee86e30586091c11b82491b760dec11986430de608e40a78038801b0b0c32f801b0012001c00196e70dee43cc46e88db11be0dec44788150f360b54c5097cb04ea07f49e7857f0019006e00f802f00425d34125801b31425e341468007000609cc0e18185008a040c04980c1279e09ac37184cf035e37440fa80358dfa62740d4401f805e0084ba6824b00366284bc680070006007c11b81fd041a5b9c37b82a5099e1b8c46d934b104223fc38591110186084c8b3401f8006006c010978d05220024124803b030e007c27e8043078a0f1c01a401f82f64f3c00f4043af1a000c00d803b030e5b9c46f879b11ba223c37b800700425d340ae84cf04926284123802f03ba0a343ad84a131d6197c87f864307961a0436b83370bfe09ea01dc00300365e3412498a1048e0084ba680070dc636ec1bd804300ce00ea021c00706f636ec371800300365e3412498a1048e0084ba6829100120f1c01a803b846a08cc26786430de608e42f280398afe075a01ac65f089a01ea010c01b31425e341488009005e001c0018f19038207b40f482750cbe092419c806700f636ec226401bb1425e341468009005e001c00183ab2dfa006c0a98f190382014c0f381e91c861bcc8e782a72f96236c3a2821680370a341d590cb3142000c00d80210732089c2c081cb0421008600d83bf005e5d340ee978d000e000c13980451d8a0ff40108f2a803700bcba683ab2f1a001c001801b04e6011477b83fd1e7e0086057803a803f160410e401b80060a341d5974d2196072c122401983960952004c003003200bcbe580930ae200240c940198b0a000c009d7cb0012093a006c21d0482089c0748399054e0032003c0030012020c00380bf002615d402040138106001c05f974d0726206c2be8862800f001cb658862800f001c2bc8040800f5d340034009a79e004a003c57f0725000e001800b001263dc46390f100365b9c00396b917925f2c2bf801f010a00647058deb019602b44d0401f8016012c003401b800e2f2400d82730041006ebe58bc9000e5ae4005800931ee231c8998003176e012400d96e316ca02b49a0401b88ee006cc96400780062f24be5801f0126001c026801f17925f2c0498007006a000c2bd81cb185d001e01a97cb1792007c049800b001263dc4638877000611dc139855b2e7603440b1803917ea001c02740398cae156c267800b03ba24b429180cd0eb100d65e4801f2f96024c01c800b001263dc46688650006198432b804304e6133c2b8855b0af603441c3803503ba24b42b485b70182148c81984a1162e279427b875902863b6c076842f0f4d00d65788b8716562f6419c83970069010e00197cb1792007c0498043009b15c4020404380160024c7b88cd102a007c5e48b1316ca4f640fa97cb0126028462480030cc20774373970b189a0b249d88c2f0eb612846c685dc807317544e6401faf96000c004801f001663dc46390f10b025b9c89988cf111e11dc5e486570afe2b9c5b398a10032382c706870d0af24e3430f81630a62077402a93ae803f15fcb758581003e2ee40e5811a803f002cc7b8581119e223c3308657073203ac2bc82ad18f2072c62b4019801663dc46390f12dce00642bf8b788033195c075857f025d002600180090ae21b6c5e48019071a010406886d9224a15fc07f40198dba1b6c2bf8b1280131b6cbe5839280075f2c00180192f962f240018093003e00e4004839900865bac08d404397925f2c001809331423832004c00b31ee231c87896e70cae46a407586f5104600242f28b66803f5f2c5e480030126197c0058657003d))) (q (q (ReplayFast.packedGroup 5 0x514006807d0ab205340aa80330eae2334038806f00f2133c2b88021059200d4065826f00090076000818f000217fc0a08155029a00740a28573001900760008145000200741ca808a803b04440068031026607cc0ae81fd0de61b841bd82a727be43fc43f801c806300f401891cf01b618ec46c8b1b1d0a2f1a01ecb1d0e161b7401e8579144a2de40028823180900c6379866300164c4406d93a4801f0034000812703e2059c01f8492801300040b28cd4800700040048045009a01942df80030062014c02a870303b605b40aa81ad041607d48a680430dc60444027806d0e8e52f409e8283001e132c87d8dc50d6a1462022c001000600c409d81b7034a003424e804a80070004018800302ae01dc0b6812904a610dc11840038002002401881db229a07d40b6805100aa133409e8129035a010c371827108ca097400791a1031601a4036873f000500c603f802b00890026004802baf960012004c001009201140aa816d0062002402883f70416016406c8c3f0a6a00aa02cc001069a081c1414025800206940124049800a00244c7805080130124004800c809315bc02440338db21b74019403580b201bc01a404b84a201f42b8804a80ff00040c7402f805e2842001c02f000500c6017803080fb00bc049407b805e02d203cc02f026d01ce0178108804f00bc0134045805e0112038c02f050101be01780a080db00bc081406b805e2bc2034c02f2795019e0178bf480cb00bc1214063805e2d92030c02f1785017e0178b1680bb00bc5ac405b805e2ea202cc02f18150156017886280a700bc0e14051805e06ba027c02f0355013601781a8809700bc0c94049805e0632021c02f030901060178b08807700bc57e4039805e2f7201bc02f18d100d60178c1a806700bc5974021805e329200fc02f1625006e0178c48803300bc5db4017805e2fc2009c02f185d0046008800102ca098a008c005005e5f2c00880130a6a28ea009c001040a004c0008011017a080a008c001001a23240ec82050e760044009c13d037d0046000803302460934238400d800a00040c7800c801f04f4007400d805e004c0068f19037a16040d9802f1e32000410c825a801b00bc009800102ee005c00880410db6004c006803d16d236ec574400d80020032008c013000201040ba80190022003600a800c802300041cc86a50022198c37991cf142a043c0ca8b18803300bc0008177002f2f645dd857d178a00560bc8196802700bc0008177002a05d4292832f002e004c31e8bd8802f00bc5958b190afe2c0a009c02f008200040bb801502ea149419780170db604b41d58275054e00640098c1318fe) (ReplayFast.packedGroup 4 0x6e2928034802f00240088013000600342ae86db00164f544668865002a007403e84cf003200c400b800480331ba41a497b1187e148cbbe9374802f149402040158012006400840138022002400a8013002e006600296b302f2047200bc001002e007c00a801302220064001800b0012003400e807d059601c49a381db0dce23340fa88151a0a0cdc61f8190802f00440128004802b0004002801500fa15ec007801680230014008800d00365f2c03d401b8002006c008807f02ee0004001800b001a4f54466881510ca231c36d855d0e8201ac0108daf099a631c01d807507c605b401c40218002000c005800d00be01849ec83970d4648040fa804703b601bc01b401b8022002403180130042000400180290db206b400d40298002018c001802d071a0064c49807d027a1d34014865319be0602010c0010006002c017801f00664f640fa81db00e2008403e4033800600bc0058811102a44cc46687550c76028c8ca80188023003ca6d807d00220004018818f00690046000800d29b601f40ed81f50ae20042018c5710019004600080030016003400b805d0db64f544668815031e4f64020400980120042010c0010aca632426f8056803b0004010801d0006002c0a2800d025604e4395813f071a00142af8e948043000400e80030016)) (q (ReplayFast.packedGroup 3 0x342b9800f002215e458040118002000c0068573000e05c458e86f30cc662dc1c9400f8002000c006800b0ae60e640038a39211215e446c91cf001e05c401e400f800215cc5a681751809002e0068009004e000411f80048013536c003c02b000600340d88001022200ac001800d0596002c2b9839326e6231c8788009000e473c5dc8c57211e05d45b340098056000c006839900e5001e2bb800c800700040ca80010006004403e800504de019a001c0050002044400b801500fa00240088013000600342ae86db00164f544668865003a133c00c8031102a006c0b681db07c607d427b8523000e0cdc661800f00b5) (ReplayFast.packedGroup 1 0x40d28001004600040c780050006000411f40038012001c1278002800f001ca6d800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43162 : (runProg 6 (evenMask 217) (s43162,get4 s43162 0) p43162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h87 h96 h102 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s43162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7440,(R u1 Z4 1)⟩,⟨Z892,Z4648,Z892,Z892⟩,⟨Z1788,Z5725,Z1788,Z1788⟩,⟨Z2667,Z6506,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z171 68),Z3750,(R Z7677 u64 64),(R u68 Z171 68)⟩,⟨(R u87 Z1174 87),(R Z4971 u15 15),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u47 Z1986 47),Z5824,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2880 u64 64),(R Z6700 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z440,(R Z4087 u15 15),Z440,Z440⟩,⟨Z1347,Z5365,Z1347,Z1347⟩,⟨(R u47 Z2196 47),Z6078,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6872 u70 70),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4416,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1513 32),Z5488,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2418 47),Z6309,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R u124 Z3301 124),(R Z7127 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,Z7472,(R u65 Z25 65)⟩,⟨(R u87 Z944 87),Z4676,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,⟨(R u124 Z2700 124),Z6548,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),Z3799,Z7744,(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u86 Z1224 86),(R (R Z5012 u15 15) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2030,Z5849,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z6758 u70 70),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z525,(R Z4116 u15 15),Z525,Z525⟩,⟨Z1379,Z5395,Z1379,Z1379⟩,⟨(R Z2241 u111 111),Z6142,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3090 124),Z6938,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4538,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1591,Z5535,Z1591,Z1591⟩,⟨Z2493,(R Z6346 u64 64),Z2493,Z2493⟩,⟨Z3352,(R Z7169 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,Z7514,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4716,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5770 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6594,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R Z7786 u64 64),(R u4 Z335 4)⟩,⟨Z1282,(R Z5031 u15 15),Z1282,Z1282⟩,⟨(R u102 Z2068 102),(R Z5974 u70 70),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2935 121),(R Z6788 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4293,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),Z5425,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2320,Z6198,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z745,(R Z4569 u106 106),Z745,Z745⟩,⟨(R u32 Z1617 32),Z5557,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,Z7252,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R Z7604 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z4950 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z5798,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R Z6650 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z384 u70 70),(R Z3935 u106 106),(R Z7836 u64 64),(R Z384 u70 70)⟩,⟨Z1320,(R Z5053 u15 15),Z1320,Z1320⟩,⟨(R u121 Z2128 121),(R (R Z6026 u64 64) u70 70),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2955 57),(R Z6833 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4354,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R Z5467 u106 106),Z1469,Z1469⟩,⟨(R u102 Z2376 102),Z6254,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3206 u118 118),Z7070,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u78 Z797 78),Z4616,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1706,Z5583,Z1706,Z1706⟩,⟨Z2613,Z6454,Z2613,Z2613⟩,⟨Z3446,(R Z7387 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7448,(R u1 Z12 1)⟩,⟨(R u86 Z901 86),Z4652,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1794,Z5730,Z1794,Z1794⟩,⟨Z2673,Z6518,Z2673,Z2673⟩⟩,⟨⟨Z175,Z3759,Z7688,Z175⟩,⟨(R u87 (R Z1179 u85 85) 87),(R Z4975 u15 15),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2007,Z5830,Z2007,Z2007⟩,⟨(R Z2885 u64 64),(R Z6718 u70 70),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z464,(R Z4093 u15 15),Z464,Z464⟩,⟨Z1363,Z5372,Z1363,Z1363⟩,⟨Z2209,Z6094,Z2209,Z2209⟩,⟨(R u121 Z3037 121),(R (R Z6880 u64 64) u70 70),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z639,(R Z4516 u106 106),Z639,Z639⟩,⟨(R u86 Z1535 86),Z5494,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u47 Z2456 47),Z6316,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7477,(R u65 Z29 65)⟩,⟨(R u87 Z954 87),Z4690,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1828 4),(R Z5754 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z6553,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z303 u15 15),Z3823,Z7754,(R Z303 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5016 u15 15) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u38 38),Z5862,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2920 57),(R Z6766 u70 70),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z532,(R Z4120 u15 15),Z532,Z532⟩,⟨Z1387,Z5401,Z1387,Z1387⟩,⟨Z2264,Z6154,Z2264,Z2264⟩,⟨(R u124 Z3094 124),Z6942,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4549,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1595,Z5541,Z1595,Z1595⟩,⟨Z2497,Z6358,Z2497,Z2497⟩,⟨Z3359,Z7191,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,(R Z7530 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4720,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R Z5778 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6602,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7796 u64 64),(R u4 Z345 4)⟩,⟨Z1300,(R Z5036 u15 15),Z1300,Z1300⟩,⟨Z2081,(R Z5986 u70 70),Z2081,Z2081⟩,⟨(R u121 Z2939 121),(R Z6800 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4308,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1424 124),(R Z5454 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2339,Z6212,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7023,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4582 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5561,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7277 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3715,Z7641,(R u4 Z158 4)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R Z4956 u15 15) u106 106),(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨(R u102 Z1955 102),Z5806,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2833 117),Z6658,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4059 u15 15),(R Z7851 u64 64),(R u1 Z396 1)⟩,⟨Z1328,Z5320,Z1328,Z1328⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6838 u64 64) u70 70),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4367,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1474,Z5474,Z1474,Z1474⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6272,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3211,(R Z7081 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u38 38),(R Z5710 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6470,Z2635,Z2635⟩,⟨Z3471,Z7412,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7460 u64 64),(R u1 Z16 1)⟩,⟨Z914,Z4660,Z914,Z914⟩,⟨Z1803,Z5736,Z1803,Z1803⟩,⟨(R Z2691 u60 60),Z6533,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z192 1),Z3780,(R Z7704 u64 64),(R u1 Z192 1)⟩,⟨(R u32 Z1202 32),(R Z5003 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z5837,Z2016,Z2016⟩,⟨Z2903,(R Z6725 u70 70),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z478 78),(R Z4102 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1370,(R Z5378 u106 106),Z1370,Z1370⟩,⟨Z2224,Z6112,Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z6904,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4522,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1545 78),Z5499,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u47 Z2463 47),Z6326,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3323,Z7141,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,Z7484,(R u65 Z33 65)⟩,⟨Z967,Z4701,Z967,Z967⟩,⟨(R u4 Z1836 4),(R Z5761 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6564,Z2715,Z2715⟩⟩,⟨⟨Z316,Z3829,(R Z7762 u64 64),Z316⟩,⟨(R u121 Z1268 121),(R Z5021 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u102 Z2058 102),Z5914,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2927 57),(R (R Z6778 u64 64) u70 70),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z541,(R Z4274 u106 106),Z541,Z541⟩,⟨Z1391,Z5411,Z1391,Z1391⟩,⟨(R u124 Z2274 124),Z6174,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),Z6978,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z732,(R Z4554 u106 106),Z732,Z732⟩,⟨(R u87 Z1599 87),(R Z5545 u106 106),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2501 u111 111),Z6374,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3376,Z7200,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,Z7567,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4938 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),(R Z5788 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),Z6622,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R Z7814 u64 64),(R u4 Z352 4)⟩,⟨Z1310,(R Z5041 u15 15),Z1310,Z1310⟩,⟨(R u57 Z2091 57),(R Z5994 u70 70),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2943 121),(R Z6821 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4316,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),Z5458,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2346,(R Z6232 u64 64),Z2346,Z2346⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z758,(R Z4588 u106 106),Z758,Z758⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨Z2581,Z6428,Z2581,Z2581⟩,⟨Z3424,Z7295,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,(R Z7659 u64 64),(R u68 Z163 68)⟩,⟨(R u87 Z1160 87),(R Z4960 u15 15),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5812,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u117 Z2843 117),(R Z6670 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4066 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,Z5326,Z1335,Z1335⟩,⟨Z2154,Z6054,Z2154,Z2154⟩,⟨Z2999,(R Z6844 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R Z624 u14 14),(R Z4384 u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1496,Z5479,Z1496,Z1496⟩,⟨(R u47 Z2403 47),(R Z6292 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3258 u111 111),Z7107,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z851 65),Z4632,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1738 u38 38),(R Z5716 u106 106),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2649,(R Z6489 u64 64),Z2649,Z2649⟩,⟨Z3489,Z7423,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7466,(R u65 Z21 65)⟩,⟨(R Z940 u23 23),Z4671,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1814,Z5741,Z1814,Z1814⟩,⟨Z2696,Z6541,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3793,Z7736,(R u65 Z219 65)⟩,⟨(R u87 (R u86 Z1212 86) 87),(R Z5007 u15 15),(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2026,Z5843,Z2026,Z2026⟩,⟨(R Z2907 u118 118),(R Z6744 u70 70),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4107 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1375,Z5390,Z1375,Z1375⟩,⟨(R Z2236 u111 111),Z6126,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3086 124),Z6932,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4530,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1557 32),Z5508,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,Z6334,Z2472,Z2472⟩,⟨Z3337,(R Z7157 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5766 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),(R Z6568 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u87 Z323 87),Z3837,Z7772,(R u87 Z323 87)⟩,⟨(R u121 Z1276 121),(R Z5027 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2064,(R Z5962 u70 70),Z2064,Z2064⟩,⟨(R u121 Z2931 121),(R Z6782 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,Z4284,Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z5421 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2287 124),Z6186,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3102 124),Z6992,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z737,(R Z4562 u106 106),Z737,Z737⟩,⟨(R u32 Z1609 32),Z5551,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2505 u111 111),Z6394,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3384,Z7234,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3684,(R Z7587 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),(R Z4944 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5792,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2758 53),Z6632,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,Z7828,(R u68 Z367 68)⟩,⟨Z1315,(R Z5047 u15 15),Z1315,Z1315⟩,⟨(R u121 Z2121 121),(R Z6008 u70 70),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R (R Z6828 u64 64) u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4340,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1458,Z5463,Z1458,Z1458⟩,⟨Z2351,Z6242,Z2351,Z2351⟩,⟨(R Z3182 u64 64),Z7038,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z785 78),Z4600,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1694 65),Z5571,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6446 u64 64),Z2602,Z2602⟩,⟨Z3430,(R Z7352 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,Z7667,(R u68 Z167 68)⟩,⟨(R u87 Z1164 87),(R Z4965 u15 15),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u47 Z1979 47),Z5818,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6682,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4080 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5334,Z1339,Z1339⟩,⟨Z2159,Z6064,Z2159,Z2159⟩,⟨(R u57 Z3013 57),(R Z6857 u70 70),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4398,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1500,Z5483,Z1500,Z1500⟩,⟨(R u47 Z2409 47),Z6302,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3263 u111 111),Z7119,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z885 u22 22),Z4644,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1762 u106 106),Z5720,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z6493,Z2661,Z2661⟩,⟨Z3496,Z7429,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7442,(R u1 Z8 1)⟩,⟨(R u86 Z895 86),Z4649,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1789,Z5726,Z1789,Z1789⟩,⟨Z2669,Z6510,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z172 68),Z3753,(R Z7681 u64 64),(R u68 Z172 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),(R Z4972 u15 15),(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨(R u47 Z1995 47),Z5826,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2881 u64 64),(R Z6710 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z456,(R Z4088 u15 15),Z456,Z456⟩,⟨Z1349,Z5366,Z1349,Z1349⟩,⟨Z2198,Z6080,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6873 u64 64) u70 70),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4418,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u86 Z1531 86),Z5490,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u47 (R Z2423 u15 15) 47),Z6310,(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨(R u124 Z3302 124),Z7128,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z948 87),Z4678,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1822 4),Z5749,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2701 124),Z6549,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),Z3800,(R Z7747 u64 64),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1235,(R (R Z5013 u15 15) u106 106),Z1235,Z1235⟩,⟨Z2036,Z5852,Z2036,Z2036⟩,⟨(R u57 Z2916 57),(R (R Z6763 u64 64) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z526,(R Z4117 u15 15),Z526,Z526⟩,⟨Z1381,Z5396,Z1381,Z1381⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R u124 Z3091 124),Z6939,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4540,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1592,Z5537,Z1592,Z1592⟩,⟨Z2494,(R Z6348 u64 64),Z2494,Z2494⟩,⟨Z3353,(R Z7172 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7520,Z88⟩,⟨(R u4 Z987 4),Z4717,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z5772 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z6597 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,Z7787,(R u4 Z339 4)⟩,⟨Z1288,(R Z5032 u15 15),Z1288,Z1288⟩,⟨(R u102 Z2070 102),(R Z5978 u70 70),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2936 121),(R Z6789 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4296,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),Z5427,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2326,Z6202,Z2326,Z2326⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7016,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z748,(R Z4570 u106 106),Z748,Z748⟩,⟨(R u32 Z1618 32),Z5558,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6409,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3412,(R Z7256 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3696,(R Z7617 u64 64),(R u4 Z155 4)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z4951 u15 15),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u117 Z1917 117),Z5800,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6652 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z387,Z3954,(R Z7839 u64 64),Z387⟩,⟨Z1322,(R Z5056 u15 15),Z1322,Z1322⟩,⟨(R Z2131 u106 106),(R (R Z6028 u64 64) u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2956 57),(R Z6834 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨Z1470,(R Z5469 u106 106),Z1470,Z1470⟩,⟨(R u78 Z2378 78),Z6262,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3207,Z7071,Z3207,Z3207⟩⟩,⟨⟨(R u78 Z799 78),Z4618,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨Z2623,Z6458,Z2623,Z2623⟩,⟨Z3447,(R Z7394 u64 64),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7449,(R u1 Z13 1)⟩,⟨(R u86 Z903 86),Z4653,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1796,Z5731,Z1796,Z1796⟩,⟨Z2678,Z6526,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z176 1),Z3762,Z7695,(R u1 Z176 1)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R Z4977 u15 15),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2009,Z5831,Z2009,Z2009⟩,⟨Z2893,(R Z6719 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R Z466 u14 14),(R Z4094 u15 15),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R Z5373 u106 106),Z1364,Z1364⟩,⟨Z2217,(R Z6098 u64 64),Z2217,Z2217⟩,⟨(R u121 Z3038 121),(R (R Z6883 u64 64) u70 70),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z640,Z4518,Z640,Z640⟩,⟨(R u78 Z1536 78),Z5495,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u47 Z2458 47),Z6318,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3318,(R Z7136 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R u87 Z956 87),Z4691,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1831 4),(R Z5757 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),Z6556,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3826,Z7755,(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1253 57),(R (R Z5017 u15 15) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2053 u38 38),Z5865,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2921 57),(R Z6767 u70 70),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z535,Z4260,Z535,Z535⟩,⟨Z1388,Z5402,Z1388,Z1388⟩,⟨(R Z2266 u60 60),Z6162,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3095 124),(R Z6945 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4550,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R u87 Z1596 87),(R Z5542 u106 106),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2498,Z6361,Z2498,Z2498⟩,⟨Z3372,Z7194,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R Z7538 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4730,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z5781 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2743 117),Z6606,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,Z7801,(R u4 Z346 4)⟩,⟨Z1302,(R Z5037 u15 15),Z1302,Z1302⟩,⟨Z2083,(R Z5989 u70 70),Z2083,Z2083⟩,⟨(R u121 Z2940 121),(R Z6808 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4310,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),Z5455,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2342 u111 111),Z6214,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7025,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4584 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5562,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,(R Z7282 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R Z7642 u64 64),(R u68 Z160 68)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R Z4957 u15 15),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118)⟩,⟨(R u102 Z1961 102),Z5807,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2834 117),Z6660,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z5321,Z1329,Z1329⟩,⟨Z2147,Z6042,Z2147,Z2147⟩,⟨(R u121 Z2977 121),(R Z6839 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4368,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1476,Z5475,Z1476,Z1476⟩,⟨(R u78 Z2390 78),Z6274,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3233 u64 64),Z7084,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4626,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u38 38),(R Z5712 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,Z6474,Z2639,Z2639⟩,⟨Z3472,Z7415,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,Z7461,(R u1 Z17 1)⟩,⟨Z917,Z4668,Z917,Z917⟩,⟨Z1805,Z5737,Z1805,Z1805⟩,⟨(R Z2692 u60 60),Z6534,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z193 1),Z3784,Z7710,(R u1 Z193 1)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5004 u15 15),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2022,Z5839,Z2022,Z2022⟩,⟨Z2904,(R (R Z6730 u64 64) u70 70),Z2904,Z2904⟩⟩,⟨⟨(R Z490 u106 106),(R Z4104 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,(R Z5381 u106 106),Z1372,Z1372⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨(R u124 Z3083 124),(R Z6916 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4524,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5501,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2465,Z6328,Z2465,Z2465⟩,⟨Z3325,(R Z7144 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7485 u64 64),(R u65 Z34 65)⟩,⟨Z970,Z4702,Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z5762 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R Z6565 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u87 Z317 87),Z3830,(R Z7765 u64 64),(R u87 Z317 87)⟩,⟨(R u121 Z1270 121),(R Z5022 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2059 102),Z5935,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z2928 57),(R Z6779 u70 70),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z543,(R Z4275 u106 106),Z543,Z543⟩,⟨Z1392,Z5414,Z1392,Z1392⟩,⟨(R u124 Z2276 124),Z6176,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3099 124),(R Z6981 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z733,(R Z4556 u106 106),Z733,Z733⟩,⟨(R Z1602 u96 96),(R Z5546 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2502 u111 111),Z6378,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3378,(R Z7201 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,Z7576,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4941 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5789,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u118 118),(R Z6626 u64 64),(R (R u117 (R Z2752 u85 85) 117) u118 118),(R (R u117 (R Z2752 u85 85) 117) u118 118)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R Z7817 u64 64),(R u4 Z353 4)⟩,⟨Z1311,(R Z5042 u15 15),Z1311,Z1311⟩,⟨(R u57 Z2093 57),(R Z5998 u70 70),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2944 121),(R Z6822 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4326,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5459,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2347 u111 111),Z6234,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3179 u64 64),Z7032,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4590,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6430,Z2582,Z2582⟩,⟨Z3425,Z7303,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,Z7660,(R u68 Z164 68)⟩,⟨(R u87 Z1161 87),(R Z4961 u15 15),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5813,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u117 Z2844 117),(R Z6672 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4067 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5329,Z1336,Z1336⟩,⟨Z2155,Z6058,Z2155,Z2155⟩,⟨(R u57 Z3010 57),(R (R Z6847 u64 64) u70 70),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4388,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1497 u85 85),Z5480,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u47 Z2404 47),Z6294,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3259,Z7112,Z3259,Z3259⟩⟩,⟨⟨(R Z859 u85 85),Z4634,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u102 Z1739 102),Z5717,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2658,(R Z6490 u64 64),Z2658,Z2658⟩,⟨Z3491,Z7426,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7467 u64 64),(R u65 Z22 65)⟩,⟨Z941,Z4672,Z941,Z941⟩,⟨Z1815,Z5742,Z1815,Z1815⟩,⟨(R u124 Z2697 124),Z6542,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R (R Z225 u70 70) u85 85),Z3794,Z7737,(R (R Z225 u70 70) u85 85)⟩,⟨(R u87 Z1215 87),(R Z5008 u15 15),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2027 u111 111),Z5845,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2908 u118 118),(R (R Z6747 u64 64) u70 70),(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨Z517,(R Z4108 u15 15),Z517,Z517⟩,⟨Z1376,Z5391,Z1376,Z1376⟩,⟨(R Z2237 u111 111),Z6129,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3087 124),Z6933,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4532,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1560 32),(R Z5532 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2480 u64 64),Z6336,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3339,(R Z7162 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,Z7510,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4707,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5767 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u87 Z327 87),Z3839,Z7778,(R u87 Z327 87)⟩,⟨(R u121 Z1277 121),(R Z5028 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2065,(R Z5966 u70 70),Z2065,Z2065⟩,⟨(R u121 Z2932 121),(R Z6785 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4288,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,Z5422,Z1396,Z1396⟩,⟨(R Z2290 u106 106),Z6190,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3103 124),(R Z7000 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z739,(R Z4564 u106 106),Z739,Z739⟩,⟨(R u32 Z1611 32),Z5552,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2506,(R Z6398 u64 64),Z2506,Z2506⟩,⟨Z3385,(R Z7237 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3689,Z7593,(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),(R Z4945 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z5794,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R Z7829 u64 64),(R u68 Z377 68)⟩,⟨Z1316,(R Z5049 u15 15),Z1316,Z1316⟩,⟨(R u121 Z2123 121),(R Z6010 u70 70),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z6829 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1459,(R Z5464 u106 106),Z1459,Z1459⟩,⟨Z2354,Z6246,Z2354,Z2354⟩,⟨Z3183,Z7042,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z786 78),Z4602,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u118 118),(R Z6448 u64 64),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3441,(R Z7361 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,Z7671,(R u68 Z168 68)⟩,⟨(R u87 Z1165 87),(R Z4968 u15 15),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u47 Z1982 47),Z5819,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6686 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4082 u15 15) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z5338,Z1340,Z1340⟩,⟨Z2161,Z6066,Z2161,Z2161⟩,⟨(R u57 Z3014 57),(R Z6859 u70 70),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4400,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1501 32),Z5484,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u47 Z2412 47),Z6304,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u124 Z3291 124),Z7120,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z887 u22 22),Z4645,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨Z2663,Z6494,Z2663,Z2663⟩,⟨Z3498,(R Z7433 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7443 u64 64),(R u1 Z9 1)⟩,⟨(R u86 Z897 86),Z4650,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1790,Z5727,Z1790,Z1790⟩,⟨Z2670,Z6512,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z173 68),Z3754,(R Z7684 u64 64),(R u68 Z173 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),(R Z4973 u15 15),(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2000,Z5827,Z2000,Z2000⟩,⟨(R Z2883 u64 64),(R Z6712 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4090 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨Z2204,Z6082,Z2204,Z2204⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6874 u70 70),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z637,Z4420,Z637,Z637⟩,⟨(R u78 Z1532 78),Z5492,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨(R u124 Z3307 124),Z7129,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,Z7474,(R u65 Z27 65)⟩,⟨(R u87 Z950 87),Z4686,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1825 4),Z5752,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2703 124),Z6550,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z281,Z3801,Z7749,Z281⟩,⟨(R u57 Z1239 57),(R (R Z5014 u15 15) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2038,Z5856,Z2038,Z2038⟩,⟨(R u57 Z2917 57),(R Z6764 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z529,(R Z4118 u15 15),Z529,Z529⟩,⟨Z1384,Z5398,Z1384,Z1384⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨(R u124 Z3092 124),Z6940,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4547,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨(R u87 Z1593 87),Z5538,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2495,Z6350,Z2495,Z2495⟩,⟨Z3355,(R Z7187 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,Z7522,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5773 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z6598 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R Z7790 u64 64),(R u4 Z340 4)⟩,⟨Z1296,(R Z5034 u15 15),Z1296,Z1296⟩,⟨(R u102 Z2071 102),(R Z5982 u70 70),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2937 121),(R (R Z6792 u64 64) u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4298,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,Z5429,Z1422,Z1422⟩,⟨Z2328,Z6206,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7018,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z752,(R Z4574 u106 106),Z752,Z752⟩,⟨(R u32 Z1620 32),Z5559,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6410,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3710,(R Z7629 u64 64),(R u4 Z156 4)⟩,⟨(R u86 Z1113 86),(R Z4952 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u102 Z1951 102),Z5801,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2818 53),Z6654,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3971,(R Z7842 u64 64),(R u1 Z389 1)⟩,⟨Z1325,(R Z5317 u106 106),Z1325,Z1325⟩,⟨Z2141,Z6030,Z2141,Z2141⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6835 u70 70),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z618,Z4365,Z618,Z618⟩,⟨Z1471,(R Z5472 u106 106),Z1471,Z1471⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6266,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3208 u118 118),Z7076,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z809 u96 96),Z4619,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1720,(R Z5708 u106 106),Z1720,Z1720⟩,⟨Z2632,Z6462,Z2632,Z2632⟩,⟨Z3469,(R Z7397 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R Z7452 u64 64),(R u1 Z14 1)⟩,⟨Z905,Z4656,Z905,Z905⟩,⟨Z1799,Z5733,Z1799,Z1799⟩,⟨Z2689,(R Z6530 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z180 1),Z3763,(R Z7696 u64 64),(R u1 Z180 1)⟩,⟨Z1182,(R Z4978 u15 15),Z1182,Z1182⟩,⟨Z2010,Z5833,Z2010,Z2010⟩,⟨Z2895,(R Z6720 u70 70),Z2895,Z2895⟩⟩,⟨⟨Z469,(R Z4095 u15 15),Z469,Z469⟩,⟨Z1368,(R Z5374 u106 106),Z1368,Z1368⟩,⟨Z2219,(R Z6100 u64 64),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z6900 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z641,Z4520,Z641,Z641⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5497,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u47 Z2459 47),Z6322,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7479,(R u65 Z31 65)⟩,⟨Z958,Z4692,Z958,Z958⟩,⟨(R u4 Z1833 4),(R Z5759 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),Z6561,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3827,(R Z7758 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u57 Z1254 57),(R (R Z5019 u15 15) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2055,Z5868,Z2055,Z2055⟩,⟨(R u57 Z2922 57),(R Z6768 u70 70),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z538,Z4270,Z538,Z538⟩,⟨Z1389,Z5406,Z1389,Z1389⟩,⟨(R Z2267 u60 60),(R Z6166 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3096 124),(R Z6958 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4551,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R u87 Z1597 87),(R Z5543 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2499,Z6362,Z2499,Z2499⟩,⟨Z3373,Z7196,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R Z7551 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R Z5782 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6610,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R Z7802 u64 64),(R u4 Z347 4)⟩,⟨Z1305,(R Z5038 u15 15),Z1305,Z1305⟩,⟨(R u57 Z2086 57),(R Z5990 u70 70),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),(R Z6812 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4311,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),Z5456,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2344 u111 111),Z6226,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4585 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5564,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3420,(R Z7289 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,Z7643,(R u68 Z161 68)⟩,⟨(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R Z4958 u15 15),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5809,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u117 Z2835 117),Z6666,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4062 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,Z5322,Z1330,Z1330⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨(R u121 Z2979 121),(R Z6840 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4380,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1479,Z5476,Z1479,Z1479⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6286,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3244,Z7086,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R Z5713 u106 106),Z1736,Z1736⟩,⟨Z2645,Z6478,Z2645,Z2645⟩,⟨Z3475,Z7418,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7462,(R u1 Z18 1)⟩,⟨Z926,Z4669,Z926,Z926⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨Z2693,Z6537,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3787,Z7728,(R u65 Z212 65)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5005 u15 15),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨(R Z2024 u111 111),Z5841,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2905,(R Z6733 u70 70),Z2905,Z2905⟩⟩,⟨⟨Z493,(R Z4105 u15 15),Z493,Z493⟩,⟨Z1373,Z5388,Z1373,Z1373⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u124 Z3084 124),Z6917,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4526,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2467,Z6330,Z2467,Z2467⟩,⟨Z3327,(R Z7151 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R Z7488 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z5763 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z6566 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u87 Z321 87),Z3833,(R Z7768 u64 64),(R u87 Z321 87)⟩,⟨(R u121 Z1271 121),(R Z5024 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2060 102),(R Z5954 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 Z2929 57),(R Z6780 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z544,Z4280,Z544,Z544⟩,⟨Z1393,Z5417,Z1393,Z1393⟩,⟨(R u124 Z2278 124),Z6178,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3100 124),Z6982,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z734,(R Z4558 u106 106),Z734,Z734⟩,⟨(R u32 Z1607 32),(R Z5547 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2503 u111 111),Z6382,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3649,(R Z7577 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5790,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2754 53),(R Z6628 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,Z7819,(R u68 Z365 68)⟩,⟨Z1312,(R Z5045 u15 15),Z1312,Z1312⟩,⟨(R u57 Z2095 57),(R Z6002 u70 70),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),(R Z6823 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4330 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨Z2348,Z6236,Z2348,Z2348⟩,⟨(R Z3180 u64 64),(R Z7033 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4592,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1689 65),Z5568,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6436,Z2585,Z2585⟩,⟨Z3427,(R Z7306 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,Z7665,(R u68 Z165 68)⟩,⟨(R u87 Z1162 87),(R Z4962 u15 15),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5816,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6674,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4068 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z5332,Z1337,Z1337⟩,⟨Z2156,Z6061,Z2156,Z2156⟩,⟨(R u57 Z3011 57),(R Z6852 u70 70),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4392,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1498 u85 85),Z5481,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2406 47),Z6298,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3260 u111 111),Z7114,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z864,Z4636,Z864,Z864⟩,⟨(R u102 Z1744 102),Z5718,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z6491 u64 64),Z2659,Z2659⟩,⟨Z3493,Z7427,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7468,(R u65 Z23 65)⟩,⟨(R Z942 u23 23),Z4673,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1816,Z5743,Z1816,Z1816⟩,⟨Z2698,Z6544,Z2698,Z2698⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3795,(R Z7740 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u87 Z1218 87),(R Z5010 u15 15),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2028 u111 111),Z5846,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2909 u118 118),(R Z6748 u70 70),(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4114 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1377,Z5392,Z1377,Z1377⟩,⟨(R Z2238 u111 111),Z6130,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3088 124),Z6934,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4534,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1566,Z5533,Z1566,Z1566⟩,⟨Z2491,Z6342,Z2491,Z2491⟩,⟨Z3341,(R Z7166 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,(R Z7511 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5768 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6578,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z329,Z3841,(R Z7781 u64 64),Z329⟩,⟨(R u121 Z1279 121),(R Z5029 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,(R Z5970 u70 70),Z2066,Z2066⟩,⟨(R u121 Z2933 121),(R Z6786 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),Z5423,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,Z6193,Z2295,Z2295⟩,⟨(R u124 Z3104 124),Z7005,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z742,(R Z4566 u106 106),Z742,Z742⟩,⟨(R u32 Z1612 32),Z5554,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3690,Z7595,(R u4 Z152 4)⟩,⟨Z1018,(R Z4947 u15 15),Z1018,Z1018⟩,⟨(R u117 Z1911 117),Z5795,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),Z6638,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R Z7832 u64 64),(R u68 Z378 68)⟩,⟨Z1317,(R Z5050 u15 15),Z1317,Z1317⟩,⟨(R u121 Z2125 121),(R Z6014 u70 70),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z6831 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4349,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1461,(R Z5465 u106 106),Z1461,Z1461⟩,⟨Z2360,Z6250,Z2360,Z2360⟩,⟨Z3200,(R Z7052 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z788 78),Z4606,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1700 65),Z5576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u118 118),Z6450,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3443,(R Z7369 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R Z7672 u64 64),(R u68 Z169 68)⟩,⟨(R u87 Z1172 87),(R (R Z4969 u15 15) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1984,Z5821,Z1984,Z1984⟩,⟨Z2859,(R Z6688 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4084 u15 15) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5339,Z1341,Z1341⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R (R Z6868 u64 64) u70 70),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4404,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1504 32),Z5486,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u47 Z2413 47),Z6306,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u124 Z3295 124),Z7122,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z888,Z4646,Z888,Z888⟩,⟨Z1782,Z5723,Z1782,Z1782⟩,⟨Z2665,Z6498,Z2665,Z2665⟩,⟨Z3500,Z7436,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3522,Z7447,(R u1 Z11 1)⟩,⟨Z899,Z4651,Z899,Z899⟩,⟨Z1791,Z5728,Z1791,Z1791⟩,⟨Z2672,Z6514,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z174 68),Z3756,(R Z7687 u64 64),(R u68 Z174 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),(R Z4974 u15 15),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2004,Z5828,Z2004,Z2004⟩,⟨(R Z2884 u64 64),(R Z6716 u70 70),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4092 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1362,Z5371,Z1362,Z1362⟩,⟨(R u47 Z2207 47),Z6086,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z3036 121),(R Z6879 u70 70),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z638,(R Z4514 u106 106),Z638,Z638⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5493,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u47 Z2455 47),Z6314,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R Z3314 u96 96),Z7132,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3587,Z7475,(R u65 Z28 65)⟩,⟨Z952,Z4688,Z952,Z952⟩,⟨(R u4 Z1827 4),(R Z5753 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2704,Z6552,Z2704,Z2704⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3806,(R Z7753 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1242 57),(R (R Z5015 u15 15) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨(R u57 Z2918 57),(R Z6765 u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z531,(R Z4119 u15 15),Z531,Z531⟩,⟨Z1386,Z5399,Z1386,Z1386⟩,⟨Z2255,Z6150,Z2255,Z2255⟩,⟨(R u124 Z3093 124),Z6941,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4548,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R u87 Z1594 87),Z5540,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2496,Z6354,Z2496,Z2496⟩,⟨Z3357,Z7190,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,Z7527,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4719,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5774 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z6600 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R Z7793 u64 64),(R u4 Z341 4)⟩,⟨Z1299,(R Z5035 u15 15),Z1299,Z1299⟩,⟨(R u102 Z2072 102),(R Z5984 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2938 121),(R Z6795 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4306,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,Z5430,Z1423,Z1423⟩,⟨Z2330,Z6210,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4576 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1623 32),Z5560,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6412,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R Z7264 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3713,Z7637,(R u4 Z157 4)⟩,⟨(R u86 (R (R Z1123 u70 70) u85 85) 86),(R Z4955 u15 15),(R u86 (R (R Z1123 u70 70) u85 85) 86),(R u86 (R (R Z1123 u70 70) u85 85) 86)⟩,⟨(R u102 Z1952 102),Z5802,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u53 Z2820 53),Z6656,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4058 u15 15),(R Z7845 u64 64),(R u1 Z392 1)⟩,⟨Z1326,Z5319,Z1326,Z1326⟩,⟨Z2143,Z6034,Z2143,Z2143⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6837 u70 70),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z619,Z4366,Z619,Z619⟩,⟨Z1472,Z5473,Z1472,Z1472⟩,⟨(R u78 Z2384 78),Z6270,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3209 u118 118),Z7080,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨Z1726,(R Z5709 u106 106),Z1726,Z1726⟩,⟨Z2634,Z6466,Z2634,Z2634⟩,⟨Z3470,Z7399,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7456,(R u1 Z15 1)⟩,⟨(R u86 Z908 86),Z4658,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1802,Z5734,Z1802,Z1802⟩,⟨(R Z2690 u60 60),(R Z6532 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3778,Z7701,(R u1 Z186 1)⟩,⟨(R u32 Z1200 32),(R (R Z5002 u15 15) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2013,Z5834,Z2013,Z2013⟩,⟨Z2902,(R Z6721 u70 70),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z472 78),(R Z4096 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1369,(R Z5375 u106 106),Z1369,Z1369⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨(R u121 Z3040 121),Z6902,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z651,Z4521,Z651,Z651⟩,⟨(R u86 Z1544 86),Z5498,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u47 Z2461 47),Z6324,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3321,Z7140,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨(R u87 Z961 87),Z4693,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1834 4),(R Z5760 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),Z6562,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u87 Z315 87),Z3828,Z7759,(R u87 Z315 87)⟩,⟨(R u121 Z1265 121),(R (R Z5020 u15 15) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u38 38),Z5871,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2926 57),(R Z6773 u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z540,Z4272,Z540,Z540⟩,⟨Z1390,Z5407,Z1390,Z1390⟩,⟨(R Z2268 u60 60),(R Z6168 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3097 124),(R Z6970 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4552,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨Z1598,(R Z5544 u106 106),Z1598,Z1598⟩,⟨Z2500,Z6370,Z2500,Z2500⟩,⟨Z3375,Z7197,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R Z7563 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4937 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),(R Z5785 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z6614,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R Z7811 u64 64),(R u4 Z351 4)⟩,⟨Z1309,(R Z5040 u15 15),Z1309,Z1309⟩,⟨(R u57 Z2089 57),(R Z5992 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),(R (R Z6817 u64 64) u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4312,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),Z5457,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2345 u111 111),(R Z6230 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7027,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4586 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5565,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3422,(R Z7292 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R Z7651 u64 64),(R u68 Z162 68)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R Z4959 u15 15),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5810,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6668,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4064 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5325,Z1331,Z1331⟩,⟨Z2151,Z6050,Z2151,Z2151⟩,⟨(R u121 Z2981 121),(R Z6843 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4382 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1495 u85 85),Z5477,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2402 47),(R Z6290 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3246,(R Z7094 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),Z4629,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1737 u38 38),(R Z5715 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2648,Z6486,Z2648,Z2648⟩,⟨Z3488,Z7421,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7464,(R u65 Z20 65)⟩,⟨(R Z938 u23 23),Z4670,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1813,Z5739,Z1813,Z1813⟩,⟨(R u124 Z2694 124),Z6538,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R Z7729 u64 64),(R u65 Z214 65)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5006 u15 15),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨(R Z2025 u111 111),Z5842,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2906 u118 118),(R Z6740 u70 70),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4106 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1374,Z5389,Z1374,Z1374⟩,⟨Z2235,Z6122,Z2235,Z2235⟩,⟨(R u124 Z3085 124),(R Z6931 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4528,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1554 32),Z5505,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2469,Z6332,Z2469,Z2469⟩,⟨Z3331,Z7156,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,Z7495,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4705,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5764 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),(R Z6567 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z322,Z3835,Z7771,Z322⟩,⟨(R u121 Z1274 121),(R Z5025 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,(R Z5958 u70 70),Z2061,Z2061⟩,⟨(R u121 Z2930 121),(R Z6781 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z545,Z4282,Z545,Z545⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨(R u124 Z2285 124),Z6182,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3101 124),(R Z6991 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z736,(R Z4560 u106 106),Z736,Z736⟩,⟨(R u32 Z1608 32),(R Z5550 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2504 u111 111),Z6386,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3651,Z7586,(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4943 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5791,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2755 53),Z6630,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3881,(R Z7822 u64 64),(R u68 Z366 68)⟩,⟨Z1313,(R Z5046 u15 15),Z1313,Z1313⟩,⟨(R u57 Z2097 57),(R Z6006 u70 70),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2946,(R Z6825 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z583 68),Z4338,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,Z5462,Z1450,Z1450⟩,⟨Z2349,Z6238,Z2349,Z2349⟩,⟨(R Z3181 u64 64),(R Z7036 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4596,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z5570,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6442,Z2601,Z2601⟩,⟨Z3428,(R Z7342 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,(R Z7666 u64 64),(R u68 Z166 68)⟩,⟨(R u87 Z1163 87),(R Z4964 u15 15),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z6676,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4078 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5333,Z1338,Z1338⟩,⟨Z2157,Z6062,Z2157,Z2157⟩,⟨(R u57 Z3012 57),(R (R Z6855 u64 64) u70 70),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4396,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1499 u85 85),Z5482,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2407 47),Z6300,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3261 u111 111),(R Z7117 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z879,Z4642,Z879,Z879⟩,⟨(R u102 Z1750 102),Z5719,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z6492 u64 64),Z2660,Z2660⟩,⟨Z3495,Z7428,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7470,(R u65 Z24 65)⟩,⟨(R Z943 u23 23),Z4674,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨Z2699,Z6545,Z2699,Z2699⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3797,Z7743,(R (R Z250 u14 14) u38 38)⟩,⟨(R u86 Z1221 86),(R Z5011 u15 15),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2029 u111 111),Z5848,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2911 u118 118),(R Z6749 u70 70),(R Z2911 u118 118),(R Z2911 u118 118)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4115 u15 15),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1378,Z5393,Z1378,Z1378⟩,⟨(R Z2240 u111 111),Z6138,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3089 124),Z6935,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4536,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1590 87),Z5534,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2492,Z6344,Z2492,Z2492⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7513,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z5769 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6580,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z3854,Z7782,Z334⟩,⟨(R u121 Z1280 121),(R Z5030 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2067 102),(R Z5972 u70 70),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2934 121),(R Z6787 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4291,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),Z5424,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2299 47),Z6194,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3105,(R Z7008 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z743,(R Z4567 u106 106),Z743,Z743⟩,⟨(R u32 Z1614 32),Z5555,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,Z7250,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,(R Z7596 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z4948 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z5797,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2808 53),Z6646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3886,Z7833,(R u68 Z379 68)⟩,⟨Z1319,(R Z5052 u15 15),Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R Z6022 u70 70),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),(R Z6832 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4350,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,(R Z5466 u106 106),Z1464,Z1464⟩,⟨(R (R Z2372 u14 14) u38 38),Z6253,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R Z3205 u118 118),(R Z7067 u64 64),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z793,Z4608,Z793,Z793⟩,⟨(R u65 Z1703 65),Z5580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2611 u118 118),Z6453,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3445,(R Z7382 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3749,Z7676,(R u68 Z170 68)⟩,⟨(R u87 Z1173 87),(R Z4970 u15 15),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u47 Z1985 47),Z5822,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2878,Z6694,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4086 u15 15),Z436,Z436⟩,⟨Z1346,(R Z5363 u106 106),Z1346,Z1346⟩,⟨(R u47 Z2194 47),Z6074,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6870 u70 70),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4414,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1507,Z5487,Z1507,Z1507⟩,⟨(R u47 Z2415 47),Z6308,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R u124 Z3296 124),Z7126,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z890 u22 22),Z4647,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1787,Z5724,Z1787,Z1787⟩,⟨Z2666,Z6502,Z2666,Z2666⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43162 ok43162)
