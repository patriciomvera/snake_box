import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s38409 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249067261) (lf 6125057700878335901710) (lf 90117)) (node (lf 99517413499043) (lf 1008908577555300357) (lf 1153040265150922822) (lf 99517413499043)) (node (lf 140750240546976) (lf 9298167915131978907694) (lf 140750240546976) (lf 140750240546976)) (node (lf 107598678076773038304280644) (lf 1022405085738827788) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1384581) (lf 3260721) (lf 8560117993903508357140) (lf 1384581)) (node (lf 33538124898341) (lf 1080981567239487574) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698504331) (lf 981886979388588090) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052578913616040) (lf 1022407285701640218) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14027071633) (lf 3359079) (lf 6789140497428692369440) (lf 14027071633)) (node (lf 16174686377) (lf 1080990363466727526) (lf 16174686377) (lf 16174686377)) (node (lf 5973401671) (lf 1144034160575987790) (lf 5973401671) (lf 5973401671)) (node (lf 13577312605488510795824) (lf 1044959919931719728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 1035922479140667397) (lf 8560118003799113007142) (lf 10805797013)) (node (lf 1405154423310975000) (lf 9298122878036193493036) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980353243) (lf 9371972927815693402198) (lf 16980353243) (lf 16980353243)) (node (lf 8121147495) (lf 666609714691473420) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204359) (lf 3416479) (lf 1044913185855340558) (lf 1204359)) (node (lf 10847144904496058220550) (lf 119855827861582) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490495683) (lf 837768492375031860) (lf 13490495683) (lf 13490495683)) (node (lf 57731273252903) (lf 1022401787338113038) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3522875) (lf 6493947550754970746902) (lf 10403045515)) (node (lf 1062946280693907620) (lf 1117012562409111557) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298741900) (lf 8855401027962940342330) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1958115) (lf 1130500274231050272) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 855771894291857440) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1135043454465704056) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1144046255204073550) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 124808529051708) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214813719) (lf 95666437783598) (lf 990888681219260464) (lf 2214813719)) (node (lf 136901614280857) (lf 9150611975841031946284) (lf 136901614280857) (lf 136901614280857)) (node (lf 1040481) (lf 8855464095949909688410) (lf 1040481) (lf 1040481)) (node (lf 66528305946681) (lf 1153018271025725452) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1220741) (lf 3178773) (lf 1153042460416114702) (lf 1220741)) (node (lf 3825541157) (lf 138547525812302) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575462789254) (lf 1116991671688134708) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454243941) (lf 1022399588717477908) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187981) (lf 3211601) (lf 1153012774138593302) (lf 1187981)) (node (lf 97318524510375) (lf 1035951066443415559) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716473473078722576) (lf 9371954898024021098554) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389500973) (lf 124805576097828) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429642899) (lf 3391869) (lf 1153040262600785952) (lf 14429642899)) (node (lf 101716973740181) (lf 810742496564248620) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 1144034160575987796) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007219) (lf 140754334236734) (lf 2007219) (lf 2007219))) (node (node (lf 4228046863) (lf 1135002772535476270) (lf 8117540271112959230008) (lf 4228046863)) (node (lf 9224227823600260169882) (lf 8043618181331607306286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288929) (lf 9150612004428334268512) (lf 6510288929) (lf 6510288929)) (node (lf 9445854497302812360920) (lf 5534689832924518449166) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 204805) (lf 3195173) (lf 7231862348601457147924) (lf 204805)) (node (lf 1400875) (lf 131950321729620) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8855446060660679245876) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205353373736) (lf 1022401787874983958) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288473615) (lf 3359067) (lf 720660606801412122) (lf 3288473615)) (node (lf 62125695688749) (lf 1035953267681312868) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 136347495596110) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 1022431475763118118) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 131950321729543) (lf 990882084149493796) (lf 14563877015)) (node (lf 16577405079) (lf 981879282807193644) (lf 16577405079) (lf 16577405079)) (node (lf 6107521051) (lf 1117024657037197396) (lf 6107521051) (lf 6107521051)) (node (lf 8121131061) (lf 140752723771472) (lf 8121131061) (lf 8121131061))) (node (node (lf 2885984291) (lf 1026919680013271092) (lf 140752253059132) (lf 2885984291)) (node (lf 17114325167) (lf 1026916379263664174) (lf 17114325167) (lf 17114325167)) (node (lf 141302345375905) (lf 9371981942711529554020) (lf 141302345375905) (lf 141302345375905)) (node (lf 14020088513050675347516) (lf 1153003977508569102) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548871) (lf 17249067249) (lf 8560027918612425900046) (lf 548871)) (node (lf 125905692598437) (lf 1080966174210916410) (lf 1153042464845299792) (lf 125905692598437)) (node (lf 13356277955) (lf 9150611976940543574062) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 1022418279878557708) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646737) (lf 3473717) (lf 972858889278554132) (lf 1646737)) (node (lf 33538393350157) (lf 1135024762163740677) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513093) (lf 1080966172667134010) (lf 15906513093) (lf 15906513093)) (node (lf 892971) (lf 124804905009178) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3178857) (lf 1153012774809681952) (lf 1812111379)) (node (lf 3959857203) (lf 1135033558256893957) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1117015860944044110) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363505) (lf 138001057808440) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832328853) (lf 1116987273641295877) (lf 1153030367398641702) (lf 14832328853)) (node (lf 11511308765289616048152) (lf 8486484153190006341676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843421) (lf 9298239994716249522262) (lf 1843421) (lf 1843421)) (node (lf 17114800375) (lf 1153003977374351372) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335435) (lf 3211529) (lf 7305793436785970806798) (lf 1335435)) (node (lf 15503532199) (lf 125353251864654) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9371783757939645825076) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 1022413881966198798) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624369291) (lf 3178821) (lf 1153006177068728342) (lf 13624369291)) (node (lf 1062946280693858444) (lf 1135026961187028997) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 8265123232001670463546) (lf 5436465223) (lf 5436465223)) (node (lf 1859787) (lf 1022424878290599968) (lf 1859787) (lf 1859787))) (node (node (lf 10182981044251920580612) (lf 3424627) (lf 7969849211738563002400) (lf 10182981044251920580612)) (node (lf 33538661834789) (lf 1144050653854679160) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287332425) (lf 981902372551442516) (lf 53332287332425) (lf 53332287332425)) (node (lf 958547) (lf 138003473989692) (lf 958547) (lf 958547))) (node (node (lf 2214780943) (lf 981880385204600878) (lf 1153025970023153712) (lf 2214780943)) (node (lf 34638710399003) (lf 9371981911925203976236) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523571279) (lf 8855473103149164445786) (lf 8523571279) (lf 8523571279)) (node (lf 13872496543863466033208) (lf 972854491232043020) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3293461) (lf 6051252713483388846100) (lf 122887)) (node (lf 7046897705) (lf 139647037456462) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 8265105214304626065460) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 1022408384810631188) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3342673) (lf 855766396733718550) (lf 5301739535)) (node (lf 131403519221927) (lf 1080987063388209159) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206673) (lf 9298185936127558189114) (lf 15101206673) (lf 15101206673)) (node (lf 16175177901) (lf 1022431475628900388) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797335) (lf 3506557) (lf 8560036937906308562980) (lf 2214797335)) (node (lf 134702591025301) (lf 8412526040109193527340) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930377) (lf 1117015860944044116) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023603) (lf 1022438074846249028) (lf 2023603) (lf 2023603))) (node (node (lf 1318945) (lf 98961281417221) (lf 936853181466918972) (lf 1318945)) (node (lf 68723570810925) (lf 9371783754641110941742) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 9150621011627589025888) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445854497302006923448) (lf 8559955861018387841038) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 598033) (lf 3162407) (lf 1153011674492731412) (lf 598033)) (node (lf 3959775267) (lf 138547525812308) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 8486529193584326639668) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 1022413882503069718) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957261) (lf 3195229) (lf 1153011674895384602) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1080989263955099748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 1008923970718318670) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 140752723427366) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416458905) (lf 810742494416699397) (lf 1153025969217847332) (lf 12416458905)) (node (lf 16577454247) (lf 1135001672419491884) (lf 16577454247) (lf 16577454247)) (node (lf 1126020867820175514) (lf 1144050653250650196) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 7852564565) (lf 140752723837016) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476983971) (lf 1035926879402246196) (lf 1153035866567475262) (lf 11476983971)) (node (lf 12819308721) (lf 9150548926545760272430) (lf 12819308721) (lf 12819308721)) (node (lf 1153045214430625952) (lf 9372063007504822370404) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445872513900345131228) (lf 7010456380421731205134) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 7010555459613533536270) (lf 286739)) (node (lf 8412490009117514285188) (lf 1144016568389681157) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 9150620984139798331438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 1022425976460066828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3227961) (lf 8560145015501272629268) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 1144031962157006934) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906513037) (lf 963872580610719802) (lf 15906513037) (lf 15906513037)) (node (lf 811051) (lf 1022431474957811738) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 3359083) (lf 7969786161343779700768) (lf 10403094675)) (node (lf 1482931) (lf 1144040758115811430) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 1080989262411497550) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 1022431476971077688) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14832377997) (lf 1144008872278605868) (lf 8117396151526836600880) (lf 14832377997)) (node (lf 16711622837) (lf 9371927868729675431980) (lf 16711622837) (lf 16711622837)) (node (lf 6510305359) (lf 9372081014206750490710) (lf 6510305359) (lf 6510305359)) (node (lf 17114783975) (lf 1153009474932572172) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597603) (lf 3326217) (lf 8117459183229922230286) (lf 1597603)) (node (lf 15503581351) (lf 131948912164869) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 1080962874132250676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1022424877082640398) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206973497100812292) (lf 3293509) (lf 720658407778156566) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 1144034161046044762) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 9150566947541339553850) (lf 5302181903) (lf 5302181903)) (node (lf 1663147) (lf 1022438072430329888) (lf 1663147) (lf 1663147))) (node (node (lf 12147925139) (lf 3375481) (lf 1153029267484344352) (lf 12147925139)) (node (lf 33538930286613) (lf 1144052852877934716) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 1117010363385823316) (lf 66526426865689) (lf 66526426865689)) (node (lf 974899) (lf 17180680252) (lf 974899) (lf 974899))) (node (node (lf 270351) (lf 1035923580867362862) (lf 1044936275599523896) (lf 270351)) (node (lf 94905178124558541550665754) (lf 9372080991117006307372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 712783) (lf 9150666044325327929434) (lf 712783) (lf 712783)) (node (lf 136905775325369) (lf 8117450174931155845132) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1171591) (lf 3227927) (lf 7010483405318030360596) (lf 1171591)) (node (lf 15637749927) (lf 123154228576340) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 8265123228703135580212) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 855765299705135124) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 1153025968278323222) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 1135030259721961477) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1080987069898621072) (lf 9298276008120105762874) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2072813) (lf 140752723410980) (lf 2072813) (lf 2072813))) (node (node (lf 3825410069) (lf 3408255) (lf 7010555471708161441828) (lf 3825410069)) (node (lf 1098979476296319124) (lf 837764093925867564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867454570648) (lf 1080989262411497556) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1859795) (lf 1022435875957178438) (lf 1859795) (lf 1859795))) (node (node (lf 1319065) (lf 98964972666932) (lf 972885277557686332) (lf 1319065)) (node (lf 69823216705583) (lf 1008901980485697582) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345474265) (lf 9298240000213807661152) (lf 141302345474265) (lf 141302345474265)) (node (lf 1007707) (lf 6124994650483552600078) (lf 1007707) (lf 1007707)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 7969786154746709934100) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 981902372551442437) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 8855473082258443518004) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 1022425977131155478) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956877) (lf 3490145) (lf 1153022670011826202) (lf 9731956877)) (node (lf 132503030849709) (lf 1135032458745249797) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327403610133) (lf 1135024762163740750) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 124806381404208) (lf 17114718439) (lf 17114718439))) (node (node (lf 6107389979) (lf 94566926106668) (lf 1153040262869221412) (lf 6107389979)) (node (lf 1107989974287270054) (lf 1008900880974118956) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332555817045) (lf 9298140915524447191126) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114405) (lf 140753059471464) (lf 16712114405) (lf 16712114405))) (node (node (lf 29140078370853) (lf 1116991671687872519) (lf 1153042463637340222) (lf 29140078370853)) (node (lf 17248542897) (lf 8855419035764380090414) (lf 17248542897) (lf 17248542897)) (node (lf 827491) (lf 9372081023002843512934) (lf 827491) (lf 827491)) (node (lf 1139548161054703836) (lf 6789122473134578204686) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 8560117990604973473806) (lf 1204357)) (node (lf 1368103) (lf 117653516173317) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 9298276001523035996206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8707908163813707907236) (lf 140752723214348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033271307) (lf 3391803) (lf 1153035863748902932) (lf 5033271307)) (node (lf 97318390292621) (lf 1026940570868416602) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280788394124) (lf 1116994970223018042) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941731) (lf 140752723329050) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3285391) (lf 7010591498306157215776) (lf 12013723795)) (node (lf 1532083) (lf 1144046255673950320) (lf 1532083) (lf 1532083)) (node (lf 1108004270019068054) (lf 1135033558256894030) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303419117745) (lf 140752723574840) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 120957017735316) (lf 95662746484741) (lf 882802288551755824) (lf 120957017735316)) (node (lf 16711622809) (lf 9150593961442522431532) (lf 16711622809) (lf 16711622809)) (node (lf 8523620439) (lf 9150593986731289870426) (lf 8523620439) (lf 8523620439)) (node (lf 2023655) (lf 1153012773467504652) (lf 2023655) (lf 2023655)))) (node (node (node (lf 172037) (lf 3293453) (lf 8117504219226196017166) (lf 172037)) (node (lf 3288670247) (lf 136348368306254) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 963869282075836468) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 1022438071222370318) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988683) (lf 3227975) (lf 8117288050842128351254) (lf 11610988683)) (node (lf 91277957880799342247591950) (lf 1026943869269082208) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192777) (lf 8486511182484352008250) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389533805) (lf 1022408385884373028) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256777027746147745798) (lf 3473785) (lf 8560226086891635212320) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 9150368781461153497132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048106303450790821912) (lf 1035947767908483156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023669) (lf 1022431477373730878) (lf 2023669) (lf 2023669))) (node (node (lf 221207) (lf 1116988373152940037) (lf 1153025970560024632) (lf 221207)) (node (lf 1126004372998078634) (lf 9297969756748374245422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321753) (lf 9372063002007264231514) (lf 6510321753) (lf 6510321753)) (node (lf 141303956185305) (lf 1153030365653811212) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 57349) (lf 3211553) (lf 1153009475469443092) (lf 57349)) (node (lf 12416589993) (lf 125353386082388) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 9298140896832749518900) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1022435872601735188) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95667109314694) (lf 3227993) (lf 1153040261929697302) (lf 95667109314694)) (node (lf 8781505959783715618958) (lf 1144037459110920199) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 119852807913550) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 124805710315558) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 9060384773) (lf 8117396144929766834212) (lf 5973155865)) (node (lf 12416606359) (lf 8264979109117012951084) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 1080990361923141716) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 140754334302278) (lf 2007157) (lf 2007157))) (node (node (lf 1843361) (lf 1008905279020367877) (lf 140751447654460) (lf 1843361)) (node (lf 12819325103) (lf 1116988373153202222) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474209) (lf 9372081019704308629600) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056411) (lf 7010438366023221690382) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384583) (lf 3408175) (lf 7010591491709087449108) (lf 1384583)) (node (lf 12550758563) (lf 1026938369496236037) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 1044959918186889238) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805715085) (lf 3424613) (lf 7969849208440028119066) (lf 10805715085)) (node (lf 11879686313) (lf 1144039658134208519) (lf 11879686313) (lf 11879686313)) (node (lf 102762974708232082422267924) (lf 1035947767908483150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 1022425978875985968) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 981879285692973100) (lf 792724797909237798) (lf 12550627467)) (node (lf 1107989973884518550) (lf 1135001672419541036) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1567305453124927572) (lf 9150593984532266614870) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16443547829) (lf 6493893502061884063756) (lf 16443547829) (lf 16443547829))) (node (node (lf 88253503491431971867082756) (lf 1144013269854748679) (lf 1153049061109858372) (lf 88253503491431971867082756)) (node (lf 17248493729) (lf 8412724199592309817390) (lf 17248493729) (lf 17248493729)) (node (lf 1859779) (lf 1022395190134030348) (lf 1859779) (lf 1859779)) (node (lf 9445881521099734106302) (lf 7969714093854136991758) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 90119) (lf 141304358969585) (lf 6789140487533087719438) (lf 90119)) (node (lf 125905692565667) (lf 1026922978548154426) (lf 1153049061244076102) (lf 125905692565667)) (node (lf 140750240481440) (lf 9371954891426951331886) (lf 140750240481440) (lf 140750240481440)) (node (lf 107598678076773038304280612) (lf 1022407284762116108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646725) (lf 3309873) (lf 1153022669609173012) (lf 1646725)) (node (lf 24741897609229) (lf 1080981567373705302) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 1008908577555464250) (lf 14027415749) (lf 14027415749)) (node (lf 909421) (lf 1022408385213284378) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3408231) (lf 738678303845810208) (lf 14027202705)) (node (lf 16174686353) (lf 1117019159478976517) (lf 16174686353) (lf 16174686353)) (node (lf 5973401623) (lf 1026943867054456910) (lf 5973401623) (lf 5973401623)) (node (lf 13577312605488242360368) (lf 140752723509296) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805797005) (lf 1035922481355735084) (lf 1153022670817132582) (lf 10805797005)) (node (lf 1405189058262892584) (lf 9371909854331165917228) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1810651) (lf 9150621006130030886998) (lf 1810651) (lf 1810651)) (node (lf 8121147479) (lf 8117234002149041668108) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335431) (lf 3514795) (lf 140747018305550) (lf 1335431)) (node (lf 10847144907794660253702) (lf 123154228576334) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15369543875) (lf 7896044232040197341236) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 1022405085873045518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3244349) (lf 693636810013884438) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 1117012563281772634) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 9150548933142830039098) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056431) (lf 1022418281220735008) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 3482023) (lf 936836688792485920) (lf 1220629)) (node (lf 1482805) (lf 1144050653250650117) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1135043453861691470) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464106941382832) (lf 118753900298300) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214813711) (lf 963865983540641797) (lf 1044931877553012784) (lf 2214813711)) (node (lf 16711622825) (lf 9371972904725949218860) (lf 16711622825) (lf 16711622825)) (node (lf 6107619407) (lf 9150612001129799385178) (lf 6107619407) (lf 6107619407)) (node (lf 66527500640313) (lf 7231952416195958210572) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3195157) (lf 1153049057485979662) (lf 1351813)) (node (lf 7046766629) (lf 139646433083397) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 1135006070466052148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755045) (lf 1022401787740766228) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1417357) (lf 3244369) (lf 792716001816215574) (lf 1417357)) (node (lf 97318524510351) (lf 1035951068658057312) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 8486529196882861523002) (lf 15101206729) (lf 15101206729)) (node (lf 16175177957) (lf 1022421580024102948) (lf 16175177957) (lf 16175177957))) (node (node (lf 963853893275631750) (lf 3416479) (lf 1153042461624074272) (lf 963853893275631750)) (node (lf 99517816152213) (lf 7896017206044386557996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 1026943867054456916) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056439) (lf 1022425980218163268) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1144009971790233646) (lf 8560262128882793775160) (lf 188431)) (node (lf 33539064504365) (lf 8412553062806469427246) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 9298185957018279116896) (lf 6510223393) (lf 6510223393)) (node (lf 9445854497302812360888) (lf 5903624714399380570126) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 335877) (lf 3227941) (lf 7969732111551181389844) (lf 335877)) (node (lf 3154485291) (lf 136348368306260) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 9150593965840568942644) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 1022405086409916438) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957263) (lf 3391835) (lf 7010483408616565243930) (lf 5435957263)) (node (lf 62125695688745) (lf 1080989262411497477) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 138546787287118) (lf 14698569875) (lf 14698569875)) (node (lf 7449927727) (lf 1022435873809694758) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780629) (lf 136348502523909) (lf 140748494700580) (lf 10805780629)) (node (lf 12819259543) (lf 1008900880974069804) (lf 12819259543) (lf 12819259543)) (node (lf 104576584816600607743361050) (lf 1135039055815114836) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389566565) (lf 140754334384208) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422855203) (lf 1026919677798285319) (lf 140753058463804) (lf 3422855203)) (node (lf 17114325179) (lf 1135002771931168814) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214430691536) (lf 9150666049822886068324) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 14020088513050675216444) (lf 5903651735997144842254) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 155659) (lf 17249067233) (lf 1153011674090078222) (lf 155659)) (node (lf 125906229469349) (lf 1116994970222804997) (lf 1153049061915164752) (lf 125906229469349)) (node (lf 14161584323) (lf 9298185929530488422446) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 124803965485068) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384601) (lf 3522869) (lf 990873288056471572) (lf 1384601)) (node (lf 33538124849165) (lf 1144031961552699397) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027366541) (lf 1116994970222968890) (lf 14027366541) (lf 14027366541)) (node (lf 909411) (lf 1022421579353014298) (lf 909411) (lf 909411))) (node (node (lf 3422724115) (lf 3211625) (lf 6789194540624220913696) (lf 3422724115)) (node (lf 3557187619) (lf 1135033558861054054) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415303) (lf 1135030259721961550) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507191877809) (lf 855785090914435128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14832328845) (lf 1116987274514333740) (lf 1153035864956862502) (lf 14832328845)) (node (lf 1515701) (lf 8855419034664868462636) (lf 1515701) (lf 1515701)) (node (lf 16980386013) (lf 9372026971011221946454) (lf 16980386013) (lf 16980386013)) (node (lf 16712130791) (lf 1153006176397639692) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3227913) (lf 8560172033800502018062) (lf 1597579)) (node (lf 11745419427) (lf 125353386082382) (lf 11745419427) (lf 11745419427)) (node (lf 56630151028807) (lf 1008905279020580916) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777063) (lf 1022418280012775438) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 6125039690877872898070) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135026961791287386) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 8412697184591615311930) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 1022425977802244128) (lf 1859755) (lf 1859755))) (node (node (lf 83418980840614172431630340) (lf 3473779) (lf 1153025968949411872) (lf 83418980840614172431630340)) (node (lf 33538661834773) (lf 1144052852273938437) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769429) (lf 1008923970718318676) (lf 66526963769429) (lf 66526963769429)) (node (lf 958515) (lf 127550328954940) (lf 958515) (lf 958515))) (node (node (lf 4228128791) (lf 1026916381478387758) (lf 855785088431390776) (lf 4228128791)) (node (lf 33539064487963) (lf 9372026947921477763116) (lf 33539064487963) (lf 33539064487963)) (node (lf 745551) (lf 9150621008329054142554) (lf 745551) (lf 745551)) (node (lf 113643491687329514818043960) (lf 140746884087820) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 188423) (lf 3326229) (lf 6493974571253223391252) (lf 188423)) (node (lf 11342766245) (lf 117656804573268) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 9150548929844295155764) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755017) (lf 1022413882368851988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43433863553039) (lf 3375445) (lf 936831191234347030) (lf 43433863553039)) (node (lf 105015240155279) (lf 1080987064931844192) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 9371972912422530613306) (lf 16174948497) (lf 16174948497)) (node (lf 16980484325) (lf 1022435873675477028) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410071) (lf 3539325) (lf 1153012775078117412) (lf 3825410071)) (node (lf 134702322458773) (lf 8486313016404165951532) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930329) (lf 1135030259721961556) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056419) (lf 1044959921273897028) (lf 2056419) (lf 2056419))) (node (node (lf 6509830169) (lf 98964972617780) (lf 972881979022753852) (lf 6509830169)) (node (lf 1423205656064065580) (lf 95663149400110) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332287299617) (lf 9298194964217533874272) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445854496202495295672) (lf 1153002877996924942) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 335897) (lf 3211559) (lf 8117315071340380995604) (lf 335897)) (node (lf 11745468587) (lf 139646903238740) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 8855464075059188760628) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 1022418280549646358) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288604689) (lf 3277149) (lf 792718200839471130) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 1117018060839911524) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076869) (lf 1035945568885194830) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194343) (lf 140754334040102) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563942553) (lf 810742499852582956) (lf 8560172045895129923620) (lf 14563942553)) (node (lf 16577454231) (lf 1144008871808450604) (lf 16577454231) (lf 16577454231)) (node (lf 9224362949183415074970) (lf 1144052852273938516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7852564533) (lf 140754334449752) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 1080962875541815348) (lf 8117540274411494113342) (lf 8338730055520019054755)) (node (lf 12819308705) (lf 9371909855430677545006) (lf 12819308705) (lf 12819308705)) (node (lf 1153045214162190496) (lf 9372081021903331885156) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 1153060609606975724) (lf 1153006176531857422) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548899) (lf 141303956250849) (lf 1153018271159943182) (lf 548899)) (node (lf 8412526037914533249156) (lf 1144016568860000314) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 9371981913024715604014) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 1022431474018287628) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1138699) (lf 3277113) (lf 1153025968144105492) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1008926169741606917) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906611397) (lf 981886979388637242) (lf 15906611397) (lf 15906611397)) (node (lf 614443) (lf 1022435873004388378) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 3391851) (lf 8560081971703559094304) (lf 12013707411)) (node (lf 12550840499) (lf 1144040758250029158) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 1117018059967332430) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419314385) (lf 1022435875017654328) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14832279693) (lf 1144008871808172039) (lf 8560118009296671146032) (lf 14832279693)) (node (lf 1515689) (lf 8412724198492798189612) (lf 1515689) (lf 1515689)) (node (lf 8523620443) (lf 8412724223781565628506) (lf 8523620443) (lf 8523620443)) (node (lf 17114783959) (lf 7010501415318493364236) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 8560181040999756775438) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 131950321729614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 1116991671688085556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1022425976594284558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1206988890263601156) (lf 3342661) (lf 7010483406417541988374) (lf 1206988890263601156)) (node (lf 34637904994319) (lf 1144034160575987719) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 9298140900131284402234) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 1044959918857977888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147957909) (lf 3408249) (lf 1153030366995988512) (lf 12147957909)) (node (lf 31339638464533) (lf 6641611587432091074604) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1135024762163740756) (lf 66526963769417) (lf 66526963769417)) (node (lf 811059) (lf 17181728828) (lf 811059) (lf 811059))) (node (node (lf 516129) (lf 1080959575597105157) (lf 140749836877880) (lf 516129)) (node (lf 94905178124558541550600218) (lf 6862999539014284247086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040471) (lf 9298239996915272777818) (lf 1040471) (lf 1040471)) (node (lf 141303956283625) (lf 8560172032700990390284) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1237127) (lf 3277079) (lf 7231844334202947633172) (lf 1237127)) (node (lf 11879653541) (lf 123151745449991) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 8486484157588052852788) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 1022424877485293588) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783705509597364358) (lf 3539285) (lf 1153029266813255702) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 1135030260326170720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9372062984415078187066) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 140754334023716) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893717) (lf 3441023) (lf 8560081973902582349860) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 837764094328520748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018962432152) (lf 1117018059967332436) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1859763) (lf 1022438074980466758) (lf 1859763) (lf 1859763))) (node (node (lf 15100813465) (lf 98961684070407) (lf 990899676335603772) (lf 15100813465)) (node (lf 8523341883) (lf 1026916379263615022) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 9372026976508780085344) (lf 123709890961569) (lf 123709890961569)) (node (lf 1007675) (lf 6493929531958414721038) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1106053) (lf 3457325) (lf 8117360107336654782484) (lf 1106053)) (node (lf 11745452195) (lf 1008923970718318597) (lf 11745452195) (lf 11745452195)) (node (lf 5302214667) (lf 9150620987438333214772) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 1022431474689376278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805715087) (lf 3514795) (lf 855768595756974106) (lf 10805715087)) (node (lf 11879702697) (lf 1135032459349426276) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 1144031961552699470) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 96765278126128) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707979) (lf 94563637493765) (lf 1153042461892509732) (lf 50031738707979)) (node (lf 1107989974287270038) (lf 1026915279752036396) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 68725987057755) (lf 9371927891819419615318) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114357) (lf 5534662810227242549260) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528357437477) (lf 1135006071070359604) (lf 1153049060707205182) (lf 55528357437477)) (node (lf 17248542881) (lf 9150566940944269787182) (lf 17248542881) (lf 17248542881)) (node (lf 843875) (lf 9372063014101892137072) (lf 843875) (lf 843875)) (node (lf 2089087) (lf 720654009731645454) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 9482770506747171700960) (lf 1153022669206519822) (lf 1335429)) (node (lf 56628003282983) (lf 117656670355534) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940559313576148996) (lf 9372062977818008420398) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 140754333827084) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812062219) (lf 3440955) (lf 1153042460818767892) (lf 1812062219)) (node (lf 97318390243469) (lf 1035947767908483077) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963874826322060) (lf 1144016568389894202) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2056429) (lf 1022407286104293408) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 3375473) (lf 7674674284960909033504) (lf 14161207443)) (node (lf 1466531) (lf 1144046255204073479) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 1144040757645852750) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445818464107210014928) (lf 124807320944700) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120957017735308) (lf 95666437734446) (lf 891809487940714544) (lf 120957017735308)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 794711) (lf 9298167939321234718810) (lf 794711) (lf 794711)) (node (lf 2023639) (lf 792710504258076684) (lf 2023639) (lf 2023639)))) (node (node (node (lf 303109) (lf 3326221) (lf 1153035863346249742) (lf 303109)) (node (lf 3825541159) (lf 136348502523982) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 981883680853753908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076843046387410583718) (lf 1044959917650018318) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 3260743) (lf 8560009908611962896406) (lf 1155211)) (node (lf 91277957943850287122169870) (lf 1026943867054456839) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632502259728) (lf 8855446063959214129210) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584194605) (lf 792723701014855716) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893331) (lf 3187075) (lf 1153035864554209312) (lf 10268893331)) (node (lf 93091568007182266614972436) (lf 9371729710346070769708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297584074776) (lf 1080983764853276756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056437) (lf 972881979761164350) (lf 2056437) (lf 2056437))) (node (node (lf 4228079631) (lf 1116988374025961518) (lf 7969876246530466807864) (lf 4228079631)) (node (lf 1126004372998078618) (lf 9371756733043346669614) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321745) (lf 9372081016405773746266) (lf 6510321745) (lf 6510321745)) (node (lf 141303956185273) (lf 1153035863212032012) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 139271) (lf 3244321) (lf 6125057704176870785044) (lf 139271)) (node (lf 15637815465) (lf 126450682986501) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 9371927873127721943092) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 1022438071625023508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3277145) (lf 1153042460952985622) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1144037459715145824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 123151745450062) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 1022421580158320678) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 119855827861509) (lf 8560118002699601379364) (lf 10268893333)) (node (lf 12819308711) (lf 9150422824656682041388) (lf 12819308711) (lf 12819308711)) (node (lf 6241869899) (lf 1117019159478976596) (lf 6241869899) (lf 6241869899)) (node (lf 8389599349) (lf 1022435876628267088) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100813465) (lf 1008905281503756340) (lf 990910671452045372) (lf 15100813465)) (node (lf 17114325179) (lf 1144009971320078382) (lf 17114325179) (lf 17114325179)) (node (lf 141302345441489) (lf 8855473108646722584676) (lf 141302345441489) (lf 141302345441489)) (node (lf 2056379) (lf 7969669057857863204878) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646727) (lf 3457327) (lf 7231952420594004721684) (lf 1646727)) (node (lf 12550758539) (lf 1026938371845161046) (lf 12550758539) (lf 12550758539)) (node (lf 1794251) (lf 9372062981116543303732) (lf 1794251) (lf 1794251)) (node (lf 8855486620552901755048) (lf 140752723296278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3457381) (lf 1153025968546758682) (lf 11879456909)) (node (lf 11879686289) (lf 1144039658738401380) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 1080983764853276750) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129454063665) (lf 1022431476434206768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111115) (lf 1008900880973791237) (lf 8560081975002093977638) (lf 14698111115)) (node (lf 1515577) (lf 1144008871808499756) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 9298167937122211463254) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1135043461982748852) (lf 1152999579327774732) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274414891845003001860) (lf 102263641718842) (lf 8117504250012521594950) (lf 88255274414891845003001860)) (node (lf 17248428193) (lf 8486511175887282241582) (lf 17248428193) (lf 17248428193)) (node (lf 1859747) (lf 1022398488668962828) (lf 1859747) (lf 1859747)) (node (lf 1153061709118619838) (lf 8117288046444081840142) (lf 1153061709118619838) (lf 1153061709118619838)))))) (node (node (node (node (node (lf 155655) (lf 17249067257) (lf 738668408241160206) (lf 155655)) (node (lf 125906229436579) (lf 1035930177937129530) (lf 8117540284307098763344) (lf 125906229436579)) (node (lf 140749837828256) (lf 8486529190285791756334) (lf 140749837828256) (lf 140749837828256)) (node (lf 107598678058756990325784612) (lf 1022408384273760268) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1253521) (lf 3375413) (lf 855765297222090772) (lf 1253521)) (node (lf 33538393350181) (lf 1117010363385823237) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415693) (lf 1026922976333381690) (lf 14027415693) (lf 14027415693)) (node (lf 893027) (lf 1022413882771505178) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3424615) (lf 7010501426313609642016) (lf 1204243)) (node (lf 8855234388183685070992) (lf 1117019160351539302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 1035951066443415630) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 140754334122032) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832378011) (lf 1080958477495304236) (lf 990883183661121574) (lf 14832378011)) (node (lf 11511308765289616048152) (lf 8265123224305089069100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 9371981935014948159574) (lf 16980353243) (lf 16980353243)) (node (lf 8523800679) (lf 1153002877862707212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597575) (lf 3383707) (lf 7969849201842958352398) (lf 1597575)) (node (lf 127004935774371) (lf 123154362794062) (lf 127004935774371) (lf 127004935774371)) (node (lf 15369576645) (lf 8043618184630142189620) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 1022407284896333838) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3350935) (lf 7010456384819777716246) (lf 13624270987)) (node (lf 1062946280693907596) (lf 1117012562409111559) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 9298122885732774887482) (lf 5436465227) (lf 5436465227)) (node (lf 1958091) (lf 124805307662368) (lf 1958091) (lf 1958091))) (node (node (lf 46732801155093) (lf 3359091) (lf 990879885126238240) (lf 46732801155093)) (node (lf 33538930286643) (lf 1144050653720461432) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882133) (lf 1144050653250650190) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445818463007429755056) (lf 124809065988156) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 4228128795) (lf 963865986829303854) (lf 140749300006960) (lf 4228128795)) (node (lf 16711622809) (lf 8855473077860397006892) (lf 16711622809) (lf 16711622809)) (node (lf 8523571287) (lf 9298185953719744233562) (lf 8523571287) (lf 8523571287)) (node (lf 13872496543863466164312) (lf 1153022669072302092) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3227925) (lf 5903633724897170210836) (lf 1613957)) (node (lf 3825606697) (lf 139646903238734) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1144013269855010868) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 1022405086275698708) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3260753) (lf 7010555464011580047382) (lf 1171471)) (node (lf 105015240155303) (lf 1080987063388209157) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 8855464078357723643962) (lf 16174948553) (lf 16174948553)) (node (lf 16980517101) (lf 1022424878559035428) (lf 16980517101) (lf 16980517101))) (node (node (lf 1253401) (lf 3441021) (lf 1153049058693939232) (lf 1253401)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 1035951066443415636) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023651) (lf 1022431477776384068) (lf 2023651) (lf 2023651))) (node (node (lf 516119) (lf 1144009971924451374) (lf 882809985133166652) (lf 516119)) (node (lf 68723570860085) (lf 8855274920576303972398) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 9371972933313251541088) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445854497302812229816) (lf 6051198666989325418510) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 204817) (lf 3260709) (lf 8117306064141126238228) (lf 204817)) (node (lf 3959791659) (lf 136347495596039) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 9298167918430513791028) (lf 14564270277) (lf 14564270277)) (node (lf 136904835916005) (lf 1022407285433204758) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 3490139) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 62125695688721) (lf 1080989263820882020) (lf 62125695688721) (lf 62125695688721)) (node (lf 48933972369477) (lf 139646433132622) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735119) (lf 1022438072832983078) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393365) (lf 138547391594503) (lf 8117423166527531106340) (lf 12416393365)) (node (lf 12013854871) (lf 1026915279751987244) (lf 12013854871) (lf 12013854871)) (node (lf 1126020867820241098) (lf 1144046255204073556) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389566549) (lf 1022438076188426328) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 1035926877187244037) (lf 1153030369009254462) (lf 11208532131)) (node (lf 140200551866543) (lf 1144009971320127534) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013430876934635680) (lf 9372026978707803340900) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 14020088513050138345532) (lf 6493947546356924235790) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 286731) (lf 17249050873) (lf 1153012773601722382) (lf 286731)) (node (lf 125906229502117) (lf 1116994971229945914) (lf 1153042465382170712) (lf 125906229502117)) (node (lf 13624729795) (lf 9371972905825460846638) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 1022421578413490188) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646745) (lf 3178809) (lf 1044916484390223892) (lf 1646745)) (node (lf 59926403915789) (lf 1144031962022789206) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611409) (lf 1135009369000886330) (lf 15906611409) (lf 15906611409)) (node (lf 909387) (lf 1022424877887946778) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 3309929) (lf 792721499374354464) (lf 1812127763)) (node (lf 3557187603) (lf 1135033558995271782) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 1144037459110920270) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 1022424879901212728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805747853) (lf 1135001673023848492) (lf 1153049059096592422) (lf 10805747853)) (node (lf 12416622761) (lf 9150566939844758159404) (lf 12416622761) (lf 12416622761)) (node (lf 2072797) (lf 9298276023513268551766) (lf 2072797) (lf 2072797)) (node (lf 16712130775) (lf 6051252709085342334988) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335443) (lf 3260681) (lf 1153029266276384782) (lf 1335443)) (node (lf 127005338427555) (lf 126450682937349) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 1026919677798498356) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 124804099702798) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 3227973) (lf 6493974572352735019030) (lf 1155085)) (node (lf 26941189349415) (lf 1135026961925505114) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465167) (lf 8486484160886587736122) (lf 5436465167) (lf 5436465167)) (node (lf 2056395) (lf 1022431475360464928) (lf 2056395) (lf 2056395))) (node (node (lf 10182981059645284720644) (lf 3539315) (lf 7969876233336327274528) (lf 10182981059645284720644)) (node (lf 29140480991253) (lf 1144052852743716988) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332377) (lf 1026938369496236116) (lf 53332287332377) (lf 53332287332377)) (node (lf 974947) (lf 127558583386172) (lf 974947) (lf 974947))) (node (node (lf 270359) (lf 1035923578652311557) (lf 972878680487854136) (lf 270359)) (node (lf 34638576115739) (lf 9298276000423524368428) (lf 34638576115739) (lf 34638576115739)) (node (lf 1040475) (lf 9298194960918998990938) (lf 1040475) (lf 1040475)) (node (lf 13872496542763149099064) (lf 1153025967607234572) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3162391) (lf 6789122476433113088020) (lf 319495)) (node (lf 11879653543) (lf 119855693643860) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 9298122882434240004148) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 1022418280415428628) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43433863536651) (lf 3424597) (lf 140747555176470) (lf 43433863536651)) (node (lf 131403519221903) (lf 1117015861816655968) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353737) (lf 9298239979323086733370) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941733) (lf 1022438072698765348) (lf 1941733) (lf 1941733))) (node (node (lf 5972893719) (lf 3359103) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 828761849185206420) (lf 9297969755648862617644) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454570696) (lf 1144037459110920276) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056403) (lf 140752723673156) (lf 2056403) (lf 2056403))) (node (node (lf 6509830161) (lf 98965106835508) (lf 1044939574134423612) (lf 6509830161)) (node (lf 1564735) (lf 963865983540903982) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 9371981940512506298464) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1024123) (lf 5682272792713718054926) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598041) (lf 3309863) (lf 1153012774004375572) (lf 598041)) (node (lf 11611234467) (lf 139646433132551) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 9150611980239078457396) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 124804636573718) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436088337) (lf 3342685) (lf 7010555466210603302938) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 1117018059967332359) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51133264076821) (lf 1080981565829988430) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114734831) (lf 1022418282294476848) (lf 17114734831) (lf 17114734831))) (node (node (lf 14564139161) (lf 810742494416699399) (lf 8560181053094384680996) (lf 14564139161)) (node (lf 16577257623) (lf 963864884029325356) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 8265123247394833252438) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7852433461) (lf 1044959922884509788) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 1116991671687872517) (lf 1153040264614051902) (lf 1351717)) (node (lf 17248542905) (lf 8265123225404600696878) (lf 17248542905) (lf 17248542905)) (node (lf 9445746396616225063072) (lf 9372026979807314968678) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 1153060609606975708) (lf 6051252710184853962766) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018097) (lf 7305739393590442262542) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8926167118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 9298239972726016966702) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1022435872064864268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1006739467) (lf 3309881) (lf 1153029266679037972) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1008926172358901850) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832672909) (lf 1008908577555513402) (lf 14832672909) (lf 14832672909)) (node (lf 109412288176133264657432618) (lf 1022438072027676698) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 3441003) (lf 1153018272367902752) (lf 14161191059)) (node (lf 12148170915) (lf 1135039056419192944) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068102) (lf 1135032458745249870) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303419314353) (lf 1022438074040942648) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 87971266199692) (lf 810743599364210734) (lf 1153022671488221232) (lf 87971266199692)) (node (lf 1515673) (lf 8486511174787770613804) (lf 1515673) (lf 1515673)) (node (lf 794715) (lf 8486511200076538052698) (lf 794715) (lf 794715)) (node (lf 2089207) (lf 8560027917512914272268) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1153030365788028942) (lf 1089541)) (node (lf 1384489) (lf 131950455947342) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1135006070466002996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1022431474152505358) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1206988890464952324) (lf 3162439) (lf 7674566193072293806102) (lf 1206988890464952324)) (node (lf 34637770711055) (lf 1144034161180262490) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 9371927876426256826426) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 140752723378208) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 3424633) (lf 7969930276531855818784) (lf 810731505810817156)) (node (lf 33538661720085) (lf 6862972516317008347180) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 1008926169741606996) (lf 66526963769369) (lf 66526963769369)) (node (lf 679987) (lf 17181925436) (lf 679987) (lf 679987))) (node (node (lf 1812127759) (lf 1080959577006932014) (lf 8117423177522647384120) (lf 1812127759)) (node (lf 94905178115550791936065562) (lf 810743596075876398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1040463) (lf 9372026973210245202010) (lf 1040463) (lf 1040463)) (node (lf 136905641238745) (lf 1153029266142167052) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1368199) (lf 3293463) (lf 7969714097152671875092) (lf 1368199)) (node (lf 12416524453) (lf 123154362794068) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 8855419039062914973748) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 1022425976996937748) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79174434898054) (lf 3178841) (lf 1153030366324899862) (lf 79174434898054)) (node (lf 8781442908838841073806) (lf 1135030260460388448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 9372080998813587701818) (lf 5839167571) (lf 5839167571)) (node (lf 1941677) (lf 1022413883576811558) (lf 1941677) (lf 1941677))) (node (node (lf 3825475609) (lf 3473791) (lf 1153018272636338212) (lf 3825475609)) (node (lf 1098977826827436180) (lf 7896044227642150830124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9150593986187843141784) (lf 1135032458745249876) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1728691) (lf 1044959921408114758) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 98965106884660) (lf 140750642249788) (lf 1319057)) (node (lf 8523341871) (lf 1035923578652573742) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 9298276029010826690656) (lf 141302345474257) (lf 141302345474257)) (node (lf 2072827) (lf 6789077437138304417806) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187975) (lf 3522861) (lf 8560081965106489327636) (lf 1187975)) (node (lf 12550791339) (lf 1008923973201428566) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 9371981916323250487348) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803241) (lf 1022435872735952918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456911) (lf 3375461) (lf 972862187813437466) (lf 11879456911)) (node (lf 11879702673) (lf 1144039658134208517) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 1008926169741606990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 138000520937520) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627475) (lf 94566926155820) (lf 1153049058962374692) (lf 12550627475)) (node (lf 1107986675349635222) (lf 1080958476085788716) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725718605909) (lf 8486511197877514797142) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549861) (lf 5903597691702104670220) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894308389) (lf 1135006070465789959) (lf 7674737355146901635140) (lf 55528894308389)) (node (lf 12416589985) (lf 9298140893534214635566) (lf 12416589985) (lf 12416589985)) (node (lf 1876195) (lf 9372081028500401651824) (lf 1876195) (lf 1876195)) (node (lf 14093884496544902529086) (lf 7010483402019495477262) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 855761998687207438) (lf 1597573)) (node (lf 10846892702916925472774) (lf 117656804573262) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926681115941660810297348) (lf 9372080992216517935150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 1022398488803180558) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9597722763) (lf 3473723) (lf 1153049057888632852) (lf 9597722763)) (node (lf 130304007577765) (lf 1080983764853276677) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472298791052) (lf 8265105217603160948794) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1941707) (lf 1022408385615937568) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3408241) (lf 8560118000500578123808) (lf 12013756563)) (node (lf 1466515) (lf 1144046255808168048) (lf 1466515) (lf 1466515)) (node (lf 1108004270018969750) (lf 1117024657037197390) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445818464107210014896) (lf 124807723647036) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120956615032972) (lf 95666571952174) (lf 936845484885508144) (lf 120956615032972)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 8523620431) (lf 9371954915616207143002) (lf 8523620431) (lf 8523620431)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929)))) (node (node (node (lf 565253) (lf 3162383) (lf 8117540248023215046670) (lf 565253)) (node (lf 7046766631) (lf 138546787237893) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 1008905279020630068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 140752723230734) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988683) (lf 3293511) (lf 1153009475603660822) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 1026943869403299936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226540187664) (lf 9150593969139103825978) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389501029) (lf 1022413883442593828) (lf 8389501029) (lf 8389501029))) (node (node (lf 118207768879251) (lf 3219847) (lf 8117540257918819696672) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 6862999537914772619308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297449857048) (lf 1117012562409111636) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007267) (lf 1022435875420307518) (lf 2007267) (lf 2007267))) (node (node (lf 221199) (lf 1116988373152940039) (lf 8117450199120411656248) (lf 221199)) (node (lf 1126004372998013082) (lf 837765193437495342) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321697) (lf 8486529217773582450784) (lf 6510321697) (lf 6510321697)) (node (lf 141303956054201) (lf 8560262104693537964044) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 204807) (lf 3277089) (lf 6493992585651732906004) (lf 204807)) (node (lf 15637881001) (lf 126452763508820) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 8412724202890844700724) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 3293529) (lf 1153049058022850582) (lf 1140973581)) (node (lf 1450033) (lf 1035953265466703877) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 125351037141070) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1022424878693253158) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 126452897726469) (lf 1153022670682914852) (lf 10805780631)) (node (lf 12819308695) (lf 9371783753541599313964) (lf 12819308695) (lf 12819308695)) (node (lf 6241869851) (lf 1135033558256894036) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 1022438075651555408) (lf 8121131109) (lf 8121131109))) (node (node (lf 15100813457) (lf 1008905279020367879) (lf 140751984590908) (lf 15100813457)) (node (lf 1564847) (lf 981880382318870574) (lf 1564847) (lf 1564847)) (node (lf 123709622460577) (lf 9150621013826612281444) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072701) (lf 8117243010447808053262) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187973) (lf 3211569) (lf 7969822183543728963604) (lf 1187973)) (node (lf 1417261) (lf 1035945571099918422) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 9372080995515052818484) (lf 1663115) (lf 1663115)) (node (lf 9150634525732254580904) (lf 140754333909014) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940557) (lf 3506533) (lf 1153035864151556122) (lf 14026940557)) (node (lf 16174686381) (lf 1080990361923141637) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400518164) (lf 1117012562409111630) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992464) (lf 1022435874480783408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698373275) (lf 1008900883457245228) (lf 1153018272770555942) (lf 14698373275)) (node (lf 66524279119913) (lf 8265105209906579554348) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 9371954913417183887446) (lf 15101305051) (lf 15101305051)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044026257412) (lf 102260219002885) (lf 1153035867104346182) (lf 88255274414894044026257412)) (node (lf 104465954111648) (lf 8855446057362144362542) (lf 104465954111648) (lf 104465954111648)) (node (lf 1876069) (lf 1022399588180606988) (lf 1876069) (lf 1876069)) (node (lf 1153061709118554302) (lf 8560009904213916385294) (lf 1153061709118554302) (lf 1153061709118554302)))))) (node (node (node (node (node (lf 286727) (lf 141304358904033) (lf 7305649321597894688782) (lf 286727)) (node (lf 99517413531813) (lf 1080966174076698682) (lf 1153040265822011472) (lf 99517413531813)) (node (lf 4765294659) (lf 8855464071760653877294) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022413881831981068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384593) (lf 3424565) (lf 882786895388966932) (lf 1384593)) (node (lf 26941055082509) (lf 1117010364392734806) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832771269) (lf 1035930175722340410) (lf 14832771269) (lf 14832771269)) (node (lf 893003) (lf 1022418280818081818) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3457383) (lf 1153011675298037792) (lf 1543675923)) (node (lf 1466419) (lf 1117019160485757030) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1080987063388209230) (lf 5839052823) (lf 5839052823)) (node (lf 132507192074417) (lf 124806918275128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094669) (lf 1080958476085460999) (lf 140748628918310) (lf 10403094669)) (node (lf 1405189058262794264) (lf 8412697176895033917484) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (node (lf 7986798679) (lf 5903633720499123699724) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3178761) (lf 1153025967741452302) (lf 1204363)) (node (lf 11745435815) (lf 125351037091845) (lf 11745435815) (lf 11745435815)) (node (lf 1026930679425286276) (lf 8264979113515059462196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108202919607636519910162470) (lf 1022408384407977998) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 11476885643) (lf 3547567) (lf 7969687076654419230742) (lf 11476885643)) (node (lf 1062944631225090188) (lf 1117012563415990362) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139599) (lf 9371909862027747311674) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958059) (lf 1022421579755667488) (lf 1958059) (lf 1958059))) (node (node (lf 10182836929063844724740) (lf 3391859) (lf 140748226265120) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 1144050653250650119) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 1144052852273938510) (lf 66526963769431) (lf 66526963769431)) (node (lf 974965) (lf 124809334456380) (lf 974965) (lf 974965))) (node (node (lf 270363) (lf 981880382318559237) (lf 7969849220534656024624) (lf 270363)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 745559) (lf 9371972930014716657754) (lf 745559) (lf 745559)) (node (lf 13872496543863466164280) (lf 855760899175579660) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1153003977911222292) (lf 1105927)) (node (lf 7046832169) (lf 139646433083399) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 8043744285419708792884) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 1022407285298987028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3154255887) (lf 3293521) (lf 1153018271696814102) (lf 3154255887)) (node (lf 97318524477583) (lf 1080987064797626464) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 9150611983537613340730) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 1022425978070679588) (lf 1974509) (lf 1974509))) (node (node (lf 1677910037) (lf 3473789) (lf 747687702123823140) (lf 1677910037)) (node (lf 134702591025317) (lf 8264952087519248678956) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043033) (lf 1080987063388209236) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023635) (lf 1022435875822960708) (lf 2023635) (lf 2023635))) (node (node (lf 516111) (lf 837768495663366196) (lf 891817184522125372) (lf 516111)) (node (lf 68723570860077) (lf 9297996778346138517550) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 8855473106447699329120) (lf 53332555800609) (lf 53332555800609)) (node (lf 9187586568371679461560) (lf 8117234003248553295886) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335889) (lf 3309861) (lf 8560027921910960783380) (lf 335889)) (node (lf 3959808043) (lf 138547391594580) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 9371954894725486215220) (lf 15638012101) (lf 15638012101)) (node (lf 128108608659657) (lf 1022408384944848918) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473613) (lf 3539291) (lf 1153009475872096282) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1080989262411497479) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369429) (lf 981902372551442510) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735087) (lf 1044959919260631078) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877013) (lf 783720902088310828) (lf 8560145024297365651492) (lf 14563877013)) (node (lf 12819161239) (lf 1116987273641574444) (lf 12819161239) (lf 12819161239)) (node (lf 1126020867820241050) (lf 1135043453861691476) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389566517) (lf 1044959922616074328) (lf 8389566517) (lf 8389566517))) (node (node (lf 11476967587) (lf 1035926877187244039) (lf 7969930293024530235454) (lf 11476967587)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214430691488) (lf 9298276031209849946212) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 114852565098911132447113276) (lf 693632411967373326) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548875) (lf 17249050865) (lf 792711603769704462) (lf 548875)) (node (lf 6641602578041397330052) (lf 1135009369605242938) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 8855473078959908634670) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1022424876948422668) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3211577) (lf 140747420958740) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1144031961552699399) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832771213) (lf 1144016568389845050) (lf 14832771213) (lf 14832771213)) (node (lf 909355) (lf 1022425977399590938) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3342697) (lf 7010555469509138186272) (lf 10134659219)) (node (lf 3959840787) (lf 1144040757645852677) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 1035953265466703950) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347121) (lf 1022425979412856888) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14832378005) (lf 1144008871808172037) (lf 828759092486406192) (lf 14832378005)) (node (lf 12416622745) (lf 9298140892434703007788) (lf 12416622745) (lf 12416622745)) (node (lf 6510305367) (lf 9372062999808240975958) (lf 6510305367) (lf 6510305367)) (node (lf 2040055) (lf 6493974566855176880140) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7969885230639977381902) (lf 1597587)) (node (lf 15503515811) (lf 126452897726542) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 1035926877187457076) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 1022421578547707918) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887652990688889487364) (lf 3260741) (lf 6789122477532624715798) (lf 9887652990688889487364)) (node (lf 34637904994343) (lf 1144034160575987717) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 8855419042361449857082) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056363) (lf 1022435873407041568) (lf 2056363) (lf 2056363))) (node (node (lf 10268876947) (lf 3252619) (lf 8117450185926272122912) (lf 10268876947)) (node (lf 33538930286629) (lf 1144052852273938439) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 1080981565829988436) (lf 66526426865737) (lf 66526426865737)) (node (lf 974931) (lf 138004279394364) (lf 974931) (lf 974931))) (node (node (lf 4228128783) (lf 1035923580733145134) (lf 990893079265771576) (lf 4228128783)) (node (lf 94905178124558541550665770) (lf 9372062976718496792620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523538511) (lf 9371981937213971415130) (lf 8523538511) (lf 8523538511)) (node (lf 136905775456473) (lf 7969876222341210996748) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 581639) (lf 3211543) (lf 720657308266528788) (lf 581639)) (node (lf 12416524455) (lf 119855827861588) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 9371909858729212428340) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 124804502355988) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3473749) (lf 7969849206241004863510) (lf 5301985295)) (node (lf 105015105872015) (lf 1117015861950873696) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353681) (lf 9372026955618059157562) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676909) (lf 1044959919126413348) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797333) (lf 3383707) (lf 792723698397610020) (lf 2214797333)) (node (lf 1098979476296319140) (lf 9371756731943835041836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008925627905540248) (lf 1035953265466703956) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056371) (lf 1022431477910601798) (lf 2056371) (lf 2056371))) (node (node (lf 1297089471455625232) (lf 98961684070405) (lf 140750239547452) (lf 1297089471455625232)) (node (lf 4228341807) (lf 981880382318821422) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961617) (lf 9150666047623862812768) (lf 123709890961617) (lf 123709890961617)) (node (lf 1040507) (lf 5903633721598635327502) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598057) (lf 3375405) (lf 792714902304587796) (lf 598057)) (node (lf 12550774955) (lf 139647037456468) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 1022424877619511318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 3318163) (lf 1153018271965249562) (lf 5436219409)) (node (lf 11879702701) (lf 1117018060974129252) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1117010363385823310) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 96763667513392) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 837764097616855084) (lf 8560262117887677497380) (lf 1269787)) (node (lf 855785096216887446) (lf 981879282807242796) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810525) (lf 9150566962934502342742) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 140752723869788) (lf 16980582645) (lf 16980582645))) (node (node (lf 29140078338083) (lf 1116991672560844852) (lf 8560280146579838173246) (lf 29140078338083)) (node (lf 12819243169) (lf 8412697177994545545262) (lf 12819243169) (lf 12819243169)) (node (lf 1859683) (lf 9372063008604333998182) (lf 1859683) (lf 1859683)) (node (lf 1153060609606910172) (lf 6493974567954688507918) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1138821) (lf 17249018081) (lf 8117396132835138928654) (lf 1138821)) (node (lf 8412526040113757855876) (lf 9060384846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 9372026949020989390894) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1044959917515800588) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812045835) (lf 3359035) (lf 8560181044298291658772) (lf 1812045835)) (node (lf 97318390292645) (lf 1026940570734198874) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791108) (lf 1026922976333430842) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1958125) (lf 1044959918455324698) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3457387) (lf 828750296393383968) (lf 10403111059)) (node (lf 12148170899) (lf 1144046255204073477) (lf 12148170899) (lf 12148170899)) (node (lf 972895731106496662) (lf 1144039658134208590) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 132506789224625) (lf 1044959920468590648) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990879889287708812) (lf 837765197128482862) (lf 855780690384879664) (lf 990879889287708812)) (node (lf 2039993) (lf 8855446056262632734764) (lf 2039993) (lf 2039993)) (node (lf 6510272591) (lf 8855446081551400173658) (lf 6510272591) (lf 6510272591)) (node (lf 16577781975) (lf 1153011673955860492) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 106501) (lf 3260685) (lf 7969930266636251168782) (lf 106501)) (node (lf 2751782949) (lf 136347495546885) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1144013269854961716) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022435872199081998) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95117487743115) (lf 3211591) (lf 7969714098252183502870) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 1026943867054456837) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 8412724206189379584058) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194661) (lf 140754333990944) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 3449251) (lf 8117504229121800667168) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103971162662587912732344344) (lf 1026940568519524436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 111830139851395718072385586) (lf 1022424880303865918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228079639) (lf 1080959577141149742) (lf 8560145035292481929272) (lf 4228079639)) (node (lf 94905178124557991190806554) (lf 8486313017503677579310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 9298276025712291807322) (lf 1843297) (lf 1843297)) (node (lf 136905641107641) (lf 8560181039900245147660) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1630343) (lf 3326231) (lf 8117288049742616723476) (lf 1630343)) (node (lf 15637749925) (lf 125353251864660) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 9150566944242804670516) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 1022431474555158548) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95667176464518) (lf 3211609) (lf 1153035863883120662) (lf 95667176464518)) (node (lf 8781505959783715651726) (lf 1144037459580928096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 117653516222542) (lf 6107603027) (lf 6107603027)) (node (lf 7584211047) (lf 1022418281623388198) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 9060335621) (lf 7010591500505180471332) (lf 5972959257)) (node (lf 1098979476296204436) (lf 8043618180232095678508) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454455960) (lf 1144039658134208596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9224480056518695862450) (lf 140752723689542) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15100813457) (lf 981883683739484212) (lf 140750776483900) (lf 15100813457)) (node (lf 1564859) (lf 1080959575597367342) (lf 1564859) (lf 1564859)) (node (lf 123709890896033) (lf 9372063005305799114848) (lf 123709890896033) (lf 123709890896033)) (node (lf 2089211) (lf 675618013457858574) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253511) (lf 3359023) (lf 1153018271562596372) (lf 1253511)) (node (lf 11745452171) (lf 1008923973335646294) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 9150666023434607001652) (lf 6107521035) (lf 6107521035)) (node (lf 9150666052579048063176) (lf 1022438071759241238) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14026940559) (lf 3391845) (lf 140747823611930) (lf 14026940559)) (node (lf 16174686383) (lf 1144039658604183652) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 1026940568519524430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788341934) (lf 1022424879364341808) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14698111123) (lf 963864887183458348) (lf 6789194543922755797030) (lf 14698111123)) (node (lf 1107989974287171734) (lf 1116987273641623596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725987057749) (lf 8855446079352376918102) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 6051171644292049518604) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 1144013270325116980) (lf 1153042464039993412) (lf 55528894341157)) (node (lf 17248493745) (lf 9371927869829187059758) (lf 17248493745) (lf 17248493745)) (node (lf 1892579) (lf 9372081032898448162936) (lf 1892579) (lf 1892579)) (node (lf 1153061709118619886) (lf 7674566188674247294990) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 990869989521588238) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 119855693643854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910847266820) (lf 837768491972378676) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 1022399588314824718) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3506491) (lf 5903651740395191353366) (lf 10403029131)) (node (lf 792728653582860428) (lf 1080983766262743130) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062970471896088716) (lf 8486466146488078221370) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941675) (lf 1022413883174158368) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 3441009) (lf 1153022670414479392) (lf 14161240211)) (node (lf 12550824099) (lf 1135043453861691397) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 1135039055815114830) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8892402629997261095088) (lf 124807857881148) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 120957017686156) (lf 95663149137925) (lf 972874282441343024) (lf 120957017686156)) (node (lf 16711622837) (lf 8855464070661142249516) (lf 16711622837) (lf 16711622837)) (node (lf 794703) (lf 8486529214475047567450) (lf 794703) (lf 794703)) (node (lf 66528440295481) (lf 8560081960708442816524) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1155205) (lf 3244303) (lf 1153040261392826382) (lf 1155205)) (node (lf 3288670245) (lf 138547391594574) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1026919677798547508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 140754333843470) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 3342663) (lf 1153011674626949142) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 1035951066443415557) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298454544) (lf 9298167921729048674362) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693613) (lf 1022418281489170468) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429659287) (lf 3375485) (lf 8560262115688654241824) (lf 14429659287)) (node (lf 101716973740197) (lf 810742496161595436) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 1135026961187029076) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007251) (lf 1044959920871243838) (lf 2007251) (lf 2007251))) (node (node (lf 516123) (lf 1116988374160179246) (lf 1153029269094957112) (lf 516123)) (node (lf 1126002723126591642) (lf 7896044228741662457902) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288977) (lf 8855464099248444571744) (lf 6510288977) (lf 6510288977)) (node (lf 136904835801273) (lf 1153040261258608652) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 139269) (lf 3178789) (lf 7010501419716539875348) (lf 139269)) (node (lf 8560118009301034123428) (lf 131948912214021) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 8486511179185817124916) (lf 14564270279) (lf 14564270279)) (node (lf 108807751488355205487591464) (lf 140752723279892) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2214731791) (lf 3342681) (lf 6493974574551758274586) (lf 2214731791)) (node (lf 26941189365801) (lf 1035953267547095140) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 131948912214094) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 1022425978204897318) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 131950455947269) (lf 855774093315112996) (lf 12416393367)) (node (lf 12416508055) (lf 94563637772332) (lf 12416508055) (lf 12416508055)) (node (lf 6107586635) (lf 1144040757645852756) (lf 6107586635) (lf 6107586635)) (node (lf 8121131093) (lf 1044959922079203408) (lf 8121131093) (lf 8121131093))) (node (node (lf 2617548835) (lf 1008905281637974068) (lf 1044956066809086012) (lf 2617548835)) (node (lf 2089151) (lf 1008901980485746734) (lf 2089151) (lf 2089151)) (node (lf 141302345441441) (lf 9298194966416557129828) (lf 141302345441441) (lf 141302345441441)) (node (lf 14020088513050675347548) (lf 8559964868217642598414) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253509) (lf 3244337) (lf 8117396136133673811988) (lf 1253509)) (node (lf 26941055131685) (lf 1080981565829988357) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 102260219166778) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052579047833768) (lf 1022405086678351898) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11879587985) (lf 3539301) (lf 1153049058291286042) (lf 11879587985)) (node (lf 132503030833297) (lf 1080990363332509798) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1135026961187029070) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 1022438073504071728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983751221386) (lf 1026915281966759980) (lf 8117396146029278461990) (lf 981886983751221386)) (node (lf 66524279119897) (lf 9150548925446248644652) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305051) (lf 9150611998930776129622) (lf 15101305051) (lf 15101305051)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414894044227608580) (lf 102263507550266) (lf 8117540278809540624454) (lf 88255274414894044227608580)) (node (lf 140750240546992) (lf 9150593962542034059310) (lf 140750240546992) (lf 140750240546992)) (node (lf 57731139018789) (lf 1022401787203895308) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443678910) (lf 1153009475066789902) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p38409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c04846a3a672269450286a30e424cdc3a1873b06064c8c92a87c50a8e152c9a84f63858a08ca426c93b10993d662a58090940b014402b93590f7e28147ac8f6a924f250c49387369eb33d8c7ac84ab1c7d3dae3a6805300ae1d0c28d8a1d1ed614147ac4a0580a639f24d2d339266e132c4d249e9940a0f144f449a58e861cec9a587c50e2e269492a482d905a01c24d2cf6b1e0a1d343a186af0d46014c028805500ae39f471f8eeb05aa3d6428d82b10a0a26929b1d35d025249be46b8843927a210a419c83324de0bb25acc3c516b14d865a7935f878a2d729aec4510a794d6e99f8828a6af216c0e7534b89961efc33a935726b24d2a9abd35726b3015402987430e9e0dd29abc0910a8e4d463eb935126ab4d542c785910b2633ca9aad3551a1a168c6be53558b4a16a467453518fb21f5c9a893539b3a35b667a85af1ad94d463ec87d7269a4d3e6b985971a014d362cc859d19cd4a469488832a697152c9a4c4cf01214d1e029805506f14d163b58929926e24a439b483d927620f29a1c3970f894d06460933f927a20ca99ec16b01fe024299dc3c7078a25aa99cc73b0e860e5c3e153378e861a8c39d86730e3611a43e0533582020242999c09102021012998c18d05494cbe2b98d36a65b2ae455e8090905b20b40948919108d4a5e038929711b54cae995882a91b32364995c92f1185218e4978862a6532bdc57d8090a64f03dc048532582da0242991c30306020242990c265078e0eca98fc2f10dde0b5a98ec4db081e10ea98dd30b0ad61acc27184e104e24c66136803291cf0c8418f92dc9143228445388e6a5971f5c3c886f10ff10ee61dc87f892231a5437e92cb12214c5e0818090a62b229c450531385de0b4a483c923120d4ab69568c7a929b253444b87f58f9e1fd439883aea6230f4c1d7530fa4a224fa986c6ff05ba0b4a985c6a90ea215aa984c42f0c454b8607a80d4a42f1b1440787eaa42b119c04843bf8fb648541df9217063e0c84970524f8fb61fb43f78741249d4c1e94b8070a42b1f6c358827904f64852982c85b112324bc44848dd91ba22564778894a60718c433e43b98e920ee2980c6ef0e41245e48b8694a5ff1bb43fb52df8f261fda4a0c7db0eaa0c7c19092df0ad9159e3ed857f02fa15a42b386b10eaa0f02410c82112814bf62c480c303b2066a412c825127e1f821dec7db04ea0f641de52fb901631ea916c6d524594be6137922c91c3253c47052498fb6492297bc3d711e14bd63b28c4091e31f6c18c83ba9047208c478529980e24a641c452f38fb60ef2978c58d093915461bd854d85ba0ff228ec54d011a154228bc51d0e8e145a977c7cf0fbe4b04976c7cf0f0a1b7c3fa46298be618a2975c2510496185a974c5f70bf608ca973c82512221a52972c695127e253c48848e590462392971c7db077d4b6e3ed92da91c7250c47152e189024b7e23f8032a5bb11f423c8032a5671b5495952db82ea0efa96cc6410c494b5e4828952a5ab17e42fd8032a5a71f6c1eb83bc8b0f161c36887eea5a31bfc967c94112862472966d219123521de35d92bd0dfe21dc965c94f12354b2636a9276a58f1b64962c7cf0fe94b0e25982e10e014b06953894c857f033c15f52b786324ada482c93712094afe13382b6a57b098c17082b6a5771a9c34b82a0a5731a9c35183b89227244c34a52b78d4e1a8c1eb83b8a56b0bf415052b381860a9a958c4b30df94abe353869724594ab62da8c32a557136c28f52a991c24a9e4a7893e90f7248c43d52a590f6248c4aa52a381b2035c013808502854a860878134a53f1e3c94ec3970f8d4a6e1c380712533224c94bc91910594a5618e875702360dca949c40908790b2602a862b059208ca1abc04304960794109434d869a1d041ab5291927a2162947c4db0acd044e08a81130ead4a360338063012e02ba945c31307714a263cd8142a50f0c441b952118f324842942c04102ca0242941c1e50422083c940c77906a149fe0f28210a4fb0d441a687730ef2095c33e440d80ae103293dc05504d609b4119520f849a092c150440d881a10ea220d20f088249e622d845d092d49de3ed826f0d6549d602a824f012149ce122838080030034000824103f149c613586d508f61aca937c93d10f949b622e84d0a4d7015c2308090a4d30fb41f49114a4cf06341aa526588d61eec389867e90c324f44305263801e000c00080710862209c45ac93b116949863eb878924b5497e2f385e303a6075c92ec4c30121496e37a925987c21fe292bc7d50d961dd43f5525587460e94048525388d60242928c94f112d484e909856ca46317c43b586bf2461493e34f83b8a49b0c4c1aa524b8bea1852924c3bb077a1d0434f87f0a48f1e6c3ab524587fa07b416e828ea45f1f64917521f8faa487a921c171076d49062c6923f8ede1f5440687eca47b108c019523b83a248e61038090a46f1d9c36083c90fc148d64a8889992862262919c309075d48c60fb8606a43f487c3ea873f245f11ec2b5522d81860a92915c77724531f5490f52278b4237b2912c31924471f6c1dc522188ce19fa90fc6d10fe1244e4a18912a43b102422d8771084d486e3e88171076548664a7894ca42f15ac3aa83bea42b15ac909c4e109c600ca908c5f70de608c431e520f881a110a33cc7950ffd19de33b808f0cf1) (ReplayFast.packedGroup 6 0x17d497552a180824a82949c0572525161e3ea8586a51f1f64947528b8fb64a2a93fc24b24fd499612e9264a4b71f5c92d423380aa08ca21fc057087d110e02b8442887b015c21e443b80ae10ea3fdc7d70ff51fe63eb87f88ffb1f5c3fe47f78fae1fda3ffc7d70ffd19e63eb86788423010c10845698fb215a21e0c7db078115b63ec856c8acb1f642b2456b8fb215aa90fc581243d1fb63ea87ec83d717ec0f544118bf2104206cc05101b118f62fb863c8287014c0a140d780a2035a069c05101a5035602880d4826b010409a46178bea185a30dc5f50c3518ee2fb863a8c7317dc31c46378bee18da31ac5f70c69083e021820e842f010c10b42138086084a10ac0430429109e022842687771f6c1dd52378f9a48da30cc5f50c3118762fa861c8fe31f543f847ef8faa1fba3f5c7d50fd51fa63ea87e8a6ff01449bf53798f9a4de29a8c7cd26a11a8e02186a28c2b1b0c30a530b8fb24c2a974c05525d149864029260a43b011490e538d85120a147cb481d903a0052052c0d301460294359538b887e17e42078756a7131aac13d8279270f1d5c9c2c4dd09be00ca9c1d12723b2172c8ee40ab8d5602aa585c153007a2c2a055c6a901564b529c0c6df0c494dfe07b937aa6fb1cf43a287c0a6f7029406a42d580a2015416a53798fa21f4c65953778b6a16cc67853758ee219b43e053658d7e07dc14753518fa21f3c6dd523380ae145a3e5c5fb0d56084c1514399873204fc1ba47c98f921ce43e54f598a923d62412c16102be1f12351c0790046084a0fac7cd104901ce03982f7072e0f741ff40738082010c9a886a303ea01cc022861526da48cc9539365132a27844e389f70d7a1d8c9b3c26726e54d963519233254e07d4039936d008a18543b393670d824d944d58a0315ee098c9b9c3d126e54d9635181f500e64db4919936703ee4a9c9ba899713860f4c9b253758d464a9c9ba83cf07aa284a9bac04303ee45a29b3c03f00864ddc0399367079e4dd2919c1f500e64db49195377a6de259a9bac03f00864dbc4b7536d807e010c9b7933b138e0f244b75233879a01cc022861526da1b04919899513c2271c131876307be27dc9b9c6e7129b1f344a6537182a24a6a919c39724654db601f804326da4dbc4b5536d879a4d9e039803f00864dbc3b387cd008a18544b3896f12fe401435e88248cd31cfc28487c480e701cc040801b010600743345365808645a29b1c7630d7a17c43e688f5110a24fc303833d09e61f9a99cc7630d7a1f863e687e0a6230bf413782a28cd31e3c1cb831907ae47e41b992e9046619a437587c90c6a143421d52a78f124da2444c88910e7248c43952338082010c8e2d163211e0ccc8d95147807e011426384a08fc71f343f1500584ce48ca769c1f722c525363f092a71299225e8e685ff238920964128896961713bc9b141f583ea19a4585863f008a1854579804100863b4c3779367131a0bdc9308b2d200a4d6436f87850f9e1afc2f8876b0c0623d44a7889712020f74312821905a6098413a8a0f06120f0c98850058082010c0fb93589da74d94769936d13e53b4e1cb878f1382020403981f50cd2006c11993390c7e011430a8af30be21dac8028371060e0c6450787d304ce3b4c4c686bf0786180c47a894f112e0f3c1d75005938201f401f801700e6010c1f783d7141e0aa4069898d0786451c8a782b120094dbe17e82a89f1b00fc0218f8ca6cb4d9417b83dd08054db6020804326a14936020804324994dae19b88fb91f6248c4445367807e010c178826b05454d96020804313824ce49ac80450c2a2bcc0fa863f072e10143b585f105ba0bf44c686bf04c6180c47c893710e20a3c1e1840107ae283a9adc8f9126e21c299cc04100864ce49acc9f326a30e7c1a65339808a185457981f71da626328b7cff106663f0a8a4c4551eed400e0fb8ec083eb07d402190031da1400611b8ee69eef4d6c03841f5a67227049b3935116160204039801b0466011430a8af3266e1ce43b981f526de1d0403f807d002e010c041839703b21f241ba80d30a9e143480090090c42401a4b2c07126b602d20fac96526a22c2c99b877313e6299c022861515e60104039801b0086020432381f520ce45ac277916f0f6e456c11d9359229125967bb8964a3f30e5c1eb83709f1b09bc1534f77a0063ddc99c807d002e01cc0694f779f1a00fc0218f7701ca3fb27c6c03f00863e32801d3370ee627cc022861526ca2bca4b2c0450c2a2bcc99b935123f21dcc9b6936f26d64cdc3b989f314ce2594155807d008200d400b807300861e741cb80d31f8a400c092929aa6df27cc9b2c1f7131a0bf49b2536da6ce4dae99c89c0a6d31bb43fc5367819e28fa9b2c03f00861c7435382a2a3f32c2c53380450c8a105c8fc5359a67208ca7c6c0df01ba3e329a8d3370e721bac31a8073003a020c3518a3f08764d4456992ff0b3a2cb29a8c541072e1f229a5c4c70e354ce637782f70e393b4e17e8ed2a66f0e5c3c787c28c2b17d430a4ed3807e010c15446158ee219b430a46a38d4600fc02193390fae1abc99b871705464d2c7698990a6971f6476989710b5225e2769c03f00863b4a782c92311f53b4e7828ed3050e386a99bc6a3007e0114356849aa6571b7c311482b925e20ac03844bf897e3dae9958070940b23e449b8944934b)) (q (ReplayFast.packedGroup 6 0x52de1a88355296b095410854b38f1e0dc2a58c7650aee1f8a90ac045242912fe22a85cb01da12faa57c58927b952b6a568d450ae634e2a56c5770aea3652a55c8f90f4d52a634192c4a94f1ea4a52c82f1261528e5028600a94308e4111549f8dce099c4a6549d88aa3d7a463c8ef118d526e7a88ee30c423d9aa4cc4ed0251525e36087650fc1525663d876d1ad1524e3c292ed25ae24b2a48c589092d523e0ef81f8a91b0a6c108548b9cba0cd476752ef8ec64bba923c045007e126a185c7db0632491a0f7c30b03de0cf2a44c4d509ed521e07980d6a90b049c421884ea90706d47fa53a58eca4e92a03c319280d520641b8846a8fb4c1ca3e547f98c236fc0fb8b96a8fb236c29c547b8a4e148c6b054798f1e50baa3bc31927bd51d61188378a8e74d040575471822e050aa37c26328354e7e1c8939ea8db099c90d546b8da61faaa34c31907ae488aa33c1ed0c0551960fb876b0c05516e1eb945aa8c70f14497539f86224e7aa30c7b30c69517e1eb945d87161002a2dc3970801503e3b287e2a81b20041ed940d281e1faaa2cc7811251515e3bb87eaa8ab0c6c1195453879e099c49d545186220e441a7544f84d60a92a26c7790ead512e0e483fca89305c41da544783ca4acaa22c20104652e7e35e86c1173d510e1068354a88317f420d53a78ef24e9aa18c541286150fe3bc924aa8531d9c3609428a5730f6c3fd87fd0e924ae2a1ec80528771e243fd5439813a00caa01c6f5280550de061820d055150d636087dea8670f64a0f54318f1a50be3b9839f0f8950b618992e2a857083430b542987921f9aa13c3130775484e3749212a84b09ec97954238dd24b9aa10c63f0c6d507e13a928aa83b1d9c3f1541b819e1ba415d541981861b5413582ef0549433e0d081a5219d505e417893ea82b023c0458556a827075404854118d620a92a07c6970d3e0ee2a06c7390e824ae43fc540b84f2488aa04c31306a1501e1ed83baa80b0fc43ff540387c21ffaa00c843104d4ffe10693fd8d9e18729fdc6870fbd4fe623d93dca7ef05f49f853f58da61fc29f9c26f24454fc623d856ca7df233447c892909ee0c9c3d453ed90421f7a9f5c6bd0ec61f7a9f4c58d0fe14f9e137928aa7cb080415053e38cca1f029f0c7910de21fda9efc3d927414f7636a80c309394f6e1cf87c2a7b316043f753d784de05f497153d5819e409a9e9c5210f494b0696087e0a7a305f41df53cf81ee0b5a9e6c40908750ec63f0930f07614f2e08b9288a79310644598070a78f1b2c3ba87e8a783130c9e053c5927a1e949e1c8c512614f060ec85eca77f1b34212924aa77b0dec1a753bb8142034a9dcc82112654ede0ee9254a76b097433d53b38eba190c3d353b184de4b8a9d7c25d0cfd4eb605080d8a75745148a087a3223d4ea6414888305d54e9e106834ea5534aa43f353a58d821f9a9d1c5890bd94e8613a9222a73f1dcc1a8539d8272213440f539b8afa4e6623d8564a72f02849705395814203529c9c3e10dea1ff29c8c0f701ad4e062c686d10fdd4dbe26d857f0ac94cae7ff81ab1fc14c86122929aa637094c10b531184b619ea984c2fb05f2024295ec75f0a561e92951c82911060bb2941c4db0ac949a629387a4a4bf099c1db525984b619fa921c0f501ad484e1318914a3f314943d24965806e2592802c7d926353d8e2c4925e814b014405247cb8bea1f2a43bc2e110ed253e3ec92129287010c941493d8f0e4c221dcc7d70771110602b844092771f4c92149378be64e021ccc78d073119a63a38668926b1f5c92c492f8fa64012496c5f3265524ae364936e924b1b24988492380aa3d8a490c31923f124663e99320922f1b7495e490180a64a8a47bc3eb24d1189e2f9862687671f4c1d946018be21802093c039024d188e2f9862283fb00ec0fe41fb807607ea0fcc03b03f1106e01e841a883300f420c441d807a1072059c037016502be01b80ae816300dc05840b5806e02d209cc04b027104ae01c812a81a30124068421f809a087a110c04d04410876026821c825b00e4096441f807a107a0ffc03b03fd088e0268222825300e40944433809e10ca21ac04f086910c602784308c4b17cc31248f3928623da417c94f105d23164a78900915f246445748659232219241bc919106d220648c88809177246446248b9923222ea00ac92f002922b649788ac90a324bc4284845925e2112453c92f1171222e453888a90eb229c43a48d191e6234248ac923122d243e491892091f324dc49a4887926e221a466c937119923b649b88f8914b229447648b3914a22ca486c8a5121d237e45288de9193229446448bf914a22fa477c8ef1219220e477888290db23bc436486791de219a474c93d11d122ae49e88aa903b24ec40e4869927621a239bc92d0e6d20c64958736905f249439b4695922a1a52038c83100e120a64178070904f20a4038481f904e01c200ac81f00294e3e0f68606a5b31b5c2f992d8875f1f4c1d743b78fa60eda1d8c7d307610ed63e983b48fbf1f343ef47e78f9a1f9a3f2c7cd0fc9158e3e885628c0717c430146058be21812303c5f10c0d4dee028937aa54f1f5c95353698fae4da2970c05125c14be636a92f8a28f1b1c8a3531d80ae4c7298fc26b263d485e3ea9216a5ff1f5c97f52df8fae4b7a944c05325110b2612682c8a5d7) (q (ReplayFast.packedGroup 6 0x158aaeac5f50bf6095c10955d39d5213bc75742ff85fe1c82ae8c5f50bf2109a3e5c07d010e03f408187ca91df23bc41442e985620ba2ae7cf691ec2172c75a55cd8b8a3ab2adac0412b69572e32095c99d9e39741998f16ab8f118c21355c58bea17dc6ab8d650c82357aae1c5f50bee01ec03c867a958300fc3548045093d2aee2fa85f715762b043208ac8ab830d5c16955bf8e8a1d4c2fb85fb011605b41198374ab7b16d467455bb84aa084a6b6c7f326aa35b2adccea31d360ccc72255b7849a08caadac111013e4b52ad9c5f50bee0234045867aab63040c26855af8eea1fc2a6ec17b02ee00caa15c6d90efe4b1294bc77928552c9e2308b2686cb012c1b28fe091bb4a5c29b4387870e237429c4a658d2e1a7c16b48b98896101c27784350a7222e446d440f86ae56a4367924a86cb0134806804f206a0d941af901b081e1dcc3bc8513207e5374230845b2086299481654dd8ef21dcc026900d009e40d44f8902d164e410c532c7a315da299480584ef06963f2a289c1610a1a117c2a9440f809a40341af901b06ca013c81a95ab1f96144c81f81610a1a117c2a9921d0ee21ed48168357081e410a289d5ab1f960134806835f20360d94027903529ba13bc816845b0a255376026900d13a60ccc80583570c1e1dc482187a314c9144ead58fcb06ca013c81a921d081227c4306851320854c0e4578418964f09449814aed8f4617fc57649f18812109a4dec8af11b5144e1b2804d201a0d7c80d87a314ca27c42778333205a402c3098426881f402c19985ff13c50d96026900d009e40d471f840f02c2143422f855300a60db41b2835f0f8618c49c5440f809a403402790351c7e38f420785110a265372319c843024d103e81f804d201a013c81a840f0c6218cc821836706be08c481392cb20361e8c4de83d5164d103e026900d009e40d471f8e3d06da0d943ab840f088518ce31886330f8156b694494dcab57056c95055a983ca083aad3c24d04b618eaa05c3190f320dca18fc31f2815569630e82572495568e36684230c39568636a82a6aa931d74aa454618f1651843ab559f8202040c201559d81f6040c24d44218d8e1314210849aab37100438c83fc877f05f42c183beab3303cc9dd55978e221c2c359559588f615f42b449418eaa25024a7c6b104f209ec4a755938e460fd43e45591a4aa024433a87c8ab1f095410b558d805a084aac5c78f06e51c9699187238e4a1a5c391534b8d8e4d2aac4c5f31279561e3b79216ab0b07047f9558382ba050aac0c8050ff155fe3ef93b90f4955f631187a50852148428a5569aad21bf29e2c6db0be619249e2557b918a24faabcc947121e1bf24a0c56d09022502abbc22f06e94d5e4159356aaeb193c3d25573865e180aab8c95311f21e92ab7c23306e1551eaa38602aadb039c17380af267e21f219cc88711f224a419c84e70f5155ae3d3956991f2247aab3c6630dd61c6aab2c6ed25bd558e48a8830864f0c9c417556184ae085aaafc7d70f2a55761888756aab709941d755598c7e555e16e86feaaab1e643ab55378db21dfc32795372589554e209849ea77b25544a98f0511f2180c3d381ed277955463a4834eaa7b54f44aa554f841a1b3c150554d91e62472a55d4ab12a5552e32786032a8e1e9aaa4c64f0c01551e4798932aa8b1bf42e287a4a8cf3c14a335543a4324b12aa0c31702620d42a9fc2a9054a08041388032aa7b243c37f553b8ece0f143f0538f88264e3aa9cc4db27e150ae367942aaa6f4b3437e55358aee1d943ef5531aa6254d45b7857316f154d62b88577171d54ce33a8073012154c65b88b850aea2e6aa97c11902361ebe3da87af0ead54b619981f8aa57046c08c8756914f038c0588835114e12ac21855298de60b4aa93d51b103d53860b094e0aa4b13bc083812a89431a5c352849a8933128434e8498aa47049ca90c3812a3f2254424551d888e101c09495010831087e310821eaa3721a410e82ab01a5546601b80e9103d142e316850b087d545e34f86b1093954560b480f32429544e1a28134a9fb1efc236867d0c3a1efca7e86c30cf954462e885cf0e41215e45f8856aa1f13bca86c4070831220e37887fe85d320a444182e8aa171064a84c8b31075541e07e84d0a7f3160c9fc55058d2e1a9424e5503aa0614ac2938b6caa072ddc2918b7eaa0322cc42554ff811e021c26854fd8f7e19fa968c6b925a153ee226882aa9f30c44a5954f78f321bcc1188636a9eb1a7435882a0a9e71b4ca78c7770fe10dde24284910d650dbe1bb874906dd53be12e846d0f7e1a02a76c153020e141409c438580ca019c3d183848c13182421354eb84fa0842a74c257005a044c1a594e78c1e084aa72c6110d0120e6036806900de07e443388491072538e093800b015d535e0368069001a0044a6b54e18a1a050aa6fc863106a02d21acc36106b21d5aa6ec3650ead536e4338838a9b320d405754d7815e5356a408128a9a7184421354d1821204a2a67c8430251533600580b090bf0884434885ea997219c42454c98666049c423883710ca02c400681faa98f025406854c58c1a109aa61d33f0161530604e80f101a91fd690c92510fe952fe3a9874506e91cb63e9872d122a22744aa87f48e5b1cb439994bda58a48d691a83aea9770a9415394b984a6084a968d2d10fbd) (ReplayFast.packedGroup 6 0xb3c45cc1b5201d19960138021003200b4017850b270e5af228cd69b231e00b412491a306da430c037802700420064017919f0c5e466cb5e93850f361462317c4ef080e53b4af1841c86fb00bcb4d918f0482453c12491a329a64664837823b22f20db4861806b0c3e18c48cd862f233e5434282837d117118beb4d918f0482453c12491a3047645e401682350c56084c332862f29ce0db48618ef11dea5b442a9816b221a5b5c3ab811f2da95b5e1b690c3023a5b560d090eaada35a6c8c78249234609048a7802d046a084c30594e7041e08ec8bc836d2186009c01080191de23bd49c296d10eae0a9408e90eb03424434b47c16b2ce518ae017969b231e09048a782492346534c8cc906f047645e41b690c300de01ac11a810506460c5c1a8927d12861dcc3bc861f0c6218ac340919b0d92101ca86919f2a2213fcb478434aa231474a8896d3a9b64682aaac02d04660c74aaa56d1a4f618bcb67c31d0ead5b3631582330dde19faa67c539299e235ab64c1ad22195436035952509de211c457950cad370db4861969b2d924432b65c9bd0a6d5b260d591a507da465ab63c7bb23495b162e596baad6f009cb5b56c38c62118421e550d80de5432b60d6a51f355afe2338426ad7b118421f5699804e06ac0e0969922195aee8ce845d087551ce0b687bf08da154a307c46108750db611a8ef11dea0db48c7835f06c245e411e823723465ab48a7436da8e63bc477a823b048209248bc914f23460db430756b9804200642319334ad6313bca8e460f8c1e54aab57c7b72a555a3e31988b6a8e708d408796af069a00b408c83510ef2084413e802f2d1e468ca699199231e08ec8bc8773064641bc08b90eb02760d9c8cb9473034a4432a39c23b22f22c9c8cd82352d62008400c80910d0259cc07981010df23e6c807919d095651cab57d68f23465abc11a8ef11dea0d7c3cc91792d5a08dc8a7568f822e43ac124918f2d1e5aceb4d910cad5f5abc8d1823d049245e41af918ead5f0c8c087906f00de01ac11a81051de23bd4b59952b0ef21dccb57867cad6f5aa4b5ac0d5201d5ace191810f20de045c8758119046a008400c873906a2057cb5880912d1e075488656b180de01ac08296af88c211b4233919b233e4664277812b108e22bca8756ad823600b4a95833f29cd5aae80796a98352068c861811721d55136188944cad471e8cb5156a781d202c2b52c09701615a8eb4d918ead431124218569f84ba0242b4ed19707e64692b4dc3f923495a66807969781e60352b4ad395201d5a4ea60900ead2354ac0a1568f83420694861835d232d5a361b1836b0ead4a9e40192a6ad1721640e75689821e050ab43c43b23355a163ca87faa9f7013ca7d5683803200840484347802e007c048433f868e0cfc3ab54e3a67e538ab40d51f02594f260278407279159fe12e867c868304d41a083490ead59f60a794d0a9a7119ca6955a9849656a2416c039105959ee01c815308aa20b2b3cc4070c4210cab3bc095015d0bfe36482feaceb0584a385673807e03e40485473889e038c04a947309790b363ad87e085870b0c16686b2ace30424a6dc4f32a3902ce05994db291d59be0848333024d59b6045808d0c6219faa72c46729c9183e3078356acd70134b34c829112a0e02b33c04d089a1884414966590da0882b31c427005e04d2b30c031005a109c0468134a4df04a49378536acbf09041c0565d846e077c0fd565b84ba095430b565989a2595e363849ea79b116c9e652538206494ab2ac2c7046600a4069565388d6510433d5651807a1144983564f9c92188472a564d8a0a39e2b25d20f12460dcab24cf3d0b963ce2b23c5c11ecd591605092d4ac873a4c2e58e90ac6b1aacb1a5641872256eab1fc05300aa52fab1ecf110b963c4ab08d6111d7e3c1c19a8e4cac77037c71a5639891e4002b1bc80d0fd558d615394b9054958ce37d8eacac6339140a98eaeac5f1b4c39e93e8ac5b19246a7562b81d202d2b14c33102a2049ab05c5f50bee31b66348c6d0c9231aa800d60b1e96113c7af4eb99d7240047675627866a523ab12c7150ced588e0ab814f1cb157f607895fcac43010c01f82a6ac2b1aac3a985f50bf61cf415282a12b6a5852b0fd3070f46224c1c4561d81ca586e04b80aea97317d42fd94b8ac33059c2ab561781de038471a561586a2084aaf5c5f50bee1e8caf54c7798ee31cab09c335187d5846b088e4f065e391ab08c33106663b02b07cf210b963c9275cc243047a3ae2b06c03d00763b12b05c45708a63d12b04c0e501da384ab03c82b104e20d4a71c84329c558163a287510a2a39147568eab1d5e574caf65603868a56eab00cf5f0b963d9aaffc04d0092389aafec09d01a50ba637d82e8abf757ec78082391dcd57ee123823d1da957e6afb8eaf0b7e3ab2afbc5c30b823d6aaface590b96395aaf9ce550a0a3902585c109161557c648a889d076957be1588e3aaa6f1adca9b55ed8952140466b4d5b9aa619046ad55eb98e631b463bc64118ed56ee2fa85fb2b7557a6af48dbd0c9e371aaf4c6430c9236faaf3d251110957962ff8ea8abc722bc42955e1809e012c73855df81d64a8aaeec7450ea217dc2fc843d0a35576e2798c3eabb33dc47b487a31e3157367ae8eb12b9a3aba7aecf5d0b9617247b24f5d9eba171c7ad55d78d26)))) (q (q (ReplayFast.packedGroup 6 0x101c09b919d083f11a4305437d9de23bd422f850d06fa5abc2a943a19de23bd4232837d2a561edc0a0855286fb1ec4b4a41379de23bd4b538835115a106c20c85fd0bfe13cc8a791a10426174c19f87b10a1e1472064d06f028e430c0a8918f02a6467c0a7910d00da051400991a3004e008407c967308be1194234919b2332467420380c9026e22dc455841909e6539a09bd67906be45e2064c4ab2d69004e83780210192004c0a78153221a0df48cf4013819204dc8a7906f00420064009919f08da0df488683a1012203c4b5543a182da463c1998105231e0db4a91401387420324837836d020a13c40948841108e21a445784e723321144a87841f0832466c2fe801308c22c9c33e91790c3e0882273c10509e204a442588df25020db40108495091646848ce967b08aa171406d80ed0a6e485488684ff02ba430c28293cd23350e860648137229e41bc1d084e7233e13c627784ed233212548d044e78f3a0db40829652874304dc3ce96c7020a41bc0948849112a453c1b6918f05070ccc1c440c981920a0c3d991a4850741bc9408f9b050603241d0919f02a6144c082836d005e13c428584e7105a112cb43451386da0414222846b10a620b2285c4ff1f360a0c082906f01920e848cf81530252210442684f12d0604f409c90c289e304140a98129108e4a041b680db2cf659448ce91990c1a132c34043a1a5020db40828021003200bc23687b5298a466427890c3028e0e8404880db105a113c33244f188da4a041b68105004200640b0809101b613c441684470a26466a278c11721d6025c00c846d00420584048806d029e0544886918f0c1603cca39919d201e13fc286919b080e229a064d06f1de23bd4064814702a60544861919f231e4a54a9540c99f36032406d84e781ba403c01380d481933e6c141906f250204141b6882d088a04a44238837004e00bc7788ef50162003c04b809521d6403c08b811f023a430c3ab80c9233e142c8cd8449233a0a3607b80d4819304141b6882d088a04a401c802f0192466c316843c85074a0409b914f20de00e41b68105004200bc7798eef1de23bd4a64919f02a613bc27884ed09ce46648d08467084e1834243919d01d21154983882710562594423933f11860a34141812701620ccc1968097012a02648c790eb201e047c08e95150eae44343be85cb2ac6130436d84baa503012c94090c2a99304dc8a7906f06da04140178ef11dea11b4a8691a109e64664a6284270bfa53243ce952f0f7e430c8c781472bc553262368137229e41bc1b681051de23bd4b4d90c3028e5ab40b5816d221a463c07294c8ad5b3bd4778846d004e008400c802d0aa64e143cd96cead370584a9596958a1e154aa86c46d1de23bd4a8690c3022e54bc8759387034e4432a86c36d020a051ca86879d2ca71efc8c795e38666049c424889507115436236950caa23121c8ce550dad924e1e2e9885782d6155a1bec46d2d1d0aa627784952331032622580c8853f0a7c34f82a8826f41bc09b90c310ae44341be815d005e3bc477a94d3233213bc279919f234254bc23685d30aad0df6837813721864e1c9408857221a05741be836d020a0064315882d2332036c935951d2335539e0c891a0a70f3bc477a815302a2467c8c796ad252b143ca395281805e013c026919b22f205042308631087d49f6076814f06da041401384ef105a0124b5a4857826e430c3d7c117034e43aa1bec137218600bc22287af233618ac8cc8451233e143421d413786fa466c230862b233204dc228844f233e19968ce96c90c1705ac0809682826f0df48cd846120de051c025803906da008401681370c16021406d882b106a19940d6910d2ce603cc7cd900f2cee09f41078211062e4a02305c01924d60e860b596c8826f18ac8cc906f028e012c1b68105004e00b48cf84ef026e182c1d0820f10ae20b40618f9b054a037413580d3201d215e277814700960db408280db10590e8609b85fd20de18ac8cc84ef028e0c8ca928847115e107a09bc37d233618ac8cc846120de051c025813700720db4016821306460c5ca928841108e21a498380db074249f41a8861f0c621cfc8bc81210446031cb4a43a18032036c935802d042611840178ef11dea0e8433e862d067e137c21d485381d24672064c50500960db40138841108e22d4983843101b60324b5a437d86fa1ebe223862b23310df6837814700720df48cf862b2332141c203846d00960db40828021003204e4317884f10a6187c455930701b602440b5910d01da4674b29871323491996236804b06da04140b6968328e6036c27f939c8c5f04e442b84348c5700bca6945198f3219f21bec02d005e0df4a69919886fb53b44278843028e18bca9285fd0646084a1b6c02d046a01bc1b690c32d36463c1208249229e468c1be846108da119c8cd919f23321464837950d0646084c2fe862e8a330db4861969b231e09248d18241229e08ec8bc8ef11dea14621bed69b231e09248d18241229e08ec8bc836d21863bc477a837d0a330444a7490eb06d206dc8cb437dad36463c12491a30482453c11d917900d608d4082802d005e3bc477a906f29a64664315821329ce17f4305837d04660c7428c866523364a543d787572d9a19fc3cd9510a52b5a6c8c7823b22f20db48618ef11dea1d1c08f929521d6) (q (ReplayFast.packedGroup 6 0x1c84128866324f60ddc15181e504661e5449a56878d7a350c3608b710d72351c45b8c952ca635243bf9679187a0c241e283d32cf71a0c34494bcacf30c441c593a6aca719b440a8771266d4aee35a945705fa1fbc92b835712564aec2478720abc711b42ab532584b24c92ad7c253041d54be235871704b61a024dec14d080e141420e89bd0a710db61b68426aa571154077881eaa3311a42a955158f2e18eaa88c04b029a20aaa1fc20f287e0842a86c7710c2d5426386829d060903460378067016a542420d400f801e0342a78c055045e00caa76c0f72729539e2a08516a9af184410954998212054ca4c54c98492056441554c5a4fe56a43bc93bea8e71b2438f541381ea4eea9f9d4d710714f1699f8384a5234a440e748eb906e23aa9b4c025084d4bfe12b861125fe09f499ac2110062534a97fd33f00d202d294ac78d0a3d494e07b80d28153096c92940a78152029c359528183623f5a93ec10304b61c5c1825277862a00ca8cfc6c70d6546760ae933488335b2c20c480390064bfa8cdc58d29e1463e9d8927722f305e40ba92d4814b03d4052510da59e1c02875c311069d430e39f87470f8919a628b878d0cd21452831c5f90bee1d443a2851520c3117421e42d985b233cc2d58d7285b316c42d38d0085a30b6435382d0a01f1b7415d4f9b8dea1bc45ea4ef58be61b5c9734ef38d9656ba696d3f30da61d043f84c41a5161ddc34f87f094cb09ac1778a650549144e3c78512964f0f741b948b9a0c613ac83048b786320f5c9f948ad82ba050c2718564914f0f3c8e54853928e3c1430347b386320f5c28947af81e64e52332c38b250d18b63a083728c1b0fec38f460b8f0e14949e245d38d8e096c38b9215092d144e1cb83728a1f1ae4a9d44f190124da2273d30711b614ea20fc7a306663102154c5ff1a59004e15490c3022e43ac0098087004e03540de900e870b02541c242a985524434b4c969c870b0374058436d8d9a185a154c013010e5ada0e6c1df0439032601e844f260d004e0098111021e43ac86180c9034244320b1c0210032059c2348090827b117c04840c98026058c0649683022243ac08790c301e622e209bc7b10f6e044a064c013021e430c044811121d6009c0da96b480270734154815d026e467c837838509de4664009804f0092466c807845b01e65a0a009d06f039a045c87582a9026e467c1c284ed2342032400991a308b20db409e8039104e4cfc0c896c0870b0734154815d027a004c8d18137233e1164064906f06da04140108019105a04a402780490012211c8cd900f115e03cc048845b08324662154c1cd0f5e4432146c04f26ad04f60e68137233e41bc09e84ef09da46648d0828d221a03941548f9a851b0574b5c819109e104f606d81cd0042006409e809102ba443406f80e509cd04f600991a3026e467c22c80c920de041409e919d01da03a48868f9b032246842e281291096237cb51853c827b118c8cc906f019204dc8cf8013234604f48cd8407020a00b40948459108e21244578895083a17f42ff914f04260c8c1c2838b231d04f606d81cd026e467c83780270a1e0a3409e968308ba467406a841e8a1f13bc276919923420aa424384f190a63e6a146c0c920de041409480db039a004c8d18137233e11640648021003200bc42588df051a466422d809102be05748c7910d0f465b1429e428d81b6004c8d18137233e1164837802f051a443493e96ba851b073406d815d09e25a0a0e6c013234604dc8cf8459019241bc1b68105005e430c025828d233213bc41681cd09fe14148cd843b09e311748ce80e901c6139eb498f9a839b04a442588df08b2533c29b87a3039a5acc8c7428da186012c00991a3026e467c22c80c920de00e41b6850f09e2443428984e70519144e27691a108b2012c01c836d0552121c7cd919d01ca172c9ab450f805e13fc282919b08b610ea278c013234604dc8cf8459019241bc08280210a1e466c22d84f11f360644b3991a102d213b48c787a3299d13c6287919b08b6430c0258013234604dc8cf8459019241bc01c836d0a26463c0b4968301b603cc413900f267e13c2289c45906da04143d194cf0a2613b48ce84872341144e0259519109a04e2287d0c30096004c8d18137233e1164064906f06da0414a76884f109a210c09484ed234206447cd95192a2113c604a80b089cf03b42e588dc883f038c8074137826e443420f919b08be00bc21d850d09cd107e09b910d083e0a368ce80272d520a34807441f8192004c8d1906f00720db409b910d01da53ec42d841e89cf06b4861441f826e443407680c90b86073a09bc0c90026468c8378021003205ac20f919d026e430c02584e72336504c08284652332143c07484f11f35143e22b803906da0414a7d882d106a13cc8d08191030a3e6c875850b812e5a9a278c1912da5139e09b90c302d6008400c845f012203cc0e1900e826f05ac0108019026e466c22f850d0122075c2a74137822e43ac00991a3083e46740b580c920de00e41b68021003204dc8cc84652ce602447cd80db012e53ec1d0c835016104de027811721d6115c01c836d026e3e6c04b80e906fb3ddcb534137822e43acb3894e68193004c8d1906f005a0514036814f028e054c0a8910d2186467c8c78117023643ac0648f9b012e0e848cc837d2336) (ReplayFast.packedGroup 6 0x4f72ba6c57f02fa4a3aba5c039007a13eaba4c6490f021e9aba3c6cd0c315b961f196e4ae8b51d421e574389865b1c21357258be65c92ba0c31b03d55cfe13b827300655cf6240847f062e00cc100834ea8a31dcca28573b89de44f2b9cc6bf0c015cde06195172459250e4a1834cacb7136c3ab54438dc24b9a942c77925264a5c1069443274e596c233829f017e4a12b9ac03108465692b99c31d006547e63af91f8adfb1d7cb7e555388de554ab98c42709315cbe1188370adbb53dcb6e9210a3371b448cd51f98f0647e2b96c87305255cae35d81f70c9e552c301873126d55ca635b864f0df95c9eaa4954daa9a1bf2b92c78712515c8e43d890f056e508637f821928415c8610c837b06e142ee2c480c3217242ea8dec11102690ce63af8338a173074c0999044a0f742e483d91bca1771b5435395052b425884103925c9ffb3ff40e190baae3f1a7435882a6ae3b010c01f829eae3705fc088819eae331bd41f38678ae2f06c480857158986109ab89c02f02fd5c460608498a8871de4a2150dfa1be06e4856570f84020a9a940d0b703863fe28ddcff3038642c285cd1bd09da13cc8dd50af9ff6070c85c4ff1835a4a027eacfd51fe141f6103834ca0f741ec275907c9fe342bc0e18ff09fab06b40d88fd4a08b1624061819e9f8741140e18fc29f0f3dd40e18f86ae1b06c47e9570b8c921bfa91ec77924795c262a985e4aa971adcaa557078d6e193caa4954d0dfd5c1634b97038d4a125ab80c465084d5bfe36e86fea47b1b34925923d0c2d5bf63c185250f515bee0cf96f982ce04d2b7bc64f23815bd602b843900655bce1278232ade319046f856efaa9a5192b76c161028554a61189528a8eb1e64a3a51c18c9237828ded1c120fe13bc8de56eb89ae158ab74c2d325c20b6ab73c02b01a94bae9758232adcb4894b71c6a70cf15b863c086d70c9218949e187a6adbf1aec14952218932127402292dc929f1f4426b892692834bac30b92210c39182e3af860a8783253c4a083c0a47b081491e55a58c3a569410754678c9e1d7435b953d28560b744aa946705415b7612e84610d015b6e17e86c90e415b668b4828b1f59554639c9550a7cb09b49f256d79e0a243c30182850dfd5b56118860f06f20dc401796d382be050aaacc6f305a6556431b56d18c7e1bfa0f5c273045607aa98ed4f72422118498e840d0ad55b3e35e87630c055b362bf96cbad8e5374917856909c65b262408032ad8f138423f8564ad8b11ec06186d5093d4b2623d92c8a71f131c061951709324e3c959525d89924972b5ed6bd0eaa1592b60c34d29ea0a7c0c3856aad7b15a42b2873f09c20d3c10094dcad77193ca55d4ab285557c613386e30fa657c2a9ec6d90d6e50ac327953cad73098c9b2530d8de653dc118863f26195ade377826b05e21b241698357054150de960868f927e1a3ca1b56b584de4892307d2110c1e53dab59c57f27a15abe26d939aa9771b54a5d56ad8dba1b9c6b256ab8fde1fb4b54c6970e721fe2ab5d56b0dfd5a8e1e4826305c248dc9b2969d90ea252a960d2c125894d262669348ad3754ec9879462aab70c241e1955aac5b193cb16438782b20e1aac8c8152b2154ce33995328833114420c54cf82a6533a9e4c447279102ce11b80b2accf08f4b33434182ca0d02a30c5f728c1585634c9614aa470544a9144bf82ae12fa9c4c7db27114e2e02b938a937b112c4de54c988b25322aaad2e92aa953f612e94fcad3320442c348778dba21da4a1c24b1285542612d9508a98b010ca62519d80a64672875c38b21d559be0a8966ea89b17d4a26568784a25b32b13c2372c4d595607a965495831a645605635829e04a2a87c44b2a1d54960a69524843f08f410f552d848254b29d9c781276556fe3669686a9af095ca6b558982b65a22a72c25729c9523e11b948e884311e421047cb8d321f2aaa4c6b72a91559e34c9634aa270584adf54f982ca544a1c8c39129f1531e3709588a91b1b0cab3543181ba531a9ffc25329192e7e35c8b9ea633205ca1849378f0a24da496c7851259248e126892292431e3c490436580920d924f8c45b13e14b6e23295d091071e4444152938ef24ffa93fc45b252549de021927e862f0c5c93b48e7a5ba239c96d526f82a649ba802c0c30bea11ec802849f0d6605dc0bd842326315a4e178944eaca74c544a587e290071e244015437a4a20eba49ec779041a4accad1827104da00cc18b813106a924d62c28ef28d0711ec2c1856887735a646a183b916e21b0435d8d4b1a8e1dd490b43b9ad26352c35c8d47126a353437688090d06325413783db07711a0e341889d2d32350cb498d4b0d72351c17e89351a9a202437686b50d1250dcb4e83af079a1ff2341d6931a961ae46a396991a861ad417e89351a9a2024376871d0cc6351466d863f0d0a1a0c483893d2aca34aa49ad6931a961ae46a382fd2d32350c49a86b52d363254a1b969d2d4659ec3bf96531a915a8e1e683d117be1bbc13582d2ad3b0c24b3c8c3ca86f0f14a1b8c3cad375a4c6a586b91a8e0bf497c5693ad325a4c6a156998d6a1adc35e8d471a965a5640792bb8b1a1fba49ac9351a965a546a186b70d7e351c5b8880f25755a5649a8d4b2d271ad4b43c77527d124d635a86b90d7a1b046a38d4316e217d417e96871a9a1f5c37688090e3a))) (q (ReplayFast.packedGroup 6 0x50645ce51a7972a35d2812c56f25053bd60b78b9d128624640c083cf07fa100460182f71035370e36f86289b2b0f1c13286c126e5238e471882127f65baa6bdc3d3078a0c24b3d94372a7535d618396529a170f44ade4ce9a8ee0c7c1194c0182fa4bda5fdc38b1b850c1eb7283df060d2f9e3769004972b15bc453c47b25050c1e18387950ebe1e74a2297950a3a13c45ca8bfb114e300465f8c651ba235ec68583cf019e1f4c18484d50a4a1e0c79d9025105e490c9c88931234e479c37d91f8914f220c3ca84f12f5e1e542788bfb114e1ae45f38ce9128a54ecbc48c2a99d31f343ce851d2e7e0f1418497d6914f1e7428e8c611aee2ff41e28525114d2fee13586f505de0b5c16994c1044e08ac152829f0d9e084a5cac795060e5114bca84f1172a220c6ca4b9591062e525f3cc492f9a2f9a5cac7cd0f2a13c45ca97cf0d725e4c77a8947128a24fc483890f0f3a14743af8ce92e7e13542928783061224a4a2c8f3b079e2fea5cac79509e21e7437a8b9504625b54a7b92110c1e1d0418d831d08c24f3401596e90d3e5694b6e868106de022c0a14b95af5e2e5435c8d751deb54eca948b469aeb1ae43e6879d0a3a251c4a2893f120e243cb9f83c506125f5c674cce916fa35d436d82650f02192477a86fd0946188abebc75f09aa14943c18f2312512e565cb8c611aee371ca94830917295e56bd386a52f295f4632492d0af870f3c48c5445860e1e541889445071619941b8976d12860d34103820111065f0abe4c5832d895f0ea0c8232acb30f3c0679024aa530f1ca4b544586221e54b8c97a711060e2c34b86a70d4a0dc494197ad0312250c1a6920f28890c1e1ef8306925f0f14497524784d60bbca9443078ebe5f0cbe083072fa25f242ba97192fae1ae43ef893f2cb2491c92885ab18560f3ca3157d78b56341abe4cd970d725064be457c391065f0abead3ed10f15f466cd85ab1a155f0e18394190f2a0c4433c838b0d2e1a9c1b8920f0466080495955f184ce0f3c15b430787be0c1a9bcc1092a4536566e88d0b1af6182c6e54b95aed6251243bd25128910c1e43b97192f865f043ca888326f21d7caf897cf0d725f2426b85750fbe36544a2893f06f60dc4b2c830728b22e5465c83c72fa1365635c875f0fbe251447c97491b2a16ac68257d38332067c04f817eafa3494413383cf075d5f0eb8c887704325f0444197c2af9332a45f697cd18a159561269654af871d7caf897c30aea5f3c35c87df128e24fc48392512ea22e5465c83c72f915f3e5cb8cbb18c22ff436097cd879e5a6aaf8cd9b173632fc6328dd11a1630046e583c306121aec0b884710be657c2be5c17f03295f0e5c297c318a255ec91b57c581fe5a2612683049b87250c09996890cc92d8e5cf87de966f1cf42fa9277069d21de1c583110f2a0f7c1b8971910ee5f1434b867890ef0c441c5879507be0dc410c97c126f21d7c43b97cb248e2e7c1e39531170a2e5c5b18b93166e1f7c36e84710be2099c9724877973632fc6e88dc318020f3c3278876af971d7c5cf87e1128e24fc483925111065f0c92397c9af925d44a368bfaaf9351b45fe57c784ca0f3c170941aaf8b1de41a7820511064baabe1cd972ea23652be0c7952f7f0f7c278546d879e51b2b99c31b2e655ef6a6082a4af774a0c35292deaf7347748f187a323655ede358847f0902588401957b58b0a53cabd9d30f12315ec66ec85b51a155ebebc98cba958317e42fd930b15825372bd6c4db0ad95eae021804106a95ea637a97a78f261ffabc7c79d0a3a5e3c6be57a5ab12250aadec6e72589550e90c942aa493092c1194f0b8b6656f25e8c6e717a13946327954909d61e923ead543127d0ca677987d524920c7c7858175042a0d0482f8e51210a0ca44944f0ba36a3c2c276892920f20c1cad58372af470d5c14f5653aca616d42d68cf4aca736742d58d0c97a31b945e8492faca624babd0d0230362449abcfd1dd23aa13bc847579d88ca155aa21c5f308e2510abcdc0a702fd487e0be921eaf3305f4a13579788f65e562c19282af273274641860b19715e463c987faaf1f14948ee52718fae1bd493852bb9b361b4495d8d9aaf1b408c0e190ccae7f31242d88c2aacb32fb42d58bd0a48f32a42d58c8289c711ec2c193f126161384271973f0d650f960418045007e01f4b2c924686270c4c1f2518f85e209ac91648e7862609bc8c792b30402239abc5c2192ea15e263058c5eaf0f5b74b975785ae3e127a6dec63f0c9253dc6de578385ba4e860f6829e87cb0f949d0438f862204cc1c78350a94b52948fc5781808a010c30e577f853e064c1a6577d898e5dea942c2dd250950b623d849c84eb05f413a942cae5b5cb44a3577b88f652babbcc7a509d6180226fc14109be0482bbbc79906e15dd633194f6a8b317cca2c53898f364e22b8ac49d2e2a127abb9c6a90ead5dc622c84e6aedf2fdc1188daeaedb04ccb44576b8eca1f34bb4c4d52e49556625985e483d70c6c0f5822b03ce1a94b74422d845a5562bb3c6cd0935106e2ff841aadd715d4b7557658ee25692bb1c45710555d865d1864117515d7e0a884f6857b013402482bcaebb1ba448a575b8f4a1394aa4575980aa015c31e57578d620a8ab85c6d72e154d069a084baaeab07941ba575383ca08caba8c6d70c921e04312574f8966) (q (ReplayFast.packedGroup 6 0x4a8a5fcc16f2a712fb6135954e9593575c1db492784ca0f1ca94930f075d22b63e68927125225444a288ac927717dc33b8f7091f74d6c9b248bb86120cf244dc1f728ca23ec19e469187aa4b1232ac30904ca07dc1da95e70679156e1e9955a86ff0bdc980432987a21b9c13394bc864b0b8437f410b821616b49cc410b82164e641bf83250ab60ca43488ca90b0a1952348cc01116e0c649ef8b8517da0f54170953c8cab55cc654455b82164e641bf87f31de61dd436597810b0a32a454a946906324e249a943299b26300465b43258216163408593990efe0dfc32a86910bfa17c426b87cf0ebe52a48cd8cbb18c251a41eb88b706324f7c130869f0d5609e45cb947f17fa1fc410a86bf0dce0f5439c873f258a45948af89530ab60c9419588f906521ea2348c58d1de652a46df465586fe042c32a8c010b0a52a465d465582161f746cb880f25750dfe9cc96bd0caa0dfc34883d30c9e1dfc3af942b2d7654f4a9b895512a6554412280ef1e0a23e418495490f4a11440ac83810b52224c45d84ba8d23042c2c6875f02164e64b5e865506fe50dc44d84d71de60c2436c86f90efe1e7436887f10e721d0434883cd07a22fe46de9419172609941e186bb2f0e19dc8ef8f2b0ab71f3c2ad95628d230c243bf87cf2856254c4a8892911321a4449d489bab7e31721bfc10b0b1a5af432a84d702164e643bf875f1de652a46df8ac9158a17c48cd8c610612253c4a8837f172e50645fe83d111350dfe1e1837e91371f3c2f883091252226caad92c5172e1b9ca2956c98e7e4dcab5ec10b2d2b1614ab9c6d108f61fc439f8564a8a750645fe4655a73219546cb943718a20c24a298d930e6e554632785f10efe1f3c3af895512a63c1447c975b1251514eadf810aa86f466c085473787a650aa32ad3a502150dfe18482650efe1f3c2f886bf03ee20c439b8f0510e6222c98a946526ca0a5419b83af0cae1954073837f07a24ea29ccd39902161d7ca1b83cd07ae0f746608c030fa6099ca298d9d0b0a3bcc6e285f12952374c32786b72336319c18495511afa13542928783124e1cdc4178933262a23d43d59573075d55469cc943707ae330408583dd1806514cbcb8d9ca9531b1440787eea8a7099c3e993a51ba61b748cd858d18ce3bcc1848dc528a617c432786b7113a3c14487891528ca1bf4237974f173950de9cc810b286e330418c88b727be51a45ce8c030d3e4fa43bb877518ce371435f9381101e374ca52c2e1289b1b7432796ef0dfd50de9cc810b0ebe1f4c9d28dd3286e16147798dc50be2193ca268d7d09aa1e0ca548c6706125292a54c5851de60c441c587772f6a0d441a7976d28b349dc1b7544daf2e50daa22d25111e950de9cc9652a7f70c441c58370a74b1b14b4a53998216486e1ef88010b1a5aaa77ad7a70d4a4a0a6bdc1b1203935d64a888992ab5327637787d90d8e138a5e8c3c72f664e921d6c1710aea486c44f931511ca252c1d64b7d88e25d721d6c7e70d0e5baa183c2f705a1042e08583072f61042e1d683d7075a35d4183810b0ebe2df43bf875f2f2e35ea5bec3cd0fb22b6c56b8cc118ce0f7460197cd125e1ad436086b90d7a15bc9fd4a758d4e0a92085c3071aea0eb408585b3060e35d41d6810b0efe2f444a8882107163bd464e8a7714ea54a42c1847b2d7a2df29b9c58327312f461e692c507ba2f42085c3cd15b62b5c660838b07ba300c1339373021654a45ce858308f65af2085cd7d0a4a1354191875f128a24fc46688f924a25bf48fc8249286e13dca91810902160edaa1bcad715b615bc23d96bd0ad22e740b78918a6e7099c3ec87cd0ebe136c3cd944d1b8a1af49b987df0ade4e629b9c7d909b61e6ca268dc50be2251c9b9846f122a1ba468653738b06159298fc6c32495479e115837088ff1d54b99847f0ad92fee4a288cd09ed22b6a5487de875b35d460088ad075a1dfc3af8d7b115a35d45fd858323cd2fee6ba858317f535ee2d98c9d1af631228f3c38b06221ce4aa883512f565db41b7805503ca5b2a5fdc38b062222b46ba93470cca0dc4bb68bfb069a010c10096caa35b5bd48d3c4230821320eb6396c90ac922b66ba8c01115912060bd84810ad930ae3218936915b35d42c18d75075a0c1c3af877f115a35ec2da8c82915b22b42da8c2a915b1e6c26d879d06220e2c332934706e204fc456847b2d8a4f74022846326120ff4b608207233922b64a1847b27e2061c0c0840107fa206c38c870f09390eb66ba8307075a300466043ad860e3bd46be879d0a3a0eb43e6875f234e319c1e283090fc622b44a251a78a4a13543e6875f06460e2c8d38b9d2cf237149f58945119a23e445684f72dfa47e418786572a45469e29284d50f9a1d7c1e39529235a251446688f9115a13dc8fc830f21eb0924a914f3b8d920a92791c2fd0d924c7c13597bc9deb5e5c6ba43ad860e1e748d3851d1afa0eb46338309078a4dcc3e688ad113625141d79237079e479a456c7830a4a13543af88f92e4a24a48fc8dcd1e7618fc1e794f718050eb6183838b1aea11ec2b78ad715b65af4183838b0622469c6be87830a4a13543ce851d1aea11ec2b787cd0ebe2e741e395292f1e3c8c8e58945127e206c49483cf24a20eb460190f505ee3bd41fe88ad06dd4fee5ce8dc51ba6401417e92aea6e7099c13291e79806) (ReplayFast.packedGroup 6 0x36926d5c22510161dcc3bb8df717b616b46db4bdb8e7e4e6a112c73f27360892553c1d90e821ce49fd838b0cca32e4ac4819f069a0a6c4a14aa58db61b745ed43498efe1b64be742258d7215d437c856f0ef21ce4552863f154e19243278a971532367c6d58349069604c40998cb91f7a089416e8b87015a061ca138cab04ca54a41e3972c9b5707643a08739033e4114060838b19720d344a1825320e12a9e552863f0aea1dcc2b787791b461904c058dab0716076437c87790e7232e4553834d033e411493b825301f641c631b86f306092a9e3b98aa3154e1de439c834b026204cc7de8b8d044a02b40c39075284e251c658887304ca0f1cb6f4225a0e227c424c822524ba1a5c1268636a0e318d4ad3925d2a09089624f84990d4a4b7492e82250c6d3ef685d86d52612030cb8f92790c692a9635c857510161dcc37c856f0ef21d64b888aa51b4636e45538aa303b21b64c0586ff123e247447688210c025b3c3f0841309d6105c27981ed20e20fdc1a6813320ea12642ed952f24ba470c7de913f046a0394145815512c941d60618187171a509ca948cb0a0e31de465c834920ea53bc838580b85ba0e2c65c571190165c442da8d60af9f1bfcb83891f09d623e4aba57119016358436c877f0aea15bc3bc87592e221e9c3d2837b09d632e416e970719ed5c4636c86b90ef21d6449c8933121e208437f86fd0fc20b7425997112e6e2d82b88c6b90eb21d0417083c7286e32ac9ef8bee9ac315d4be787790aea369c35c856f0eb2358449c8933121e208437f86fd0fc20b7425996d72e6e2e426b0c7791b4e15bc3ac873923f235cc6b087a70f4a0dec2758cb905ba5c1a6b0cab515621be43c08daf27f60e2c332822f045208c465c813f02820b7492e92dd2e0e52bc2099711060935666a88d610c8635626add62d1ab539466b18d670c9e355265cc1d907f932b64058dea91df23bc32f4c9f8efe3942643cc87197216542cd8cad2f2e327aba1c57d2ef65f2449e9742990f602c64f85b1190d602eb57980b19595e0e22f843e8e0b1ae432796cf2f061c12c0cc2fd24593cee17e8f3ab02f500cafe5815822e604e050817eb02309249ab580fa982408ac06c3df2d095a7e235969eb01716ac6435809872e1e3c3e24dbd89ae13da3afc75f0d7215d46de91f88fd31dbc3f4580788ca011402880f526496016898914109de4162095c153021204aac01cb832d5e2e42c00d3f7191d4fb6a1483c903ee4fb44a257ff8bd6063c2f157fdad9e5fee50293eaac3b3ddcb0e57ef8d8e5fbaaa7c10710590bc613582f12a9d5fe61e391e0927717d449d4b378ea62cdaa21c7d12885106e229841aae6b1b34b9a43e5a28e0f92923c3dd248d370e3c28dc2a8cb1afca325527809a549a9dec75d27794fbe3b093eeacd700ecb35536b8d7e51940fb936aafef053c41657f58e8e1592b9fc4050e420e6cb9f57f38d4a1592bcdc1d90b12030c36a904503360444bcd57f1898e127424c950508f25afc9a557ef898e1c82bf6c4650aa55d3e26385892d56178c0e9974eafd70f0c5d8522b84a61012635c6490c8631aa2c0c58124555fa62c6881aafaf1f7c3f194350d720f14beb57e789ae13546b957dbafb64faabf2c80b25be1a949b746cb8d965e02bf1c64f2fbd48ee17e922d0d4e48ea957d71d0fb2160c95757e18cc61862bedc6432fb51fbe40887eeaad31b5c3249568afbf1b6c25a86fcafbb1b5c37e57dba7724af2ab2c0c3053d201e4039564aad355a495e57d99746506460657d79bca2c7458c8c79127a2eaabe7c6db1a015ca636d84b52e511fbe2c587eeaf7b28143ef57b5896a1c02bd8c6d90df95ebe2bb8b40af2b11c46715793a8322f82b5ec8192d795e3e6a88b730b12131c40c80c32a0a5b6abc4c7d30dce099c48a57878eee485abbfc8112edb1ddc3f6575d8b1652a2badc7d304ca1aec48a55758eba55d2ba7c5532e071b1c263846d08ca5c0c9a5573f873a4d22a2bc6d328ad5c9e2b785ecad7b131cb5e412ba80204aab92c69d0d4a1c72b7ec1d908015bbe0ec8402ad8b179ca8c85e8852f0a5c14e86b2a0fb060483e8090aa571bfc37e952b0f495b060ec8404ad7b1b1c1bf466b898e1c8a31cc6eb0c7110de33587970dd610dc31a56ab8b12131c2f456a18b56323aaacc7a50dfa1484aac51ada70a4b748d68032a8df0b84a3755e7817611f424e55738d9a4b74ab98032abaf105c9ab55738846125a9d0c94725a23c1416e93a12d9d0eae41088e307561f8aa10c2e12842245aab1d67b25811a2e26b868aa82f048c1a6539984ce22b2148c26305c20a42728c75f1ca14c3e01093988fab1bb43ea530185fa48b435387d4a4771b1c17e87d5282d22b61d7930f0fcd1f5636482fd0e3a5b6c23580c309964c04495923b08091a2e2ba8685915a1a1434587d50fbd554636987eeaa6f5dfcb6054bd8c9e5c9a957d2af200951fe2da8d06a86f193cb6b54178e3a0bf42c180c3245a5b14495826d29ad4fb6443833687cb1b1c1f2463dadea18f29e8c58527a14fa635c87dea73301dc09a535b8da24fa29a9c08506094c061ce839b264602442658720a57717c4a0b93eaa547011401f849e97db0bbc5f651df90025aaa6bacd75285545962c294a89e5722d4b50427382c2578a116c273045936f69f689329b270f249604cb781c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b042ba8a2911c6379443c891d0dba508215cc68b0ef2086c65687590e721534a0f93e725165e64a138c0d174609846d3816f0aea28a44718de510f24fec36e82e10432071c15c468b8ef2086c3a087390d161534a13838b27f651740c08d148a9b1534665468b8ef22bec57b821b195a1ce49fd8dab28ba08a408581d103aa15dc295809123e247b4234846d08be11940c884a10c691a1638686b28a9b0f3c9fd8231181911d62ba88e2875742ec473421b8a9a1a2c10d881902161684156c7790b3e345a112c04f009a370a10dc68b0a9a1dcc3bb881b17b628ac345854d044a32b43bc87730eee1cf439d821b1956367c6d38a990f021b8c1e892c512a22084a948b87055a376c40d42ad8ef2086c345854d1b4e206483a421b8eb21de465682250a9a1a2c51583ab043628a4342421b8dc61e042f9857509ae1f3435c86491bce5b7c3ef92d10ebe013410d8531128e25141568907121e2df448a88cd11f2188c37e84752e963caca9546859bca1a146624a2b8e821ce41c583d725ee4fec6748d15049a06041fe4a299032208e2ca810a8d171a2c1eb868b0e724fec1c58ce9049a0ffa345c54d044a1de439c88230d163784661877f0dce0f4413392c512aa4fec1c5887b04320adc16e83fe8d1715343bc8a2919961a2c5cf810a8d1715343bc8a2919961a2c411822507aa0aac3bc873f145615bc9178c85275a4f52515c57d23e128a66568779145215344118759044a1ce49fd838b1456086437185771bce37941ff82dd05fa2e8ca1a894710f657c2514c225104632b43bc875907a24bb44a888212a5236ac08585770a565b7c5144a2b9b56042a345ca2b0216208c6d5468587a21a2a1d5c57509ae3784661877f0dce0f4434283ab258928ae411854d0ef2511c2ca854d044a1de439c8da71b3e1b9c1e892ed27f60e2c4aa821907fe21ec4a4c2dd257d208e2a68225195a1de43ac8823021615dc2958a2b288e252493d949f15ce5b7c5b1549f9b3e5b7c6d054479996164c655527b9a22164c54c8a9726022e1a688caf715f64c045d1494984ce0f3413e86c1078e527c4a48da69457208c085852b195a15dc2a687790eb228ac6f08af715f6332cb6f8de52476160cbfc8ba29457208c0858cad0aee0f3411287790eb21dfc37392c512a22084a9a94350d7228a62ce8b65145228ac9808d10973f1674642482397b60f342a68225195a1de43ac873d0e76208c5cf8da71b3e2a649768951104254a45c38ddba1765e6a5cfc267079a15d45b186e30d1625241c581d9080a0b7417e97d11bc91a2e3c0868b25da0eae1d5895096c716b46f04ae78b5a37924a4c3cd17460f1c1d6482399965c4465545cd901636aa2a6c54d2e5a042a2a6c54d0a5632b42bb822505561de43ac87391bb61e043718ae707be4fecbe0821916c6251c4a48907104618a42e684a91a212d8e2bb953516c61ad4061927b27ca0a7c103823295cf072411287792f7e15346ed86e30f02099c2958cad05560c8c3ac873907be4fec1c597c104322b9c5718b9f2a6a251c4a2887b120e23e431486250f52113432681550702224c98380df01d60ae25cfcb9f07fa49ee17c823324f6511a6edd7c11bb51536112852b195a15dc3bc87590d721b74b6f9535128e25241ef838b121e208cbec81c90a9a5bd438057d9adea1732bdfc52b195a15dc65687590e725efcb6f97cf190d5efe3bc87392f7e5f3e1ed928b0d4e1ffabdfd7bf1989512e3a0873f02fa4b8c358856c9817162406186d52fe108963bc944b0216302c1128c0d2e5b1ce4405913e844b512c085822510164e4a112c3dd1816512c0858cad0ef21d6439c8de127f60864b968de51bce08946d5572d903236aaad3c80b0ff1302ead383dd18155c462d48c849a1f15f49174c0bab4e512c0858c0b1a1e16b43bc873f283e4e6c6554d0f8ef216b46878cad12a22084a9487792e2250645c35711ad5e15fc5534d0f8efe4bb496286e51a1d0eae2ba83aa9817569c3bc8c0b2e22367c2d48d0eae231de413a83d31985302ea25810b195a5c446058daaae23569ca25810b283e32b43bc87590e724fec10c8de707a65af466255a78ef216d45e9544b8ef2569ca2585a11819512ead3852b195a15dc3bc87592e221e04b6f85a11bca0f741c582f72f9e25144a488f910464af431f944b2e595f3ea1a97d8ae5b1bbc2e684b30d8e1c7ab88c7791bc2167468755a78ef2569cb8c8c04adeb12d468756df8f021ae4324957eab4f32b42bb87790eb21d0439c838b07be5f041b882191bce301cabdc7392805379e35c97512af61f7a68ac8b7128532b63bc87770ee6379c6aa8cad0216167c68a54ef829659a28e1c893070141d62d0810a995b1de43bb873920ea37ac656913f87be1fea83ac7790eee16d468a4dab83b25172605c3490ef215d45ed88191b410d263bc87770e7208946d5834920ea1b6489f93fb0716086465c82dd07a650ac4aa887b120e5d446ef8231257e302a89fccc90e6d41d64058777044a2f6c838cdbb1f7b16ac6934cc992aa254c78288f9193d0d261a4880b0eee36ac11287790e821cfc6568b31165a335435b864f27be4f9c945942702ea0c7c0bc8c1d17621ac401986dd05c25f3cb8387810f06104c6f88d912dea10421a4c7771b5608943bc873f0b5a332435b864f30160d22664ccc927ee) (ReplayFast.packedGroup 6 0x24fc92880bd15ce1dcc36383ad0c4e35a42bb8bc31b7211ec0b78b29164a0efc2c18cd3092e127c1e38265076653b40c1901f035e4492642c18b092d2e865738773075a2e845f0cdb9178716446924ba18e7e0f9c9fb816f15ce1dcc4a38f0502ee189c35e87590c0e07b449f9251128a23341d68d690aee334c1e38265076a1cd41c5941709f50eb63b98ae71742375c05e881916522c941d69301175d0eb63b98ba115ce375c6928b29164a0eb466996b30b5636e21d6c77317422b9c6eb80bd2d7a306c1318627078e1dcc5d08ae71bae02f4b5e8c1b1ad2189c3ac83cf075a5b246dc4ba18ee62e84684877317421cfc2d493731b312e8605e8b9f90320764b554b87a342407c158918496e7099c5be4b638ae615d46a44afb8b124e3a278c73907b613c2577c4c727452b9ebe080bc959320643914897912e457a553c107028e521254cc86511252a5e1c583dd2df91cce2bf81d90bd102f6b6487330ee633f42da80bc94b31cf439d83ab1bb51cc6a0c8b7e87c71d0439c945f07160f5c97b818107c515863988561159128ae2f883c72eb61e1e4a393388e6716b405e45cd830e127205ec0bd07be1dcc3c380bd0e6617346844a2984c6250e170900e8e671e1c05e87730e66165467e47338ee628e451d87328f0f167c2d580bd0f0e24661c583df10165bf23c3c0bd0ee62b3c5668d990e6711ec2c192830e7e4fc43a0873907160f7c33293fb11ce5e92345c641298d189e3b987770e7e189c9b98db68c4f1dcc3bb85ab1a45132640587fa87c734549fd40bd8ee602f466983e31bae1d0439c943307160f5c45b93fb25ee51a465c8589049a250c34f86b1060a061c264849c87c7167c69240bd8ee61ddc6fb80bd078e2ebc1d38b29164a1cf439d833f1b7216546ed8dd6867f030c39f873d0e761ce4be493f1067e4fe205ec7731be61ddc6fb8b29164a35a43ac873f0e7a1cec39c80bd18360f3c13383ad1b720f8c5d797c927e24fe4061833f91ce118c19f839d14550f8e3b987591be602f460d83cf1ad21ddc6fb8267075a36e439f83cf27e205bc38640bd8ee61ddc6fb8d69017a15bc2bb85751bae36e4b5783dd154d02f63b9875902ee1ddc6fb86b7057237bc32086d716522c9439f87390fce251c49f8f05120e494430096cf082607b41ee866527f65d0410c92d90c4e1cc43c384291b1e050496e8411006609dc1f18265175e02f4ad043e3876a51240b793f11b710afe32097dc84371f342f8857516fa251c9f541778e8205dc3b98779043637a41ef873907160dc410c97c11bc61a2c6d18c0107c6331c4a38d1310f61b6ca018c09079e099c15f468b82ee1de43b985ab1a250f8e3b981770ef23004663838b15d62bbc6a98cad0e7e54a45d088e727e1086e3b981770ef216d468941778ef2086c0bb8c970e66355c1f1928b0d4e1de439c868b1a86167c66e473384361de439985ad1a6d1cce10d877902ee300464b417782ee086c3bc8a2902ee05bc1f3c73f27e105de10d8779195a0f9c5f0817707160e9c52c8a570eb2246469b8733078e2dcc1a485951a851cce13387cd0fc2251c49f9251076a1ccc5be8cdc92331cfc9f881770716086c3bc83e717c2296452b8cad0eb20f3c4738b73078e07d448c48e78b06030c9fc97c908c6239c0cf834b026628ae984829e91cf07440ea907c82ef086c3bc8a5914ae32b439f86b90d8235445b9838b2f82355cbc78d432602030c495834b040e164c69b93f10b0605dc0cf83f311cd28a60b88d369293251447c8947120e1e043ac87410e721894b9087a687cf086c3bc89491aae0f9c39c8cad0ee61d6415c93fb055a5f046a782191a8635443c086d70d72356c6f39751120a241c48f89392a8925263bc8cad04361d6415c83dd1a9e252435c86c11aa23c8c5b94949a866325c3bf83d30dbe50cc64b82ab25820f1cbc98b72855b202c92d421b855a41d4156877f043624fc90c89490d231b9c3484949843624fc90c8949055a1de451583cd14522f0cbcc85ad17dd28ae3bf92c50dca2f4a514c3d30559086e39f939b04360ab465687790eb228ac5148cab2a522e1a515c21b055a16b43bc8a9921761cf439d979a84370ab43bc874104364f5c2d68a9715320eae36a83aa84371d643bc8cad055a25243bf821b0e7e28a451593f7152e2a645f781d90dce098c1ea92c512aa21ec67b946f2836368416e86eb0d8e2064b9f4a2ba8962e1a514c5750b5250d45b2494984360ae61c583dd0571238e40593e08d170f6cad342ad855a086c2a6c3df11050ab615687790e7e0f5c665854d02de05c4471454d8ef21d6415683d7199632b41e683dd181a099c1c583230e1a2e8c2a6810b0aee0c3c06197d71a2224ac1f9834b033e160c1dbc5951b4d0c3e2958945127e233447c9251076e1cd4398830f09ee4af487a87a88a9b1de46568ccb0e1a2e8c57d8af70693076439f873d0e7642ec85c90452f360d2cbbd953705f2497215cc7410e725cba156c77904361ce434582b90a9a332c1c593fb043208c460682ad0691238e9f88da6869332b43bc87730eee1d646f2881b11c61ae41a497d491cf030c36a82fd07fa54fc0e881d508420242156c819055a042a471cde510361b744a48cb88e1b5ecca94454d85721a2c3bc821b195a1d6439c941f27ce4a2cbcc9427181a2e8c3538da702de)) (q (ReplayFast.packedGroup 6 0x54ac414881d10ce11cc0fc827f25cd30ae25d8a471ed5302e05e894511f21d6410d87a5198a47e414c85d28dc30a644a38f0502ee1af410d87590c0212bc05e894511f21e94bbc84e5198a47e449f88e10ba6189636e822b0c4a3614346c2b917d51896b5786db0d1a08ac5528d0128ee158c0b88c8e8ba708ac2e944af853208ac25786d70dc23482257c75902ee02f44a288f90436251c78286bd0f025de430087a50a6211d4085841723f2243c14c822b095e1bf42e9cd8b2d5e33dc6da44af817a1e0410d8947120e188c2148625128a23e43ac87a50a4205dc78293b31a265b3c11583230e7e1ce4b3580ef25a214546c544758f0215dcbed4299845602f43bb84af0532104c688810b185602f42578299082634440bb821b0eb2354214cc21b017a05dc3ac8299021611d435e94a32a6911d605e8299021608ac3bb8c2a853312bc23a86b10d4e1b1c10d822b017a05dc3bb8759098e5abc2be849d0ba620646c897ef23f20a6449c8bb11e0a5ce22e9d6af0ab2086c11580bd02ee1d6439f86bd0c0223b4782894512724ce48fc93f727f2329c1e39802895f11d435886a70d8e086c11580bd02ee1ddc3ac84af1b762ad435e8c0b0c0223b47828945127254d49f591f9021615bc40c8d73098e32ac24e97ef0182174c2a181d315dd302e1158777095e36ec23a86b10d8e086c05e81770eb2104c6a884c729212f6e35e94a3120912be2d584750d621b1c10d822b017a05dc3bb87591a4e1af46a88905098e251c7828cdd0c0111d6363821b045602f40bb87590e821cfc39e873b0e722f6c6e184751a0224144a38945127e241c47c88e123f233cc25796eb08de1a3435986eb193e1e04abe44af82de05c49718c8e88eb05dc6e186bd0eb21ddc05e822b04362f6c6d085f10ef21d0423a92e30b56162426393510d8e32d440c8c0b2fe22e44a60952904ca0f1c811894723b2129c257891488eb05bc0bb8dc30d7a1d643bb80bd0456086c5ed8da1098e4d4436385f10b1233a449c89331e0a208423a96cf0c022bec9f59339082613cc5c88819092e1264140846f2982061c48a9099095e3f2a674c7590eee05dc05e822b04362f6c6d08dc30ef233a447689450b5620646058b912a520f8c65a4ce98b121af426396cf0c0207b42098499030e060c1a6837b0f5a14846744dc38eee08ac5ed90709b5716ac6dd4bdb843608ac05e81770eee1d645ed8da1821630ac6a8ccc502161af4a9a8577128e251478288cd11f25b3c95e87ad03da1cbc1bd941709ed344636384c7199311ec2be8496995b33544828cb4904736d46e985911a41086e10d96c90456208c5facbcf1b39208e11580bd104635342c88ce4843718fc6648cad199202f40bb864f04562fd45d580bd045605dc327863f29ee305c45b8ccf04ce086a5fac22b017a05dc327863f199253dc60b8263043708ac05e81770c9e18fc6b294f7182e5b246da8bf50d7a086c6904cf78b563482664d6c902ee02f4321822b193f36bc2d58d1a97eb02f411587771ad62fd40858c2b8b3e349a5fac777017a05dc115864f1bea190c6f886eb0c7e32aa5e7c59f1a012a5e0bb86bd045602f449c89331e0a208448295292a6a042c54b863f0c9e32b458e8bab16320cfc6da4a9782ee5b3c0f6838b069a010427f822b0e821cfc39c958906ea01549cd894994b22e42166d3b9059923ce32786dd05c24b42115c0bd0e7e08ac47985a12736042a479c5ad11e524162ba93ea91e733242da8cf7120a02f411585a102162fd466481770e722f041ee82b927f6321c10c86430dbe30ac4a48a971206241c9f58caf11e624e464f49058b6a332448283dd179d24162da8cc9179e0f4c48285b51a212fd6664877717ea50cc1ee82b9196636b41e9890499931ddc6d58d51045602f43bf81770eb21af42d085b50d22042c4aa895312a23c1447c882127d633246d097789aa308ac05e81770eb2354435e877f0b6a1a444aa895312a23c1447c882127d65de43218cf89aa302f43bf81770eee1d6439f87391b5a16cc1ea86910c8635446b84dab8b6a33fa6d0c63f195a33ea663cd13070108ae2d080bd0efe05dc2f8873f0456368435e8dab1b86378c37383d1258a25544a89789104211bc66393ea9bc716d45e54dc39b5630046e14da18eee16d46714d519b42524a115c22b28660f7415c8d510b5a24141e98c929bb716b469a422b9bb61d0439c838b07ba0ae41b893470456241452e96cd1a89241648292ec9bb750cc1e98dc38b6a31fa6d5c5ad1b4716d466c4da18852254c28a88f927a535462d68d389a9f0f44a9e4d25992615cc64a4d15852a039c1474d138cae0904b674d11857233e267bd433179d33a640c8aee99bb104ca484cc78ade1592662c52b0215330e35f9212995b1bac655c819269524164828952992f5abc650490591f2241405e81770e821ce4615972127652f860aa81cf260a0e0254bc819152d0d263bc86d501865f2423d9715008a00941a44bc387160f741ff83fd03b2206a5d0d5492d9e1bf437f93eb082607b425982dd0ade53d436a849695cf0e2cb60462796fa337a1d6d4dd27e102f605e85a1075902f63b98ae7075a349405e8baf0b2236e45948b25067d0f9e35e9534817b0eb4313877315ce35a40bb86bd2a6a2b9c3b983ad17c202f41f343b38a46522205ecba10826) (q (ReplayFast.packedGroup 6 0xd249f59339078e54c21a4c7590eee05dc05e821b04460a6413f82b9128e2f2c487864f0d7a1b7437f834905c254c21a4c8f316bd0c9632786d501860c949f589471e0a243caa496cf0e0a104c0f6833f89665c7c24d43258ae6336215cc64f0d7a0ae4bef891f123a23b441095492d9e4fac99c841303da15bc2b98d25078e2dbc06183138daa5e1215cc6db0c9e1af43e685f11a6a32545ef847116e6099c51589130d2a251c5b8891d11da2e8213fc223017a05dc32782990d7a0ae418986db04fe251c48797df0dfe1bf45ef82e109664fe45b8427f88f6088c05e829902ee1af43ac93eb267215bc1e3928304fe2954528833f16e109fe32797df123e23b447c954904fe104cbe48b6c8627088c05e81770c9e0a643ac847b19b60c4c48f891d11f2208413f93eb204a335a189c0bd02ee193c11186bd17961b7437f86fd05c212cc9fc8b5e8573088c05e81770c9e0a6435e821b0eb2325415c97df18fd0ae6327891f123a23e4410827f27d62e546484299ae5a0782111c1e1044608ae405980c84471ddc67187770b3e352a10dd44b07c6078440581e1062605dc2f887790ee61ddc10d822b0fa2088c6b18e5117c61adc36e83db25164f9c1308b7905c21bfc48e97951225088e115821b03c20c4c3a083db25160eec9f3831f04c21a7c358827b02ea088c5ef859f1795088e0bb86bd0fa217c43ac82231a8e2dd42b994350c4e251a111c22316e2167c5af42238dba02f40bb87590e7e23cc170856f0ae65c1c52a8a510826088c019422b8436078418980bd02ee1ddc3ac87410e7e34fc69d8a4f149a2f7436e83db25160eec9f3831f0d3e1ac413d817516de00cc47982e10ade5c1c2098223892e127c20880fd24d9086e27881e1845607843bb8d6b0446030c5378a6b043605dc3ac9419067e2f946a082991aca5ab415c8d4d0ae64e849f542b983c208ac111941917ca05dc10d87771ad629bc535833f1a820a64b568d6501861af43e685f103b20eac6729045193611c41a5826725ce0a7c48d95568533030c5378a6b260224ac40c81ed1a9a5b3c2b997fa844708ac0f08b7b04560784672829917ca1ddc6b5822319360f1c19282b92d92350215cc17704561ddc0f08d6b267224fc35e94430572357a14cc17704561ddc0f08d6b0d7a088c64d83c72672251c49f9251064a1f342f8873f19ca2df46a08583245e05bcbe142238eb202f4115821b03c21ddc6b58325053235940bb873f27ee3504a1983491272251c9f585731a9a20640ec84c719ca2bbc238852104461e921a4c1e104562f9439f93f71a8205dc3bb8d6b0d7a1f342f88b7d19c90a6611581e105320c961328263193650cc5f242998eee1dcc0bb822b043607841a486f91ad61af43e685f10e7e0c941e38c9b27ee50cc6a08be52d5a0a6448e891308e23392192c6bd2672251c487832486931be416e82e117862f92192c6ff0db6339214cd6ad0649088e0f0822b017a1e046af86eb0eee35ac3e6817710325b6c1f182b916f6326c5f283c704461e1a13fc78324d1088e2f88cc283c71b24b4941e1845607843bb96c920e1078614c8177043607844829339017a1af4a9a810b27d6078c1158777044609fc65683d71ac109fe1158ab1156a0f1c4a44223a8960e2c05e81770d7a0784a9a810b2d5e1cfc9f5856f0532086c482933903c608ac3ac82233002329c36d91f9069224e4b6b8b5c844705dc0f09339078e4fac2b780bd0d7a54d40858299043624140f1822b06922dacc01860b23f22a5c5d441e384561cfc58c8b1d1b6a343c9fb8ccf078e2eac1c588e683c30a6410d822b017a251447c91f903c2174c6e9859f1a41078605e81e30e5e12bc0bb821b0eb2251447c91f9127e23840f086db09ca18946a841e182ee1af410d89471e0a02f44a288f923f25b3c487893f0f9a08ac2f886ff0dfa0b7425984732fbe042c0f0856f0aea088c973827f2e6e600a111c47302ee1af44a3890f04361bf425987591e0a180420981e10ade1264a6080bd128a23e427587ad0aea5f7c08586ff01de5b3c11f91f904560c8c23784a7092e1b54c01943717c207647f941e1817a251c487821b02ee1af423997df02161bfc37e80ef1e0a5b3c11f81e30e5e12bc3ac8601082e104c01d894511f247e449f88cd0f9a08ac2f883230a621b84064881f1052224c434886703c24b9c238868d198e02f410d97df0216104c14c822b0ef21dcc111468d82ee1af410d86fd096608acb578cc91b0a1a3436a98028d1b08ac05e81770eb223cc34642238446327a0f0c23f04fe07840fc42238dfa12cc37f823f0b121264a608a4704465dbc5fb96dd22fd291e067838b202d1b8654796af195511ce05e81e30e5e086c4a288f923f223344a3890f1e0a08ac0bb83230eb213942988a470d7a1bfc37e80ef2d9e08fc3008417007620ac46184bb0a5611cc3d645318a625d7c3d644e5845602f42ba8577021633cc11596af1a0111ce35e86ff0dfa03bcb67823f19d218020f1c1770d7a086c3ac89471e0a180420a84172d9e00ec05e894511f2243c49f87cd045617c419197790f4a1e9c95e853109ca344c95d81e318161b8496886fd01de368461587a50a6233148fc87cd19ba11ccb578a8e9b431af437e8d13000a33a60648893198d33763d285310f9a11cc655c5ab156511ce37e80ef0076) (ReplayFast.packedGroup 6 0x634b084be38c7e17d46f285fb175612bc35f945118f21dacb0883090786048c44d4bdb83922f2c56584330d5651a466785f51bca1d143a9873d0f8620341f983fb1bea0dc45ed8bab24ee2cdc1e38ec103ee31e25edc6ab0bea1a642fd82a1054a483c109818d273d2b2e3559469199e17d46f285f71bda1d143a986990e7a1e7432186771e5a2b2cb1787eb17560fcc1e18371166e31e2565cdf503b22b2c23a8d64979717d46f285f71bda1aac34c8397071619dc21995bb18f2190c7678eb303ee0fd45e1c2a117552e86af78ee697330cc41999160972b11a42684b7595960f8a5b6c6ab28d12d7e23584f0959f31ec637864318e92b366b28d690c9e355a565c10b1a992b1e2349326952f042c1f14a8fa286170c9044a59a28648342e5920894a317242e39206948f2d442da8a4710162d72523c5b10b5616d45aa8b572f762d72515c6730cea02424a6d03b096247f24a4c75b2dbd24f63c68556926701dc03d854e920b1e4c26d88e691d701dc03d85528f231bc43c8975890bf1dbc3f6483f89da02c447585788acf205499b43c18ace0f0442f974d107d239e02980570a3d219e51a8a33006520fe41f85a128fd217e1e08567107e21162d985b519d920fe58e8b19077d159e1e08ccf0b6a32221e0c3c1108a0f0464485b12fca32821e0c3db107e0f040be878287830f042cf85b10ace35da1e0c3c10b3633b21e0c567158e2b2c1e0483f907e3284bc8880b108b32242cf8cba907f16c4644413d80ae04f23d6c6b10d3e4a8a3c3c5950b4236e21e0c17d07811e0ebd686a52f4d10ce68e859f08651c160af94708993474c84584ef23b510ce1f187051b6216b4264400f80e220ac45f883f001e10ca264c3e31be60f7c2644779878e09941e887778dce1bb23b9c6c11b251c162bf87050ee65abc6c347738b6637ca395c0bd040243aa382c80b0e0a1a94393c7950fed1c169418d870b623472264c7f30f2a1322370c0d327765092298c80b2d0913262648df2894f4bb496b89368843117421f43e387c636643ec8acf159a10846ea82f10b06129c35a86bd0d821ae46e08b9917ce373a253c3e31b324dcc2108dd505e20f8c6cc84a7197a1d446a486e1173214c49388c632f9a2ffa370c3e31b321a0c0b784211baa0bc42538cbd0e1a0f3cb8c8bfe8d931f64bb9856c88431084346c68d27023752346c3e31b32160c17883e31b323424bdd85b11af1189e05d849e8c4b17c435e92e5267107d60fa83b48a6302f49ad8dd505e20f8c6cc97c9159a2b3c49e853108c64fe41f18d988a6302f421395d10816557a278c5f70bea19f205fc0bf053d139698281ce884314c44008dd685e30bc43608b990d7a370435a84e51b9e375c2538cbd159e0bf43708c630ece463c9578bff1b320f445b1892e85e313946e782f1094e32f41e38b99078a318c36482fd27ca02f45678acd071659e4875838f1a9255046e082070eca606406192dd0d4e54fc2108091099651cc9fc849b0c7e36642098bda85e3375c3128dd709e213946e78dd7094e32f4376826704ca2ffc5cc82f1127e4864976862685e3129c65e82651732099c5ff953b05e113966eb84e50d1a2e62376c94d0dda1cac91a468d894e32f41e3870512a220843464705894e32f41e382650db21ae431286eda58a1c9c4a644e59bae1ae42538cbd0dda318c28783c50ece24fc9b3921909ca2ffa376cdd70fba1be440d86d90d722b3c18886ed128e243c38286cf252e18fc94286fe8e0b37043b186b90fba1be440d86ed128e3c1405e90eb03da181c20997c92ca51bb605e8acf159a1b841c78dc127d615bc5b1838b21d63664aa0973d040e4f74be4846326124cca370cacf159a24f2347d2cb04651a36a4b8d488c4f491c6e44625894e0f4c65e45d38d721f82178cc6305e24ce46e045318b6a3422278c6e51a1113969238dc907a64bb21a5c26b0695129e25392f6895f095c10844a787c605f46cc4473863202f41c5834e8847407489081a921910f9e86681a920450f8e2d58d088757108c24f434b8dea4c4a192c09f00650c3e35e92ee84471f64b2d421bacf6558c34787e083c302f4021804106a505de9aa934e817b088c2d396c9017a0784378873907be1ffa05ec22302ee02f410d859b02150ae61ef866482ef0c3c3bb8cf919fe02f411187830eb2086c29281770c861e94499882105720c3c10d8a21143e0f8c52c8c812a522d82187c5b10445017684484f323a10056422801500ba049a15cc80b03c10a6600381f884ff077c42f948e844707841ef80bd0436088c08581e110161ce43fd81e08447165413f8223017a086c0f08177057211d4441829885731ddc2cf8cf08533167c675422385720a6405e821b0a5605dc3bb873904464fec10c859f1a32347c3c09751278655d215cc1e10de25e9a14cc1e1110605dc05e821b07ce251c48784750d7a078419187590e725c6433c86a50dda5f3c64382b92f5a05bc14c8f9b2fc6303a14cc3cf05310ae667c97e31b510a661338577061d09fe1ef81e084475f040f0421b83c25f04111821b0b3e337a111c1e10532086cbe08d468437086cabd81e08437088c05e829902ee086c13f82b9064a336a1a4c1ed2ac90c960bb80bd0436088c14c827f057231fc1a48177017a086c111829904fe0ae4192434984fe088c14c81770eee)))) (q (q (ReplayFast.packedGroup 6 0x2cb463e8351069e35e41038d8705de30ac17d823302b602441b883f12b124cdc6fb8d0f0a7e57626c3c3ad0d5651a466a8b2d1e5a32acb1f87450ea61a642fb85fb1e020a94b0a8e9707523cfc1ee8233183a0dd45d0810f013a4b526bcc73d19561d4c1a783ad0c8a1d142fa85fb17622cdc108837104a60f747808d1985c23072684cf2d19563c5c32287450ea617d434c85fb0bf21cf4b1787eb101a20446848351069e2cdc10883711dce023c11a825307e6013421396191e023acc7a58f6701d60554b2891c29a1358bc2fa85f718de31d45a78c7b18ce1adc36b875d0f025b5c49c92bd188932ae1d686450bea1a642fb873d072e0e2cadd8677194e3b3c6558c7d2c5e2d3c79687eb050a0fdc7804cab8bee17d41cb86770c8a329c1c595bb1d9e0eb435586990e7a51a4796948b195632b43f587f107da0fdc0c48f3f1e023a5c14283a916b932b66f581f7176132ae79686ab0d3258bc15082a7166233541f495b51e7e0ea474b43ad8c8a1aac2fa86990bee1ae41d6837b072e0e2cadd8677194e32ac3b394691e5a0f141e48c8719a62d7436b878105420b74ab54cab994e17dc2fa86772b760dec35c86ab0d3231bc63a8c7b0ec61b5c49d974907ee24e479682a1286e2d3a1d6c6452c7e0eb46098cab195a342478b8e5d02a23464ae48ecf04820e04a91888f020a042499f92d51d2e027c0508e17070a38ea68cc6ab0bea17ec6bc4d098c8a0eb460986ab0bea17ec68c8d091af352e46b0d22d042934662fa85f71ac134261d69610995b17d42fb804313ee2bdcae58b10995717d42fb8cab0106020433d4cab8bf217d41d68cad2d7e17dc32287450cee1cf43e28c132baa344c31f963f1a1215040a08cab25a934263a8967527e20b62661c3332a4532b62fb85f50cee205c1d68c132baa344cb1f85fb0bf232b401981412c22319c2cd8c4e995b17e42fa96bf0bee19dc40b83ad1826575431f86451957584435c86a90d3217dc63a8c67188a1b5ca9a89470176126c48792b098271d4c39e8350875b58fc3a286ab0ea617d434c85f70bf61cf402083ad0cee344c08795ab25aa0d3c2578257017219ec152846d05de1f1411984f787e20dc21d6cc130bea355c3b28041024658fc32286b90ea217ec2fc873d195a32ac94f88170a423714a9a8577128a233427b84d7075a369a655cc130bea1914020963f0fba1aac39e8ca71a1e37a478b85b703b23464759815528d2332c1e28c6f2a8232ac96a4cad8c8a1cf499b8cac9957024c05d8e1701ca4a4405846278d521a643134c13998619143a286ab0ea617d434c85f70bf656ac1b994bf1a260f7449183570466021c0458135004e044406982a11a1219046558c752d46304a684ce791d2e06d471d4cc3808258fc32287dd0d521d4c2fa86990bf21cf4aa0834f25aa07b46618ca71a1e5b3c476894527d615bc05d971499871cf43a9834f03da5504b1f8cc300824b5409187630c8a1aa434c85f70176127c2b7858327d6251c4a28f05119a5b3c68486412b8a14846de8dae99874b6c6614d6386663b2a6b0cc6f0c8231d26a8d7bd0c01330eb1f873d253e56cc661921504ae51426a4c0eb17c134961c587450d561d4c34c85f70bf60dcca5f83dd166e483c1194d1d8dae1b6c68d4d198bea17dc3ce86771e59344e3a2875306e652fc1ee8cc69a1f206c49d4d098c8a1cf431f929f194d34060ab84e699e30c241e2833699d7392c2778ef699d31a6439e81910fe1338e0c8849699bf3b4478182871c3133767688f190666397a663c25125d1330e2fa85f70112021c33d4cbd821e00ca656c93b194f17dc6534cab8bea17dcbb04ca7994e193c3208dee994f17d42fb91c11bd130ae3a286ab0ea61a642fb85fb185532863a2875305960b1c1b840ab821e02aa64fc2530421324675996331d3d32260fb8baa9857592ca5f4be386121dac13281f726ca222419b4bcb9d9a17fc7a44bc38d521a6458ec46309392b2e7548e0f1d1a03940a7961c9127002cb1a46458bea37942fb8ded0d561a642fd8acb28d2333c5f18bcb0c8a0e4c1c58c2b04262f0a322c5f51bca2c5c58d85f71bda224c7838ea51de23cb4124815501d6190c322929a9127224c63c83c3078a2eacb178df4912710142fa8de5163a2c642fb8ded0d561a6439e88930c8610cc4068df5078e2eac1528bffaa8202e496a48938ea61cf41a883230d323acc78b8f0102aa091407592731126220417683c7051237d470b81930fe12f2e5f185f51bca17dc6f687450e7a32245ff83e907e22f2a644c6ab28d2333c2fa8de50bee37b43a985fb0e7a0bcc1778211175630ac1a78c790786400a5ffc6ab28d2333c2fa8de50bee37b43a287530bf62ffc5d58c2b18c756dc1b84c2b86f60e5c1c5843318f21d7432183c306124daa5ffcbe30d5651a466785f51bca17dc6f687450ea658bc17c8df525d20dc49fd839718f210cc1e286431e592f8e3559469199e2b2c3a287530bea17dc33b839717c62ffc1b883fd04a2302e17792e897ff17dc2fa867715960e5c5ff86ab28d2333c5f183f124592ffe2fb85f50cee1d1439e840517cf1f14236931097b7045cb224bcb8f8610cc3218f70959707245e585f50e8a1aac3a986990bee1cf4a348acb199e10cc5ed8be317ce4e7c1a782070cf611b43e283fb26612f9eaea8c792ace) (q (ReplayFast.packedGroup 6 0x19f22b3d5d10b122f0a29ace7903423a5a295ce011d3e0a1c74d4475854a0842166c2cd0f4d0bfe7308e21035239fa178c251046502e612692e8816f0eb417882ff017202dc35587530bea1a6439e834f28d20a8463e83399a26335217fc7450ea60ce41f7837081730bc405b963f075a1d1435587530bea17dc39e81d103b202e41b983710a5620541a7946908ea14d417f44758d321aac150873d0ea60d3c2fa8b4f16ba2e8c4c89611078a1af4087818d1d823c1c77897cd25aa382c12080932ad902e617880b70d561d4c2fa86990e7a0f341f983dd07ae0d3c15080b90e7a1d4c1a784750a6b58441e4818d1d823bc41438e0a8a571a842fa86990bee1c8438e846b02020944a99867c89ef09041228ebc867317dc2fd830105ee08ca178c0b7075a1d4c39e834f067230ac17e82f118162d3a178c7530e8a0eb419c82f706024ba41b883f1079a0bf43559469016e0bc439e80b70ea60d3c63e847598520f1c79943398d5651a439e80b70ea60d3c1d685f50d3217dc150840507fa205440c83cd07ba02e41788c7d05ff31bc63d8c6718ea11d462242f18bea0bc466a8cad1a110bc62fa9237079224fc760925103ee556c66540b997462ec45a78b3b16ba1af4b4d40b7ac7e05141d686f90e8a1a843a985f50d3217ec2fc8043016e52e4109821506ae575411a827d06e20dd478b871d1e020fccab38f2d1d660ce40aa887f11220e0419880b9197a397205bc3ad0bea17ec5f187530e7a0d4405b80432c7e05141d686f90d421aac34c8d791e2e1c7438f8f011e5a20645b6824502b6043c96a82ff0a562cac5978dd91bee159c13e82a505e213dc04e84451ece38ec29a8cb68acf05143a287530bea49dc5d8837105120f7470b8c1d013a2e82295c0432c7e1d4c39e83510d320eb4350871d16da043c96a8f171e02091419181ed0e8a17d4bfe852b24ee0dc41f98eb301d616f45f0452b8d561a6468742ff8d5651a42fa86991bd6332c1e38d0f174502de3a2873d05fe1f1caea80b70e7a0e3a05bc3ad0e8a1cf417f87c50f8e1c542fa85fb095e19ccaea80432c7e1d4c1a88131016d0bfe29583ad0e7a159c021963f0e8a1a842fa86990bf61cf43398675095e1ee417f872101222094615452b808658fc1d6873d0c9614ac080816b1456159a325c7450e7a1f1c38987c48a570eb439e8567102a149e38b840489ef11a43a9873d06a2059c1784339848a03ac1764145875a1cf431f856702890bc602186ab0d320a9410380fd0121072e2fb85f90a1a10fa0a2c3390c7e0eb43a286a10ea617d434c82f109ee1c7c0e5814508d2132c994951302c22c9a0a2c63f0d320eb435084f70e3e13140e5863f0d320eb435084f70e3a1c7c2fa82f11bd22bdc19c8ca7103237140a287a30a4e3604aee919d0b823a8a0a2c3ad0c7e1a64350871d0bea1c7c77e814509964ca20a2c5f50bee3784326864b15f22bd41d686f90e8a1d4c0a2852b1d5e03acaef93a9159e0aac97483708a571d143a983f302ba0dca0e5c6a10d3218fc1d684f70e3a17d41788de90672329c047808b103237142ab8d570aee14ac77e8f650bea1aac0e58eaf07e60614a348f251e7a3a4c1d48cca839717d41d688191b8a17dc6f0864d0c962be457a86f90396577c56781b31e792b3e2fa83d719960f1c79287a31e0d13de2fa82f11bd22bdc19c863f09ee0eb2178c3390c7e0eb42fb8b1105e22b3c6f784f78e8a1d4c18082f71a4a4ba427b95d897c7094c17e8210959f0ce41788ca70c860eb43a287530bea17dc2fd873d06020bdc17e821125d22f8c1b883d719a60d3c1e39003159d349661581612c7e1d1435087530d320c0417b932325d211a41b883f10e350bc62fb8b11067258fc653863f075a1d1435087510ea61a642fd85f90e7a1c7440c8d250c860bc43c394dd0d9134962fb8dcd0b3e346a588cb110c862c9205bd2d50d3217e4a9f80b724712db62fa94bf1a4a0d5a19ccca716da0ce46c386990d5617d42fb85fb07260e2c1098acf05422f8c1e4900297c72ebc3218ba88bdf48dca9d8b5c867318fc1d6873d0ace2db465385f70bea37846f487810d320dec3e686ab0bde17ec1c9838b04262b3ca3482a119962e8c1e28309246e251419c8d5696db0dec65383ad0bea17dc16e8d8707160fdc17e8acf16da2f8c5d183c91e652f8e6cc8643190e2f8c5d44d99975e334c5f1c3c917c5357e6af86431ad1361e31f83ad0e7a159a655d17925c5329e1d6873d0c7e17d46f585f71be2190c2b38df698571d143a985f70bf60dcc49194be966f579474d4645ac1e3a921d6c5f50bee1cf432283ad166e18fc6539337101a5bc46f54b37995617d42fd8b37064630ac78b8d872c5e08546c94d87995630ac78b8b3706461d143a985f51b0e0dc41ab8d939d9e0cbc7964d87875a0f5c66a83ad165a32ac6158f17166e0c8cb1f87450ea617d42fd85f91e5a0cc419783c31cba3b3c5d883572ace0dd405c8cbc985730ac59b4d13995a2ec4684c3c31d8130ae19195d51956344c605d5ab2c212cde65587450ea617d42fb873d185619dc6848d8704b64c4423687c507e20dc46058b369b0f32ac6bcd63f0ea6078435585f50d3217ec39e834f2a8212bc96a8d0f81720a92684c5f70bea19dc1d686990e7a58dc63e4c2b995658fc1d687450ea617dc2fd873d1a12) (ReplayFast.packedGroup 6 0xabc78681510e962b2c79b81cf109e20d4451887f05ce00341f88f4c801b0abc09187530e7a0d4c7628f0d02a23bdc3e5800d1c1e062c7a48f1d050a5ebc1e5400d80720a1c05794e312da003441c88268f971aac34c82a085cf0abc09185f50bf6372477b8dc5042a0d5c13e87cb1dba0b9c15582b1277638c26e2c2af0246304a427c2af1b8a3c323a5c2af1e1a216c3a58ec5109e0c8c6e6484f855e3c340918dc91dee09140a880390bea17dc2fd85f92baa084c7a5808f29f6213a6e6c2af1e1a048c3a58ec51b923bdc122885b1b8b22440a883808e97216c448842d82a209041998380855f10b43a582af1d523d341f68f37159706bc5e642af95963bdc3a5842d055e4cfc0c18f1d1c1e0a2407380af012a2f36a768e3095971d2c15788430bea17ec5658e0f007e027c9ff8ec51e3a0cd40c18ea9029e049c082810725aa014c7374acb855e4cfc5e68acb1c620254057827d0672370c7624acb979a2b2c1578ded1d8a0fd4754814f29c6370e1458f1c979b03945e64acb864656ec5654ce385964eea3a5cce31d520abc99f8e8d0e96383c6e183f51ded370e0738dc52c35338e746814f1b991d2e746874b19c63bdc6e18dcd9e3a04241578843024e0c8c19a95bb1d89370e0b4842d01fa00fc157886102a6051c7a38e6f08d249d48ce8edd04aa3b1478e82852c4d338e216803f02120abc421825919c6049c0a981471e8e39bc234919c99c717ec2fa93ff15973b1419a8f1c8e973aa474694c1034638c2216c0391b9a3b740268de31b863bdc11c8ce31d52053c21682ab056238c4afe8de719c6373476e8dc31dee08e4026874b0072383c6e28aca9bcf370c77b8dcd1dba00e40268de30472338c754814f085a0ac471882ab275910b67a2842d0e964ea2216c42d1e99338e6e18ef7055e378c99f86a90d32379c6718e0e9bcf02d46e2c5f50bf609f414394b51d89370e15788611b9a3b746f1933f1b8a38c46e18e0f012a02bc13e83391bce3b126e1c5fb0bea4ffc76282af10863c7419a86a90d32125c0c581911d1a3aa40848dc29b8b0abc6f1884300a237b47628dc51d52053c6f5803f013a4b540828f1d1be30cd40934deb9b9a3b7415788611bc637b46f58ec49bdb014412c82af267e17d42fd80432b7608449ff832304fa383ca71961b028e3a345ed8e6e9b8b0abc4308dcd1dba3b146e28deb9c1e379e78e828b2c4d378e7a280e901da383c6e28ea88e9711143a54dcd86b63cdc1af8e6f049e4ba435086ab1bc63732157c6a10d560abc127835f06b6378c9748e6f1e6e373616b81ab036e3aa43d78e8c979b0fd4754486b820e051c09c484f887a3d0a3ddc25d0f7e2d7a3a5c5f50bee3d1422a90011e8e1efcb3f442d8bea17dc37c86fb1e961eec33b42af9dba21ac216835d0e963d2c11e82af043a077c762838b2b750abe79b8f4d055e0fdc77b474b9e6e1d143508f4d1dba1d4435585f50bee1eec932967f2c4a3d14230846d1dee0b4c7a185151e8e0abc28084a9179910b676e804d10d6213c01c87450ea61d2c2fb873d1cde0de40a38107027213fc1f48ef70472379c04480db1b9a4e2c4138e311e860ac421694a09bcf379c1f58e3103523aa26e6c7450ea61d2c2fb873d0112036c07b938b1b9a209a6f3c3eb1d5206849ca8e8c9bc709641ad92e906be0b1c79b8e6f038238c26ebc04d047a209a6eac3fb1e99373e00680ae9b9b3d142248f428397072c7a14dc98ea61cf41a894b8897f111425f90009b8b1aa434c8ce29b87053c0934dc18516523a6c9cd931e2d36f606f80eb1c5136c61288b5e9b43190c320843299d733ac0d081a31c3d36660fb8b5c9b0f1a84355805100aa0b6a6bcc6ff259e174a692c7450e7a1f0c3e281671455344e36b92d09a1f59247534d098d421a6439081012a652f9e3a285f50bee1cf45f387c299d7398c0da8e22998f01042fd85f90142044401941e184ca22b2055c7530bea17ec39e81e1069e0d449ff80aa964f2c9c66a97eb18f92ffe3a981e10e7a2ffa65ed64f1cb932de6558f4e994f329c7554cad995a116422b8f5a995b52747b34cab9ebe18847704ca79d3a18847594c0b98163dc2429c6bd0ec6214c9f54c9f8bee17e421e44e78a0a139a644cf430bfe3b1a605cee90c423d5a5f1d5d31c892e862ff8eca96db3dc47a685ff1da12cee59b8eb2962333ac77e4af99bca322463c43ad8d561d4c65540b7875a02dc39e9216959f5194a22955a904b11b425f467d84ba2d7a25fc25b09e10dfe354869925e10ce62fa85fb193d051674f82851d4902de05b814504ba0eb437c86a10d5617d434c85f7072e0e2c33e8b5f104a56ec044846108da583459d946906722c9c7608f211e4a3c7c0278acf06fe1c8466383f51db23a9411b84bf0956035c7164acfab763b0459d85f510320fe4752960f1b8a319c0fb8b9c867302dc1c58c7d2b760eb435585f5167651a419c4145816e051457c8b1107162b3c7964b11816e05143558b1107163cb4a348b26962302dc1d686ab0d320e2c17e95bb05412be605b8145075a1aac3a985f51e5a2be4add8ecf1622061c9718b3b164e32b463e4b27964e4d8259dc6ab0d324ad2593c3c9078e30a2588c145016e56ec7678f2d0d561a6470b82a705162ec45a7946926bd2be61c580b6959f56eca458c7c904b17d42fb825d08ce))) (q (ReplayFast.packedGroup 6 0x3a7c4278e9d03be57f41558bb7024e2104434821f11812ede1fb95b8939b3a6c4278e9d03be041404e80f11c8a546c75288411be123a675982d71d36090c01d8ead08ae23a498388db1056230c24a92db1d62391422b85f50bee3abc2e284ed098258b429e48e98bea013c460c9f11d55117e96d8eae86ff3a8c75987450e7a14843d187c706fd0b5e75982d71d46092438b8ead08ae1d142fa85fb0e7a4b6c75787c702b21e8c1bf93ff0672380413e89f101d23aac027896486ff1a8434c8c910e3e10ca16bceb30e2e3ab42fa85fb04aa56ecb0182110646391496d8eaf02a60b5c24a803904fa115c35586991c020a9407494e31bae117c74e42d78d524f72062ceb5001a4b6c0068c8d018a0b5a16dc5f718ee582a16bc1d90d321a8438d937d1ee2331c5e640c58e2e0032007c00d001e0b6c0ec800d2ba2118c2fb927f0bf217d4b5f837f011e4b6c06282d71eae12ac7b042d785661d1435086990e7a0fe43e3860d0d421aac2fa85f70bf60fec1f98c1305ae084cb08960b1b4231c46398bb718be12d436e84bd8d6e52f21bfcf5f09563d5216dc5f724fe3aac25588c0801f00342fb800f05b649fc75542db801a1c5c0068c8d1b860b6c0c181bd1d1d0b6e6e18f5505b6115c071837e85b717dc93f8f4e801f003425e88c10e2e003c159c18d031e23a2007cc8d0e2e10a435080c50d5617dc6e58f39001e0acc65b8ee105b60ad45ea42b386be0704739400f9e72395c01c8f5f089a1a8406280490d5617d4788824902a2273477d82d72c2e0acc00793a90c822f4a4e6cf111cae3d7c02287450ea617d42fb873d1b923b241a98333185e30b44e68cab0c86093461987c708ca4cf26e5c3f31ec137160a3954e99eb1d142fa85f70e7a178426385dd0cee4ed43e2457b8bea17dc2bd48c19d5a1c5e23195d08af71c5c98844bd801a11242bd88c11d62323425992db1d6a3acc75780e3009212547008037012a02c441a883b2992232475184bd07ee3242646c5f50bf25afa460c57b1182003261acf650a0a39da5b0c3c70fcd2306259844901c623041bfc75311d2061435592e30b06063c96d85f50bf617e41bf95d12d7e023c6468211186a390c6fd8e4f1c8e0a2c5b0817116a1323635587530e7a559c91683f506a130d601c80490bea17ec1088c351d12382c7928f2d1d82026c058815304863dda61ac73d0ea60d5435592e3183e584419a8e8103760fac76148c18d521aac3a985f50bf61cf40c1819119d206349718f271cb64f74a5b85f50bf6085461a8ecc8af71aa4259844901c6012400686990ade15ec46088e90306063472195e727ba31fcae84c35866a307e60f8c35078e2cfa63fc0450bea17ec2fc807b011e119c232803304223a5c74981051d02054c27682431059230673f88c10ade12cc474c6a90d321272460c3250386398a2bdc5bb0ade1d44354816f0ad612cc22480e30d561d4c34c873d0976230447481bb1b8a4b8c3f8857b191a32042ba8c7e991b05c41e38cf5295e2d822bdc57b02e232326e2cea51e360fcc7994dc38bee49fa6b6c4ed2bd935769a68d6c9aa31d8c35e8d50998f3d842df8f68995332a428085031ce132a67a885071ce910860ae9470864b014c08b832485cf12b42588f4e801b0034754842105cd00360ec800c99431d143a8805300ae146a5c2c6a90d322e1264fd4ad1b9635742b88dac97ff1a6439e87f0979b21fc1f14b85831a127a565c0512871228e234961890ff17d42fb95e88e97043c96a41cb8e2619da006c6a90d32072c24f81cb1e921084746855d0d521d442b2800d1ca61aac3a986990e7a06347548f1d25c61fc42de8a951952366c1e283a9078e314479b8f4d170a0fb45ff4421801a394c1e58e31030206c475443cb80a2331a174c5f70bf210820e5c00d1ca6072c0c78ea88397072c173c1a71d190abe29b8cc50a75072e00681891ca5003600682af1e1a048c12282411dee3724762400d801a0abc7868151039639bc083874b024e378c083804b1e8a0abc7868151007217dc2fc8841108e2134983844508923d0c21f84ff0271072e0068f45055e3c340a8803900a6072c173884710fe0f2c7188049104e21841748ec5066659bc0938e8d020a00440fc83251b86383a192c5fb0bf200fc19242e9801a3d1443f81cb055e0f2c71881230ea61cf41a882af0246372477b80491e1a054401c85f50bf60d5caea82151dba3d2c13e82e887970b9c4238053055e3c340a888a31d8a010c5ed8e8d02120f2c09348a385ce211c4518ef7001a3d1443f81cb00a60abc786815100720cccb3781271d1a00140088bdb104e00fc4308e0f050e07e2451c2af1e1a048c6e48ec52cde3a34650941290ff03bc0768ef71baa3aa2173c00d1bc60b9a427c24d08bf0b1c97442e7801a3d140e582af1e1a054401c87450d421a6439e9307009e01340248f431dba38c4173808f08be11849748f471e961f1c16387a31dee1c7c37d843285cf00e40068f4503960abc7868151260e013c64f8f428397111422a844903963d1a006c2af001a3a340848f0d0e960b9ca914839850e1f2e04b80e7015d1d2e15783cb1e1900360068ea90d521a643a58185093d1d2e00681831d51003600680df179900361578f0d05ce00341e5c3311e390b9e2fa85f7046a09241228f4b1dee1c5c235867a801b) (q (ReplayFast.packedGroup 6 0x125470a8e131c121e8c2e588c081571d1435587530bea1a642fb85fb046a0a341238249048608f47768ebf1dae084c1088dc900aa213c055964a851b08d42fa85fb1e2e091411d82411e023b9c7678055109e084c6e48c2b01570624055400b90fe003c474800d05ce121c656800b001e039401b800d0bea27c41468f54801700341738487001621fc00780e5006e23a46568dc3051a3c3a005c87f001e039401b87450e7a1f1c474800d05ce17d400588c31cb227c47a894fb106a0f2a4c3ce5703123a42461c7a3118316241f1400b90fe003c05687450e7a1f1c474800d05ce121c6568dc300161e8c2b383e280173d44124800f01ca00dc006804f29f620d401b8827108617d42fd95d1011e02c44b2800b04fa049c1088d6290ff003c00682e7090e57da41ccdc300191d2e2fa85f709e2192c33d43cb81620e1404b8e3707963a4a38bc6a10d5617dc2fd824f046649d41ad8103279d1a3670196031c1114de2fa85f70c9e1924570452b80a61d2a22fc4550976236429b42e7801a17d42fc96bf001a1c5c173445b81d60394703441f834237fa1bfc50511b90b9e007800d1eba32b44f489870d1a218c20f82e71c6e389422f88c285cf003c00680450d3217ec2fc82e702ae588c0a48e75021e014caf3803285cf107c00781c905ce17b400689e9130e1a34431837f195a20e422d8243048e0fdc75e445b801a27a44c3845b0092003c7ae935688b700ec29588c1030e3a0220fc00f0d1a0dfc71d81a9035e39e41ae8f3e85cf003c3468863001a27a44c38cad1eba107c1738e3b1ece3b3c780804902ae00ec11f935685cf1a8434c841f0e3e00344f489870d1a003c4318cad1eba17d42fb887f1576574422d8b49176e371c6df8ac50c8e2f0c5e982e71c652f4e255842f1a0238da5e1cf4f1eb610bc6804bb790c62edc7ad8ec91187055c01d88c2976f1bec71484ab1df12d262fa85f71a0634143208d06883f0dfc0078f5d0d421a641fb841e963b013c0268ede961b30d47a9468d8d521a64a60849c883f4df4346871b10fe3dc21bfc00d13d2261c1bf841e93d3023cae849878d5217d42fd93dd0421107e007886311d232b47ae800d083e38ec7158e25049200ec9ab845f809e370c719441f883e003c43188e9195a20e422f898713d23a041978e8893d332b400788e910c6107c7ae8839130e117c02481871b262304c08498780923c5c7438ebf0486061c01d8827278a3822474c1570b9b0554789445f883e003c4318cad0d521a6441c85cd08bd230e1219356918300ec01b8e029073068c0074633846a4ba475c445f80923a5c743845f1d02092401d9298883f003c4318cad1eba003435485f50d3217ecb1193dd2bce57444f8807b011e084420f8049034658443198e9518fe390a319c7530e7a0d4c34c800d2bce011496a81050d524f74007886322f21fc4b4586331071107e3a9873d06a61d143e38e3b1c6e38e47158e1d1c4a13b420f486381da58ea41cce1d1caa393c72b84ab183d14ae01c803b1c8d0dfe00695d129822f0a10fcd450c86350a062c3e3021630f2050cf672c9a3d52007c00d018a02841bf800f043e14ac0c686990d522c74ae8452ba5b6014402287450d421aa43a985f50d3217ec39e95d1011e118c9ee95e704224b541aa810507f60fe438f87c72c220b6c78b8f011cba0914a91445f9d263a5c3d18e86843f0284062800d090e4b6c2b7837f0e8a1a842fa86990bf61cf40c8818f2ba2023c1fd83f918261c7c3e382132c220acc16d8f011c2e3c5c7968ecf0512087c72e42db8bee582c16d8da10c9e31c2159c73d26b5003e1bf80a1018a003c00682b308be4b6c2438e371c3a38ec3a286a10ea61a6439e83fb07f238b41a8871f1c561f1c19895ea88bf38e41598e1d0e8a1d4422f85e10bbe38d46e18e370a2a35b4719445f856638ec22f8e391c3a1aac2fa86990bf61cf41fd83f9182638b43f88e29245a38ac10a83311c4a0a145a68b450ae62d1a22fc0450d3217dc2fd85f90e7a4c2ca6e817d1c5a1fc402a80571c4e38cc31083f9182627a458642b38e2e0aca1bfcc8d00190b5e38984d081430314007800d0bea17e471196bf0141087e35587530bea1a6439e81ed06660d4c1518b4d1aa22d22050c7171d660b5c74d8243007601440228ead08ae028496d8eaf043e3a7c648837f01de117c43195111cc6043c96a809d0a560d7c74e948f064656aa22fc0ef079639fc96d8eaf106a230c41c845f1d6120e624a88391c01117e2e284c0843f02847568051008a17ec2fc821f01d2380404e8033021e0fdc615421f85ae3a6c4278e9d03be03d405092db1d5e0f2c7598ead08ae090c01d8051008a17ec2fc821f1c020274019810f1cc60534a93421f9d3a013473f8eb31d5a115c74d82430076025c10f94c3104d087e96d8eaf02b20fdc75140a19d663ab422b8e45043e3804074845f014205440a98ea3300e3aba050c2d71d36213c74e81df009a3acc121803b104e4cfc05096a51cfd02864278e9d01ea0284a93445f9d5a087c70080e91c8a3acc22b82d71d36090c01d8051008a1a84355869919221c7c29582a3130e117c5ed8e63028e259222fc9871c02391473f961b106a117c415421f9c8a087c22fc15308bd087e02885f90bf6011404e8033020a39147568eb305ae3a6c2fa88e901de) (ReplayFast.packedGroup 6 0x18bc46088e903221cf42fd85f527fe499c00580e305d214d41548f671cb23b2c7928f650bfe0cd4aed42e9836a3a42154c5fb0ace17d49ff800b0d1a0ba429a88571cb6391caf98e5d09d60aa242bc00b082617d427788571eaa3c7c7638c892c25215e083885691d3106c464cceb1cfd23062fd85f527fe002c209873d08361d4c0c18eaf1c8a3a6c7118ea506aa13bc431c33501c630fc7568535167518be2fd85670bea4ffc20d806500ce1d443a988bd0242060c4e64429883610a474f8eaf1c8a03bc0838ead0af6215c75544298ace1aa43a887530322060c674856b024222f4214862f1c6e1414431462f89fe038c0708efb1dfa0ba42828ef8885301a4214886301c6038477d868d0c5d218e7148e3310c6585a214c75100d21d14214851b0c5e038470e810710ae38da45ec03f0bf617e4565485780ca5ac4005462f8016104c77e8e4b16223bfc083926f1a6615cc69445678836019400584130ace039c42b88c10d1a0ba43178ef91d3e39a422d818f1c962c44083951c8c5f30ac2b380dd083618bc42783f51c4518be61588c10a6a215c34682e9083601940348067001623241fa8eaf1d3a329c75584070a0a10d431788bd00225992464cc2b08360fd4731468d8e8a1d44346851a9183159c07380e908363ab477d83fb1ec1215e2b380e910ae3d84074841b1d5a039c1fd8efa90af23042b380e701ba036c23488c902d623a4714805109a2215c4c3801701a9261e35086991456205438e48e991920fd461548c988d223042b380e70836036c74f84d10e323ad2460c41b1162002c20986a90d32127c2eb85d51d6922c6005841311271aa434c849a90c70ba4346c45d2bb9159e6fe80db0372070c6ff93951bf1116e0058413083f1aa434c849e8837039406f841b2c1237e422d8dfd29da107a22dc0e50836116cb0485351c2e037c6fc884f1c0a15ec70886210d1a01445ed85668d1b002c2fa85f700862b7c2ff8e028acf039420d8dff0836039422d80df1bf258242b381a51c19159e16593908837116c07680db0836218c04e868d1d22159c0d28f388d1b002c20986a90d32321220dc5fb08b6037c2fb94c10836248c717868d064a0694710468d9c5e06ac70f441b81be530420d857b1c66002c22d85351c7617ec2fa93ff1c4a17fc71386210d1a0fdc71e468d9c6e38ec3a285f50bee1cf43e38e2b0f46377220dc0df298215ec719800b08b614d471d85fb0bea4ffc71285ff007e036c2fb8469083620e4713862115c21a3220dc4690016037ca60857b1c66101c22d85351c7617ec2fa93ff1c4a00fc06d805302c202441268e270c42224c458841a9127077c033966490730154346d325185515ee2fb85f920c1159e16580d28a6b11ac2bd4431880e10c222dc45b298236f223ac235048e090c23a41cb8bea17dc0e542e7a67e210c44980b0851b5204b5241e388924c1a055c44d260d003e16595fc801b04b4421968a8017003496d800d191a17d42fb85fb00160a3411a800f1ece1a34123823d04223bf477193ff109e0d6c5328232801f00341738495001d01ae2fa85fb2bf64ffc75c400f851a02ac11e8535001600341738487001e078c77085cb00d5078e007828d0156090c0058235048e11d400682e7090e07241af81e307ee573a23ac6ab0bea1a642fd84751d79078e2fb85fb04660d6c007800d03c63b0c0d58e6483c717d42fd82112c82078c2b38bcc80d701acafd8e6703423a0c0d481ab1c4e21fc76d406b80d6019c11a85f50bf60d7c7248e051d7256ec108832304fa2302055c535051a01ac0338235001600341738487001e17d42fd96011cba20e4add8211064609f40558e171183538cb45487f81ea338a41cc00f1d720d6c1af8f3f035639e229ac28d00160b9c00796031d7206241af85352c063ae41af82431cca0684740468d9ece090c765428d801600341738487195a003c1468f5b1ece03b43468839092a38540c48e932d4a20ec46484c10df63da41fb8efc90730a3441c8f510d1a003c00682e7090e3d6c0768f672c46396401c94fb13d11a3600685f513e2002c1bd80ab0d1a0a3470a800f001a0b9c2438f5b01da32b446195d110fe3a4c0d096a51cea20d44159623071656aa43fc00d05ce121c656828d01563854005837b0d1a230c0078f5b01da17d42fd808f0312588c413933f016a09f41088ecb0516583a146c87f001a0b9c243800f11820b9c0068487195a002c146883911d2230c007815706f62c745a4868d1576209c038933f11925a944c38e5503123a3a4c3c487176e261c0c484c10df63a641fb8e84976f395c72184c109561bec70e93971c952aee461800f02ae0dec346807111922aea5a4c49500192c76173800d090e32b400588391186003c0ab8039105627a642d89e8957700342438e1309821bec70c83f71c0d27a60e7800e91d3230c007815706f6003424380452ba201ec24a96090d1a209c038933f119212ec7a78e132d4a3a44058838524c638d42828bdb1ce51a3601c803b006e1a346fd48c3963a0d7caf048c1892a5822146c00d0bee49fc007800d05ce121c7af80ed02ae32b47aa804f0156385c01b8827267e574404480b1070a024c06a8e3a8157003424a82e68017003417380ab00160a3424a8e1687970424416428d801a0b9c055800b0e8a1cf43e3800f090e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7dc9208327858a00d44e086cb13561adc37c876b0be21f3c0208043008a020404189bb0d021dfc327954b0c06419c8b588f509d20c9a01ac2c507ca1a3401a409980860114ba34035806a16d42d68a1e806b1bb401a881d2d461ae436c82e10fba02643d6856f27d2251c4878701096601fc03e803f008a0204041847b0afa126c36685a12659207604c87ad0b5a275c2be85a113b51eb63d694688ddb02643bb897701321ddc2d689792d5e16844be40998fba00d435c86ed103a1a34474809912dd23a601a87dd0db21b5435c803f0086011414f971f05ba127c24d856f096644349f4481d858a2074346899491935d5c24d481d858a00d44cb850f128e243c37689670daa1ae436c803f00860114b8e82dd067e1c02376c0350d721b64162881d132e0f1c13283d30dd920763ee80350d721b6402180451b2a0b8434689c7176e5a8c4a38a03121e1b34b6886188fbb1d643b2876311d2295a3bbc03f008609bcad043e58b6a266a186c3d1061907be2b788c881334cec9b34035806a0264346877712ea07bc162803f008626841e8892513fd07be36382c503de1af44e889a114ae322452e92ed12a2226451988b713fd07be4e8803f00861d9c3ee81ef12a220843ef856f2e3e0f923eec2c50f0a268450a8a5d2d3616a42fb86eb13fe4b245264777806a2982186c2670eed026601a830d0131197e1e386ec861b02f416289a111d2295c3b18c731b2a27fa04cc099006a0c3220ad2190d210c3616289d1246e24fc90c8a6318fe268204cc03518ee298201ac7dd006a01cc18680990efe1052239c6c31911105651c85a917862a8a186c95110421a343b2803f00860114363830d26da51a449586b10f5a126c2b784c7286a2a5c2ce8970861b503ca588c8483df0b140f74099858a02640f7d5bd258a1b944cd4099858a1a441e985ad132e30044d4403588e624fc9289219128a221c4a388731e0a0b144da86e712c21d943e780350036020434689eb1466281c45b89850d82098c1e48c3f0be207dca32923126ca245414a8d15048e105c20a8099191a1e7449082330c3e197c484890d00e2049419e81ef061a2072646c2c5191a26d261fc2c5136a11cc49f9219187e32362198c7f8efe1a42519c3d128c511ce3b28473130a31fc54f85a9146511ce16289b50086365491b8a0708e627aa644c043008a5f82642c56f228e2a5a63fc0452f9131de3ee807298e702f49264073902a01ca638c041007e07642bf819e987f2b9461ac77111d101ce3638072985f02f49ed4c2d931a1b2c4bf4c138db21bfa4eac043008a27525edd429140a48c25eac3d9080518560228af30c2a2c525e9c04b1b8925de4bb85af12e12f0e01f804508f6160cb2b4bb7a46e1f841e389c696f32bcc3278b149693012c9ce4b1d83ee5ff2588c59d14712b2e3248ade859b1d6c19a833305992aee840833523612a362f8934494cb06e47e74a23a2020cd488b4a1ba1c6520c85949e9a25e5cec82b49d58ee24ff24e6c28b12d5261e50186cb141d23ee3c0864925790b16040807f00fa020c16248e98d9a5e02464c1d9033d078636081e0918317c4973886f26c9215e02180450d9a215a45ed465078623ea42bd7810c321dc433f42c590ae0b140489719117a5abc46085b50b622a32460ca450b66286a111c79b017a0c4411148bdae3222f42da85a1144522f6522859f15ad215eb8c82c50122215c2d688638b562912365c7750d95215eb8c8ab10b6a287a427c3d306120f14ab1468d817a0c44bd542c5ae321a345249719058a1a3634688398b6616d450e468d80ae014c3cd851f09b618be2d685b514410b1602b80530b5616c455a8a910f364aaa02dd6c3058a18c4018823280b303d4b44401584a21184318867a800b01640048007000a000c02d8335002a53622b5d52d299659ba2b3c6fb08ae4ea2214c24d07de0dba1c3c2451a91038e199908c80cb106c00587510ea617d42fd873d0ace01947318191031a060c73b8e41024239b427988bd1c3e03840718e691cf24ffc73292670bfe584a071c06501c6038473985351cd10ba63d1838685533bfc0708e3880cb159c00584130d521a640328193092e106c2b38065031a0aa40c388c90bf617d49ff800b0826063429a8b3b0ea6061c35592e31d4a1a6439e81930fe217dc42788bd0af6329c0988c8718d20f146ef42a98ace01940c3841b031a1d4c35592e30ea21aa40c9856b0d321cf43f88eb1001617d42fd8e9f01c203bc7118ead117a04c415484eb1d5e358434c873d0fe23ac435582a11d360514a9885db1d690aa675286ab0d320aa41508e9b028a2d045bc83c516a50aa63a287530bea580c1ab837480cb159c20d800b00ca060c0c58e451d6213cc1548e9f01c2530471142a988363a9472285670016104c3a985f50bf61cf49ff862f1d360d544318e2280cb159c20d87510ea6048445e88c90ea21d4c09082a90ace00fc03280db0d5217d42fd873d032233a42b5842901c6038417485dd08d21a349ff85351072499c42b81b51d29215e00584130bee327c31392d500ae32f402b800b020e13cca8e89d51e3e0cd4763468d836a3a12214c8bd03723882154c567007e002c3a887530bea17ec2fc873d08524ffc31788c1024223a493382a91c6e38747168e2509de0cd44ea80bb00650aa63a985670852) (ReplayFast.packedGroup 6 0xb1403e8043010209f417081f7060a454a15bc64f0c862bfa01ac32b056e15f401a86d30fde2c441f142b7865600d415b924113150ade19383e50d1a0ca419f832b006a0adc17081f708662034474433f93d60b844b5432987ca0cac346803500fa0b140408305007e010c19489ef12d620348aa87591f410ca603e83e5058a02041828035065601040218329131620348aa9077066a4692194c32707ca0cac3468035056e01f41628081060a010402181f722aa41748a78331229a0fb43d642b780fa0b1404083050d96010c572897f15d62784170880d22aa10548d2403586560adc01a86d31f1900d601a82b701020f9419382c500fa010c18283d70f5a0adc19583270dce1a343bf808107ca020c365879d0d0200d403e82c5060a0ca419f89e10ec225fc0208045082a41bc77784e923311056020803f05160cd47bf433f807e010c3ae86b70c9e454cab58f9f23460cbc4e6432980fa0f941628081060a0cac34686cb064e010c57289eb130a0f5c0fb87ac806b0cac15b808107ca020c365879d0d021a34193803f0086011416e971d006a2b944f5898507ae07dc1ea889705123e4a01ac32b05ba5c7415b808107ca020c365879d0d021a34193803505c230b44b583d707aa193c3ae877f00860114b5d8897065e459a15bc08107ca020c19586cb0f3a1a043bf868d064e00d40208043067e0adc16e82e12e3a30b44b7896b0eba193c1e8832929560cbc1989066867f1dfc19586cb07ca0c9c020803f15ca281c4f585f10eba0f4418495bd12a2226492f8a6102de253c0ce8585153d0ade04083e501060cac365879d0d021a3419386e7006a0cfc369962104c21a9c20a898707a250ac4aa895310f623e43f782b714ae2ae410c88fb15be1e6431b441581020f94041832b0d961e74340877f064e1b9c020875d0d6e193ca9e86ff2ad60f4448f89c711da038c301433f87ca0c9c01a82c500fa0204182833f185a353c4b7433f81020f94041832b0d961e743408327006a0cfc4c389e107a235d219fc0430c9e54f48a983d103ee271a195c68d006a27cc30a841507ca2c5419386e70fe61f3c162807d0082010c040847316421dfc3b0833f131a0c1413186bb1d76455482e881b229e161c195891f123a31c449489130abe2aaa19fc03508e62c8430a83e5162a0c9c373803f008601143ee890928562bcc4aa86cf121e186431f833f0e0511ce20a804100861294376847320d11296193807d07ca0b14040861d060a1f7401a8b1513aa2bcc35b86150dce22dc50782670e5a1fd448d8701094a28fa3eec03511811bb61988473072e1f7230ec615082a0104021905d229e0cc41cb914c8c2b00d41f28b150c2a0c9a20ac03507ca2c5419384150c2b0b7430a44158c3a00d4020804326b200d4193890d131a105413386ec882b00d41f28b150c3a24344c689d515e61adc20a8041008a249448d8c130bfe425419a91d4924b105419386e7006a0e5c45b8a0f07a21fd419787dc921b187401a81f7186a2bca30ec415006a00fc590861d1f425c744c687598516469230ec03507ca2c5419382c500fa0204182861d12122bca30ec07d07ca0b1404083050efe00d458a83270086011436792930c3a18644f987590c7e22dc4864415806a0f9458a8327058a01f40208043008a020420a82dd060a0fdc1a689f308e62c843bf876112122bcc36786192c4218fc137890d941e0f44194832f2955242601a953d11830f44376c8b7141d105601a83e5162a0c9c20a861585c2185220ac035064e11cc590877f0b0e105448d45878dda00d41f28b15064e1b9c37f858716f11bb601a83e5162a1aec30ad71d1319161e37f863f013111ce01a88170b0d0f9646080350dda1a344f983e50df2010c2398615102a3b4a239c8c1006a1bb423983e500fe00fc0418b2112120a1c7d5881914ce155c6628fa8921300d446083270dda1a344f98b210efe0ca4507804307ae0f548af46ed806a230423983e5064e0a1414486ed006a00fc02183c3141e0f5c1ea8f92918311cc1f2803f101e230448482871f5524261f28473101e23a6460804322c5230601f8043271911ce9d28472903b0cbc19890688fbb0104021915d066a420a239c03508e61bb634689f288e700d423981d90b0f16845694473806a0f9423983c3141e010401f819502fa16b45554473864e1be401a82c50036010c02280810d1a161c4f986ed0c2a2bcc59086c308e618643bf87610c3a08cc31f87390e820ca450783d706e20dec3d3841512610ca618483288ddb00d42c3868d13e60c9c1f282630dce1f3c35f81f70dda23023d6c3d522a11bb6237803f008601148b1914f0e321c3c24d45878d1a0f9403f80410086011404186cb101e561c90b8f3122c6423c8ea875909d207dc4e884ef23ba161c2ab44e98f9e27845758a5706660cb43bf84ef09d2529a1f2c03f008624ac376898b0efe00d461685f1064e0f94bc3896b0d8a1f3c40794a90ade4f64348895312ea25e426b93ef2eba33121f2c03f00860f92376c035007e010cac383e592562632193c68d006a0b144e08327274a26d2193c2c513420b144ca82c5006a270436589ab0d6e1b6437c876b008200fc021808101060f944b3829f05ba15f44dd8681064e1dfc327956b01c70cbc071457d8ede2034a3543e5858a00d44e086cb1356)) (q (ReplayFast.packedGroup 6 0x25ae00b96b292cf005c9a44961802e46724a7c01729e10c5e00b83169263005c992492f802e40121dfc017077d02a600b80a89257005cac84929802e4e12492c017276d248e00b93089227005c7ac490d802e4cf2484c0172645240e00b92dc91f7005c96a48f3802e49aa474c0171ec500ce00b80328123005c04848c98b5e0b621bfc14d06fd1bc637a86f104651a3e9c9868e9183005c2349316917b4cac0e081af2179078e02781e285cf0394173401d86120072312c7cd0c4922b63ad88f282ef16dc0bb489b8fa22dca44bc76727d904de96d81368e9711ac3a5486784ca22f2431c6c116c1215e2358cf484ff08dc13f465587861952376c75d0dd91b160a386c4907f0424b144431888e10c202cc2c700b100161458004839b08dc0e642b98f2a0ae21a5c3e1069520c636c8aa489bf0c7426f438f817a0e3a406c0bd28111fce05e90ea8fbb02f4aa04355817a0d521a8c0bd06a11dee05e877a8f9f02f49de47b18f0255a23d6c6cd255d1eae36397f08f531d84b9547778f325b523b7c0bd24cd19563b586548eb31d9c49747298d3a5eda381c7d116f91bbe3bf94aa8ddb1dfcb5d46e9807a4f22365c01708da096c99e46c5820e049a0f1c0ed03c51a36346912b038e3ffa346c1b30362409a340c82111320c24a9d8689075d046e1bc837102365b4a335c76f0fe118de86d90410352450a30ec61d0ae615c4534461d949e15dc55645ef8bde2b6c2cf8a488c2b13cc08381472a3917be2d085ee8ad311ec0be85688bdf16d4512458782ae05543d4457d80ae014c26d92948ad715c4537455f86c61d5a27ec1df0ad50d4e05e835289eb0a243e544e9802e495226ed37f01ae035426880a30dde467a26cc0172d3d107620384470839129612a83452b1a53e21b6c44f007a03b40aa8826868300dc06e881e826f059c23285570a9e1edc3d887bf026e0d04a7c84dd06d91286415847d906a0e121a7c5dd29fd0cfe04480870cfd0cb61b7945506e50cae3ad87651a790c9e3ad876725e902ce14580b2859b1aec13182e1051d0b166ab81f70ed61afc184826507860b14a32889b26d623d447f815124a221d41da8d15052a0a34a6842c5858a355c35f827d1ad60e9c53685ef0786099418481f70ed61afc4a38945127e3c14439888724a248c41478d1519e20cf41da8453048a05441e542c58c7e0f0c6ab81f7064609f41628acd1abe1b14375880f0e3a0c0410b9162858b18fc406876f266d0ade05e834e81c713f439484f481070a7c15281e704250206409866a80ff005c92e93dc80fb005c048932504b61f0a039c017020602a499287c2808b1b0c336950c80870dcc49183748083005c02989a4807f1d942ba92a92dd500d6015847d2bce571c24f40178d1a005a00dc6970d4e0a9a00cc0cd2085005e01a832b01c60b1402080430942006401f92cb00e6006c03e8017138226bc35c857d13761e0484e82cd22e9006e02180450c365aa430c401780e6006c04082c5094200d401f92cb0466033400b4073894200d401f92cb00e6006c0228081010619ec33f807f067e1a5cbb240cda3e60ad48c6407d894200d401f92cb003201cc193857d160a19045754017858a005c03e80d30656010402190091f920cd4810403f87be00d200ec7670abd006601a83df00e600642748ae5006a12849f082b7287610ca00cc07301c62c542748ae50d7a17c400d80170032007443382c5136a128401a8081010612942db88e3087a19ec57f857d086600fc54080cb8f2644fa01fc78106561d9c3e6801700fa0b140698041007e010ca63842f1206241c7db9097206645b44108939065a0cd406680cb06661eac41887e709b220fa2bec03509420ca2252c07309d22b9400d80170032007443382c5136a1ba403e808309a212922afc3c5273113a603984a1006a020404193e110ad1296022803f00e612642b780e3162a1f3416289b506565ff40fb89850eee1b54503849b078a099c2378624894301f40418073006a202c2688045007e128420ac3df0cf101fe02180450102020c4ea86cf0cfe186201ac32b00e6038c01a807d01062cb458c8a450ece01fc56b84d1096a038c01a8b2d0d720b144e186dd007e010c02284990ade4fa44a3890f0e020b7417089910daa23220f7c6b1093501fe01a80731632038c59686b9058a270c36e803f008a07bc4a3890f14d601fc2b7857515625f2424c92c31321026617096b880ff162401a807316320cac20a8099164a01fc03e8043008a02040418c352652205c8fb85ff22e5026601a863f0c9e026457b441581c600d45968767058a270c36e841525a107be01a807316320cac020803f03de038c01a8b2d08e71d9c9f4441585ba0b84b8e899087cb1ae4be6433f8f125602195c03513ee0cac40589db0b3e272a195c32b006a44fc4fb432b806a1e544fb43298f1244fa039c0e300e600d419497c116490ca601a83292f8227da194d7c1065200fc021892b006a26440718b2d07921d845098309006a0b144e1826301c62cb43608a6b0656038c01a8b2d0aee15d456b8c7115610cae1e788ac865300d460088631561038e9c0880101c50c9e15b8aca81c71b2c01a8af727022034592875d101e2c6432786b7058a270c36e808101061a04020868d13ee0c9c4c8971d05ba0fdc37f891f11da180c0718aba864f) (q (ReplayFast.packedGroup 6 0x35740bb8d9c92af424419991b6926f0f5459a492d87aa2eca495c3cf177523fe49688ff17451c968af91ab0666421218ac3150421076e0ee81db1256266c2a485dd0e4924ae0ee81db1256266c2669592925b6034496880b172524b62cf8b64924b202c96f4913848a4d5a47fc5b516c90ab63c982ac876f466c1db48d387ae4bdc1c588d318810ede1db940d243e316c474d3811022165463348d3831220321dbd5bf24820edc2c692f927020fc469643b78b1a0edc90f940d17225a6447443b791a6503490f9699076e2dd247ec5911a2d23b6408878707c5234e469940d07ae493c40888e98b2a2dd2469c6bf2952487ca068db51b72193ca3288ed123e487ca0694a91b6a51dc27c8bf691a31afca5248cf968a0f1c61248cbaeb22c1a462c309151922ee233840b8816109a445c10919852226083962890eb00dc07393068d030f143404867aa165a9a39bc05503ca25ba371c6cf2a191b5e18882b68acf091c2b340cb9016032a34ac4550d170564b34467b8b1a125a302c20525d517ae12597528b0b0b8443344f985c25bfa261c0c32e3e4f721dfc037007a3ecc7d187a31f5d0e961ed92a6865327641e28a0085eb07540e8899a85231aec14842f39f123efc2828fb884eb5a6413a82f3102e0ca4578877105ea2cac3c48a3d268615042d88a8885eb0bccb4c827506522bc426182f4867703ec182432985e609d419d832915ea0e9453c85b1144d0ca640b87710652290c1cb878f0f8a15042d88a8a874b205c065433b85e609d42da8a2712ae1dc440b826f074a16cc50c878d26324dd43e089c9146218fc3b3833a874b15042d98a18874716242f4433b8ee21b7c40b87c50f820e8c1d2866f0122249419d83be898715043c688170ee24d0a1dfd2ed079a567c2f5433b8d7225544a8890f10421bf43ef84b32e4d0bce1798a85146e16acb578aa085e716c451b4275ad3209d4179833b155216ac51e433b86522cacb5782f58b662a22179c03d00721af43b189af11fa2344179833b05ea0efc290854109f2134c26a939b14e10efe35e8763135e23f4468858905ea23d446288172782205c2fe826f098616141df87c9262219ec12882570c0a26cc4d396af13461a2c4cc4605902e00dc01d80390f1e51e43e2874106ea56ac7be905b20ba57f41588fc48b0b17f403c867b072e1f22261c817098e17b40ee81db125600944ad84271a210efe1d283a3102e24944b885ec86771af43b189af0b1223fc4458875102e17f44cf833b14be0a444b9878f116e27f42c289cf017a50bca2893370a92081c33d433b92b2205c3d584c7102e07640608aef1226152c2a486750e490bd62ba83be85e7498413796bd05e6190458b82f50b5a2a7217ad6bd2d5e29fc2d78a3085e75af493086bd135e23b448f88f5102e00ec01e8853138215bc302895f162e0cec17982f5122623a219dd21925da0f3440b833b08060ffc26189248c0b498440b86d70dfa1bfc25982dd067650640ec898f17aa0f1c508433b918a486440b92ed126e0f3410c840307fe0b442f181dd07460144489427584de5a6458f86bd135e23d447688c5123e09d440c880b1b4210cc59197b1125a12a451b4275ad322c7c35e89af11da251447f888b10ea1d8c13a8989067627b42c288b71415161601d8039078a22ea19dd699163e1af44d788ff10ea23b44a28275131250644dc88b70676099c505433b84de5a6458f86bd135e23fc43a88ed128a09d44c487cd12c617f42f9803700761b8c34a846f018616244c890b90cee368403f82071f2909d6b4c8b1f006e00ec91b89ed04ea0a541e38a0b03b2517a13ac26504c6282ca1989b884df09d4584826f24362c3a137c275161209bc54d858529522bf401e893515ba48fc581954911ea48644ae89870e6e321a137c275161209bc52d85712d322afa137ca5b111227944c08add0ed617c413a8b090b1a1b441378c8706121f4401d803d0072135cba588cf1196234c782882f1116181419d879f0cd62c0a4c0c2752b7e2c22303c03b007a1dac303426f84ea2c248cd8275161226041378037007a00e4061858d2b7e3e0c7d896612975260613a8b09007a260444489e514b6135c3b6974b119e3c1491895bf15b9222613a919b16110efe26b974a877b0cf4444829484eb296c4da898104ea0f1c6438a2d12ba16ac1df8a9a84eb0ef44f289b513021b0451680370076525c4a38873052a09941318c87135a09d44dd43bd8eca26d44c086c1006e00ec01e8039079248dc4a3894510e623344438295067a09941318735190e26b427d8575077a05f454d49c18d7a4ce450289ae936b506451689b5137716ac54d49b5937626b451680cf27f24e444da880b0b3e2afa4dac037007a26d24ddca2d0b6a2c3a194c817065126d6816848b1ef526be01d803d0ec6181a148c03700760a423e5c0e704723ddc3e549abac4e0cd443288470d891c5e1989522802f005c38b49a9802e3492295c0170a55269600b8ac69343005c8bc43ad802e0eb24cdc017145504f600b813c8e4b005c3924997802e5d0a4cac0172475264600b9300931b005c8d6463d802e18f23eac0170fa9262e00b9572930f005c9e84985802e5cca4bfc017190511fe00b847e92fb005c9c44979802e3272271c01709c525de00b96cc92eb005c91e4971802e49724b7c0172d95) (ReplayFast.packedGroup 6 0x42aa4ebc8b5086927564eb89d5035a29e223fc48108fd2bce1708b5c93a327445794b21930a0dca58fc75b25a100d605d803482371d5408d4b199fe246ea4ebc16f13ad0a0e0a8828292bb16844ae41db902a076a27cc6bb09f12a8635c97de80b7096c02d4429872610a2497c45715411b8e23c91a68ce319c437146f184961bc2427c6dd2e4501ce2348072825700e409546cf8d9e24ba2b3c0ef0acd1f563b3884e8f2f20243ea44e38fb2138a31ec7970c792c5e8d481bf21dd2c568088fd3036e3f92588d109218206a48064b0f835a06c47ee4a05aca616845024ad5ae2e443a52ad10b02a2412a3f2c7e50eca2fea207c78d081e1f0c33888bb161d187630e8a5515aa15d454a4a4588d22912587c9f10a3d103e3c6873f243a147a121c40f04852c26815844d20510a36074828c8cbb115c32e4b07aa9a180a582d2c7259a304a169c6970d3e0b4a581c253042d2bfe845907f065e4192371c2090dc50c5635b86bb11fd085e18a821695bf2b7c87381b921792bf607b93ba95bf069c56f4ae595ca47ea57bc18714852bd61cf8404884f00bc2134abb957660324e8c1b1035a3f824a6c9d112992a165428ffc95e742f40e18ffe95e3404c0e391a895d7090411d914a946f16240cf41d795d628da070c0e103ad2bae0d6970c95cb12c481c4adf835a42a2534ca6921bd0f9e1f39126944f289c8a24a1b80164d5c50d84471e9d2b7606f80e51ef528f651e913a85ff33ac17f40e181d6038256bc6d505492a061cb83df15012b4e165924295034e4c540455580f601dc2aa4acda0ee427437d90988347068c8134a4394862b347f581a921512b360d181a11fc101f607a807c959706ac0d78fd6950b06c454241ef8d3e07ba449cac70326224a563c6990d52125a18ac351062a0d32090c7530ea2048255fc31706a12aee402880b0a3929c60478a708aa70224042855294e3022c2a94a6bad8e2a22378c1e50de129a60d68a70848729a4535914d0486464a55cc15525310a9e34c86ab054d2ac634c86ab05492ab634e941094eb1a5c53a4aab8d6e1d74aa3957495531b6468e462584ca0f1c3124a4fad06293a4abc95722cd2a9637c8c6b0c9e31a2551cbad078a2d6a550c453089a47d2511ca2320924134197904e953f0f141e48b50953b1ae4abc8a9a92b325640e3916f1fd92a6e3b385d2951b193c5d34a6994d629a2545c039007600dc7be4a8980565c4a542c1ad1fbd2786005829f1c0e3bc478089811d79276e0c389e113b52a063ca832c8243048447d4a7f8f2a605a531c04b14c529e60d88fcc94cf03b422b9356943700f40768a6693b7286c4ed8fe30382427a538c1a7214129b685a81c31fed29ae123823f048a103c8ad4a69881e29a24fec0a70065103e11a840f13f929a6120824922a5299e227935694cb0a1447f4a3184820ccc518483d866228c21a0c341107a50c2531c04d00923f42530c055049a0242511ca2306620ccc8814a5f94be43b40e090a094bf06ec0da90c4917b22f4813912b0352434252ec0e901ba40ea50cc2491431296e85381ab21f1295e014802d02fd28e60768a38949f0d1c0bf4a4d9f7659dc81d49af80a226ba4f0c9db13c206bc0d58fcc948b07542684579840e0e6c1a641d783ae3fbc06e8f8e8abb15742bc4a43a1ce3ffc0da90bc947f1e3c6174a3da07606a486b4a3981be40ea50fca1f20b128de7f781c32159075e07280df1ef1074e0e981d7012128ce35c875b1af128b687e8a2d22752846202816b142128c60a89681071128b60d090d6945714149374973850e25ca070c0e101ce3dd21bfc04b06fd289e86e81a92085287e82381a91f9502ae02780aa801b053c0064a1988b2587a001d33f000602ba1b6c84306d904b60a8952102590f2e3678771249500260a7967d0796211c00493028b1f26242c74a1580724dc2509c50514f928460ea8090941f0e4c0484a0b8d5a1a6c24d474f8b422c9a3a1c74f0e860dca503c5a10fb21f5c502c595179d219e227840710cd280e2d080b68abf56ac05e855e93ff02f41a1875693fb27f44ff8247047246024ffc9fd22ee08f48c949fd84760924122917a93f3460c11c919493ef0cc419a915693e7540420e49ef82c204f24f6c2492ec50a0e120828293d72a5c6ed497d863225f24f2c64f159d278685290e303523fa24edc9db037606940db8fce93b7286c0d181a11fb1157e284855e93af069c4eac9d5037a29924eacfe30386427a4e8c4ad095240d24e7c811249d273605e85f70f3255722f1c5e70bc6272e0b4810109b1272613585f50d9e1aca32fc2650cbd269692083e28c4b11c436d86248ef31b043bc41fd80a22692033c6c5108e20dc43281ff03fa019c6e749c783ce083a4e1c0392c0d22fe07996e708750b5e23582d6907722fc41d42c983ca0b2402a861124ee240c14b49bb8a0a041ca6749b982d6153a4dac08b26a526ce5a082e1176926be07a8090935b1844ab049a780a601541b749a380aa0944048499fa3c655848b1499981ea100a4c4c9890b261664623498998a21694624458f98ce316c2c78c4e930f1da43b68c6e89cb13941c44981851625ce2ff88fe92df02240478304858b31145bd82c51935258e2e185c1240d257e4f3822513f125762cf859b19e5256e2d08f0a82ef4d540bb4959a2324414199905082ef)))) (q (q (ReplayFast.packedGroup 6 0x1734686879d04fa58bc09581271c8a2f8c7518a311d35049e699800b007a106cafa96431ad6042409388471086219414c82412c790a6614c8826825717d42fb8c5d18be30f46308c650ed2344a004cd33072e20cc3a983512baa58446868d4909ee04ac00489dd11b504ae7578e451cfe2f8c09540099a920e5c00442838d561d4c9718b59161504ae4e9812a834b0694b21400989ee34cc3ce800b2bea590c6b5800909de3c4cb37951f05052cee74d8b3b028a23fa61ad241073e2d623e5c00b007a3c947448c351c163b047788ed908a20a1c02687ca9adb3ac474a81a11ced3496153800b0bea34926b5cecb0b963b226b1cf6d0b8e3d9a4b9c00b0bea382c76089731e59358624781949abf106c74f80e71c01357683181769aa313ac2798e589a9f002c20986a90d32062c24d42558016104c34c85fb04aa50fa6a4c41b1d5a03bc74f4cc7998e002a686c7450e7a0e5c40b87c4986b3a940ab8f249617002c7928e4f16163a2246dcd2d0f3a002c01e930726ae236c7578be326b913de61a84f7047e3afa2e6cd0d0b9a3aba699c00b089e11447ad4d2dac4658c25f1c00b08262f8a692ce9b1d4a38044c08eb29a3b20cc325c64b29fe1d2a688c74b1065178e2f087c10bc61f12686c15902ae3a8a61ac4f71dd92b0e026804b1ccd0bfea6082fe843f0f8c085821e8d874a1c36b836f0f324922332c62114f9181661a838b0d8602f461a86d70cca0dbc3cc8604957b0f8c55e8643158534165b68cdf11fd33d6350869919ea1c72681c07b00f213c2680cd011d46052c7314d01829205547354cf58cfa1c82679d5252a02543a50cc75b14311a16383868499130c042654c718296055485e49f998e227e20ddc1bb035e06947f5437399120dca678c36f281608ca675d1ef23d61e8c8da4ce3a3c247742e291d886f30e4c3ca8378998f111c2288f508d1f5554ad643798d1e0de2661c79b06e932fe93c843c8233050c01681192add02ae11e80aa91e700e401e90948cd319a447987c8997b2b746358f90996f2e341708bf295e72bcc5e442bb8dce0aea576c78d2186146a572c63105e10cb63cd832c95572b9425484ad2061268e3d197708093013c0248aab205e401c8148aed20650efe1df8274867f268c318833e995b44d43d19138995744443d1911291b311a49c3453ba39646ac3d191cc8977115425d88d90a7532662a38545012130165a78b470b262d124fbc9f720be0cbc83c4b0784da24a257ac6490c9e3012555c04f0092405229dc4550a75020e36a8082943319249f492cf154121b650c8b7a8f8f24241ff47718ee219bc1e584650f8d20a635b8b06887f00c421f47a58eb61d9c625472d898e1b1c24e46238f3255da149c6bb05c2098c14945f38c9e2aaa25bc26707a21cb2251c75b0f4910ae4918af484d31d943ad8c98843b17cc3e686b90eb619243c085d31466251c4a28907121e23e4ba886230dfa5d243d28239085612dc251815910522454436826704d2087264ec82127d13236378835299135bcc1bc4c858c9e51925b0d78b1a89231e3248a328d4b1d945b046618d3a125a260c4570cc2231c260434180920d0234ec69d0d4a1c6a3a4c0bd06a21d243e14c838e7e1d1c3e14c7794b6438c0e2909e9643269c5904c738072500441f4c71847609148be4c6b95ba03747ff49a388c259b44d14c47807200dc7c04c2584aa083a55fc08d184925764ae90e5225206dc85b480d901a2a2455f496392c631aa4e4c9c904d657024b1c963188d31ae4b1914090671cf43a287c68137025c04d8f7a89eb0a2441984f498d31e3c5e14c5186220d42624c2f72825311e2df913a9883054c0934a5b837206fc85941bba1ce3ffc0dd912a92bb433c52d495b92ba256a264c70319b5017602e84c8987f0e5c202495b92b635f42d88d0c8f9f193c3e7420184021b5a61ac38b28b21b5a5cdc3fd08060e5c40d47b38f1e1eca5accc3517360f245ac48b986620cbc45c4c3598ca309c1e38b4697372e6c1e18cbe80bb017427584ed210d30b63b3830903e9309604284d097f70a6c5814bd5849253ea5e7d03d2072172c7fd4bcd806a05fa5e3c463093d2d46118836e965b2d445964bc3817a55724ddc4ef137528661708be4941f056450c441188c611742084713878e0f2461045278e26149a49bc395141d24b65e183d3125a0f2449b4bc387a62f0a5e2c4492cd12f0e1ea8bc697671d743d34a599ede3da42e38eb48b7716ec5e148c58fa62312528ca5114b12e9e5d38bb297872f0c2e085c324092f0e89e85bf226d132e26584c501212ede0f38253287d2ed613680329767450c2e0920c94a329448a085c5227516ee2dc85bd0b7644d259ac67316692e9e2dc85bd22812e8e34e86a50e412e4e5e6893a96a30f4c5a84b7d8016104c061841e89bb03dc26e4b099612114c223903293fb295c544811713f92de60b3979c96eb002c22984471ea92dce1e7875896cb160c5604a4f949e27525b0c767187900761e7801c96a30f545e24b358cda4da44cd4b2d999e0f3c60b4b2b8aee2f42592cc0b15c10b0e9bd82c288f311e424e407d80a201f223cc4792e612a3e54785bb0b7a44ea587cb0f215d2c560de8ff483832c540e081b703763f820e0cfeb038242a258ad02721a206d487d4a5f94be2c52591c407088e10d253ccfcf0562) (q (ReplayFast.packedGroup 6 0x11a42ee825f902a1342039c28304be002412c816b04a2040423485dd0d3219ac3a2873d00e61f0c68484d085333c9c77f8f151dca3b3472d8e95050a13f212cc00904a20404153825905310a9e141825100121d1439e85e28507002412887450e7a0a9c0b5828307f601ca141c25f0012063c2fd875306a217d40c89567042a0eb415382510bae0c3c3dc89e112e61634141430f84be0024153816b04a2175c08087450d321cf43f587c31a122e52153c25f001209442eb810105331d1439e87c505ae20ca12fc00904a2040412c846909d10966004816904a2040426c83f926f909460d2814580120644458413d89d63da2090c4eb06fd005e6a8800a8013005cb1f8009027a04840a2825f034a00241288167002e05143a9819304b20adc12988c11161096612895ab04b1097e0818719172909660a280171855094600b81450016104c128841f03320c946154251802e0514004812104a2040c234875307e209642a38a61296509660908145002e04f46e4875306a6584440285830b1d09460058413158e002c20986a90d32126c00b81451b9258443a98353027a048440280bb0b06062c47d84df131202da09ec817024305142fa85fb002e1d4c09082b727fe1aac5f38f3b067104860a287450e7a005c3e185350016104c449814529721d1439e80170f8614d4090800b08262b1c00584130d521a6424d8047053104860a287450e7a005c3e18535034a05143a2873d002e1f0c29a8be70d321fac004800b08261aa4ace849b135254cc0b0807d8176062c0904017828a00243a2873d0f7a05b43df825900fa580c12884690206005c039813d0016104c2fa85f716da2c92128c1a500fa00243de87bf2c06064c0fec2a7044901f61cf869900121ef40a2825902da002c20986a900fa5674563846903fa090e02083e9117901f60a28259001205b400584130d521aac3a986992b3a090c03e8469091e5a0c1a383e92446160cbe5407d8012051412c800b08261aa434c959d0f7e1ef43a286a111621c6c0c5830524b60fa46c3807d16ca32640bb4243828a52e406182a6844b002c2fa8f331ee238644c08ed080fb00240a2825902da1ef43a2873d0a9201f402089d482c73ccc72f83351da105163a98251061e05141a882b70016104c2fa85fb16fa189c098821100f223ea0a2c2510bea17ec2a082510016104c20f84f7030e4c2c00483a90f722b1c2ed86990cd61aac150864b2a62051418784f704a2002c2098ac7083e03f400486990c4e14ac680806507521ee4325818726161cf412185db0cd600f42fb96f9193e058c12f821907fa20141e680b725da129c4aa8453120e1684112935689ef09442fa85fb09ee15065be821489ef002c209830f0e7a00241d487b9048609443ce864b09ee39147518ea509e620f227bc3a904a21a64335830f0016104c39e80090f72090c40280b707fa0f34b08864b158e176c20f879d007a17dc2fd85f908360db43138199064a13dc10c805500662d940828c9f25da1e1436f84a712aa114c483895f0c522ae4a6d8e4c89ef106c00584130e7a090c56185bd0ed10ea6202830f873e0024005841304a22b1c234841f01fa0c3c98784e8861f00243df82510d321ef4350871d0016104c563841f08d2541c00487bf02da002c2098251158e11a400b95fb0f7a17dc2fc85b70a825e0c4618b751d6a13dc72f42518012002c20986ab0ea61a642fd83a90b9e123c15282510e961ee418782b7287e2054a7f430f80121d2c3dc86ab0d320ea424782a50b9e1d4c2fa85fb0e7a08544f08973061e0624971935b05070a0c5ac430f8e7a4d6c1d4848f1abe0944004874b0f72002c209873d048617ec3558699054a17d410a96111a4a0db42e7856f07fa20141e680b7061e280c3b4c00b007a17d461e95d718b91d2e20282518d561a641d4848f054a00243de87bf04a10ea600584130ea60ea43a5889306a11d2e1d488b100121efc3a580c304a91d2e00584130ea6224c1aa43a9916217d42fd83a9018608521d4c3970e7a049cb08935b0016104c1cb873d001230fc3dc82430d321a8438f85d10ade1e742c183fd100a0f3405b830f075231542c98c608753002c20990011a9200f46488ab907510c3e2fa85f713ea278c18789e68533062c14c464b8d561a64150800b082617d47938eff1eda3b345e58a64828b051474d4645850a0a24701425184aa094227bc00b007a106c0a7935687533c4477686fb1e2d0db60a781551c990a660058eb51ec23b4472f8e991e3209041b6966e84a31aac34c82a30016104c2fa8d048013002c20983971066002412882990e960ea456342998ea6022c12b82b7237909461cb88331a1a094414c83a9872e343468e8d4f00110a6632595cc84a300240b7873d072e20cc68686ab0ea60d44aea961113be30f44d08be3184e4acc9ad8b4718ca06cc3864009801234341cb8d1c801300240d2c00b08262b1a004c39710661cf43a287c50d561d4c34c92e300121d2c29a848f04a2095c15287cb056e0694141c80514050696686873d26b62d62095c23b04723bb2004c009024f002c2098892801315bc6b08009072e20cc3a983512baa584435592e30e7a1d143e28d0d0f3a049c92083f10506343c32281a51cfe2f8c1d48c20824f1cf43a283970f8a20cc38a82dd0ea60d44aea96110c7e) (ReplayFast.packedGroup 6 0x15c02a80530016104c3a286a1000a107c03580b700e614dc275949b119502de5ba8065001600f47b38e7902423d52050cca10012340c02b805500a6000c2fb8f6d1dca3d4c58686648087058c0a280b7027a02842ed86990d421c74187846912121d143a985f70bf6058402140a180061aa434c85f70bf232fc2ed87450006002400584130ea202842798e5f02ce546428f86270a55058e1538144827b02dc0a285db00f902de05b881902c6000c00584130d5217d434c85f92e2a189c0c3852b0279058e00485f70bea19dc2db800b1a5a049c00b80731ece05142bd8f55080e140420c41458006069205bc0030bda131c05b413d80060bfc0cd4127801217dc2fa86770006002c7b28f6d1cb613bc03940b7801601f409e80a18012089203ecf6f0007000c03e80a1001201ec9c340a18b1a000c650807d0012340c02b805500f21aac3a985f50d3217dc2fd80a1016e063c0c8818525c60fec152821106aa27844b9864516b2260ca81949a814301f400185d9014102e603a807b09a102de00180a199420024681805700aa014c2fb8f691cf6302c5098f5680fb000c2c480091a06015c02a80530e8a1d442fa85f711ce15546548a8714ee29ec53e86432c8e329a002cca10012340c02b80530bea17dc5418ae91602368405040038b1a1d4c39e87510e8a000c0c486c9000a162400486a1016e228c03e87450d421fdc6ae40b7824e000a03ec71900f90016001818f000a000c2c480090e8a1d4435585f50d320a9445888a3017202dcb0192770af61454ac494be816f1aac34c82a5001217d410a89e112e6191447f80b707c6042c5b840b9800a22c400481cb04a102de00596470b822e82002c193000702dc001800501720fd41fd823e817300140b180b78b1a000c2c487450ea21aac3a985f50d321cf400282a5016e05144f0835512e6191405c83ad030a2d6436483f92c2216545a240b98d421a6438e8324816f001400480b7039622c205bc7530d561a6400282a50bf617d42578355001217dc33b80030b121d143a8873d19ea061436482a2800b0644001c58d000a162400181630e8a1a840ca81fd04e63724692836d280a3494004800b0826206c62482f70e3202e431984bf2bfe280c05b4273800600141fb81fd82c608fc0b1800b007a3ad472f8f711c32106c0a7845303fa52e419c832304fa538c6eb81ad1dd20d7c73d423f9b9207f20b1c535116100162478589000617d42fd93ff03160014b08875306aa002406280bb2bf223ec26f851c800b123c2c480030316058c2fa85fb27fe0014350869907ee1c6a0b1c5f50bf64ffc002875306aa00240b1961105b63acc0d38e9682c717d42fd93ff07ee0c9203ed405103500163a98355001217d42fb88252c4a14d4afc81630189000e005803d0d5617d434c807d04e60a946af8145042a27844b9864511fe0014229847505aa17fc37c8e031c8e0bb40a7887d0006577a002c64500163b3c72e8e17291608fc002814f1386105c9f9427380fa1aac1a9807d04e61a8434c818b05065844355869905421d4c1a880090016104cb1c82db1e023cb47678347050a25b21a9d22d028909ce03e86a10d3209cc141c48f0e3d09ce1a987450b12002435083ed0ffe5fa203ec3530012072c45886ab0bea17ec03e922d095d01f600485f70bea19dc39e92170ea60d541d6800906a6072c2c482832c22162400480c500fa09ccafc42838d561a641508d490012002c01e84130bea17dc39e94fd2cfe34b4afc828308c22a5c5298a1b2c090d4e2c486a10d320d4c153871d064a05142478ab0854f00242fa85f7054e19da151c6ab0d320a8c35087450fee337466f8c0486a71a8434c872100122e4c7b085c31d690d1e7968eb31e2e3b3c72e8e9708360db41208c72864b3dc4004800b08261d4c2fa85f716da0d540b18c6c861f040c234893085ab00242fa85f711fe36845468ba4825704ac76a82451dad0a9e33e8526850717ec2fa84af07160a0c74f823f1d350a0e141823f1de23bf477d85cb16b10a0e7608d6b16b1085635586990542002c20985f5167505163a985f50bf6051410a425988d2155a12ac46d282a13c2128c0090bee17d433b8cf50d421a642938720844b24ec039c0090bea17dc6ad8072828b09541a840b7801600f420d935680e700242fa85f71ab10026004807300f601d405b81450bbe097c12841458d52002c2098699028a127c05b800904a217740a286990fd201cc02880530505051605b8073028a1ef4b1f414580e60514b1f41e1878e07820a2c0090322051405b87bb07ea1a6403980790d5617d42fd82a50422089205bc07300ae014c004879d0016331c68680b704b206340c18ce9261618747b28f531cee26ec72d425988b602de0398079028a344400483f900e6014402980090016104c34c80b70fd2096420f828383064c2c30e8e951cee06d471c425980121cf43a287c110ae096205bc0730e8a1cf43e095c30df21f1402b8cc700a6019403c800900161a8435587530bea1a642fd8185031e06443f592e304b214d4152821106aa0fac3fc80b705063c947788ec11c9e39b411f84ef17a50a0e03c85fb0bea084435586a105aa014c0328051125a297c7618e8b1c1a08fc27a425980121a6439e80730e8a1f04ae187c50d420fd4390407384b201cc00482510202))) (q (ReplayFast.packedGroup 6 0x16242f344f592c613c61f1810b03e9137e26f88cf07920f145ab44df99662e3c1e18c5889bb11a42ed8556851f1b04216969d051d136605e897d28d113260299232896f07641f143db83ea042c4d241f5894e35340fa8c95281a0d2e1a584d916e10d2e6a583db069630f21edc1f5192a129c6a683b987b65b8c945434b83ea325426e817d094e353469a83c9096e2f7c13183b9246e251c487834b1a8e137c4028f3109910d2e253834a89bf0f8c0fa8c95094e35341ed84b717be0ee4170970b1106351226ec1f5192a129ca038d4c89b307d445b8c94896f07d4a3b8c9485430b74ab241f583ea30f425b8d4d0b6616b415044bfab1202da25bc79503ea30f41ef84af8cf24fec1d7c6f10fe50d2ebe08d4c854334ac1118d3483eb0a84c06834b06120ee40fa8d4b100249044078d4d07c6351c1e987611aea50ac5b8895512a21b4c7828899126a350c376864f28ce180c130832f075d07d60fa82a1894e35320fac3b92a7624fc92897cd17be0f1419186a506960c241508b7104ca556c0df81f486970c2419183b91a6a05c42578d4b0d4a0f14a9d97cd03ea16b44a38bdf04ca3534483926116e220241f1834b248e2d846a344af900249044f58d4c894f16d466d448985721e541ef872727f60c441c595891919120e3bf87cf285511fe2c485e488eb17c4327891088b720542a285470f8d10f61c586c2886b0fdc1fa88bc885b1b043f0442b8db64b9a20fc41f1b42303c3278c10883f302457a8c06883709c45da44198912120c12a43ad831227521d4c53f0a8624221c8c75b2afd0dfe6b28ccf06a631e21bbc40110fe101219cc33915bd0db65b7842b18750b661c885eb28a1046e3a0837080e7046c03941cb85b2072c2d682d886b31c4c5a983c516810d560b7809c803b324c5ee801d18750d4e0b8876506120f143f3803f127e1a4c43b4347aa86246a19cd3bb13a10c963b287631aa5049e2d98126839716d40e5400380061a12185c0030d1d0bfe001968c85db000c4ff42db800631a216ac00317850b2600189fc8587000cb4842b38006157a154c00305910a5e0018296854f000c26e42a380060d62111c0030445029e00180a68543000c93840a58006029214cc0032b2d0a0e00194e884e7000c185425980060dda089c0030225095600186b284a3000c3ab423f8b0e4d5a112c4070869087e3ad87651ad1085600193cb2d2107f654c842c83e706cc97641cb8b66339a0ddc00301ea0b0a0d2d281036206b47ed4163a9ee321a0a2c64f2ff904f621c894e80e701cc63b81ad214904ae9d7925907f9049e2da8cee82431dfc3d3411b836631da062c0c5037e06cc0e38fe2818b031458a90e2818b069c0d88fe8816f0e2c62840a1879a06ea04ec3c5185901fe37384b680fb1d5423f40178fb2005a039c1a714b501ae0568c6a80cb13fc46440478e8e046a021c58900fd005e2c186ce8017201454040098d82197a002c2411115000e004801700f601dc021855700061a6439e87f1002e02840018043000a002c209861d083e060c9854017800a005c0b58043001209640328047000a1a8434c860d0e3501960a28005002e010c52240478086002412a801780062ffc0358065008e005c0018ac100860014004800b08261aa42fa86990bee17e464f841f030632fc039821f024202da039c00b1ece397474b8f5502a659c2035c003000a002c2098b8480cb000c5ff8047002e000c5608043000a002400584130ea617d42fd8b7d158e107c257867d0ede58440628c430ae630ea023c043008e0024001800502d6002c20980730aad011e00280030016104c563841f031a060c0238003001214d433e8b5f1b62095c14c404780063db40058413083e2b1c7b280050d521a642fb85f91cb6049c2778153197e3d4c03e871900d60aa404e969680870764002c0030012002c20985f50bee17ec021807900aa015c6818005194e3acc5708b3716fa0842002c0430012340c03b807900f60014001800b082617d434c85f70bf6019455e80470b8e2df4a1f85570012340c02b8055001617d42fb8ecb293617fc57040478086001400480a1008e13fc2aa40658012010c681805300a239e40d48e3a808f0024681805716ea014c0328055008e000c005803d1cee3b947a98f6d029208f4203862113ae207a021c0030016104c0218ac708d2001400487450d521d4434c85f70bf214742ab8161197e147a039c469158d010e00280030012002c20985f50d3217dc39e8043043e107c039812b0aee15c400b95b526161fc400485f50bee36dc64f86431b4904ae00186990e7a1fc40398005001217dc00185f50086087c05b8ac1193e0486321932f1aa902de00180091ace2d8c5608d3c80e7002c2098003083e001400485f70bea010c10f95cd14b23ac47b2841b02ae15ec7a9806b09de396cada86270a5635b2035c003001601cc3748719048e3bfa021c04300060014005803d0bea1a642fb8f6d1d663d9c20d8d6308a213ac0ab8d4314a62b041598b7d2a6201ac46e86e909fe11047aa406b8bea17ec11a81f304223b3a021c003000a002400584130bea17dc2fc8677158e13140e585350cfa36c421e8a590b9a04ac1f1810b1a8a336c7ab84070dd210bc20d84191d5d001600487450ea2010c0a2800511ce23aa002c5b7098e028400180091a06) (q (ReplayFast.packedGroup 6 0xbb63c687bd11ce1d5466142e78afa155a159c5ef05ce18bc55a4277948209dc51282b314420b9eb57857f00ee01ec0ec88172e110ace02b8a4900aa014c40c8a350d72169450e94e7099228ec290877f142e15d41c889490c7e54545174277949209dc2cc8a1c84ef16dc03b807b0992155c2be8593144109c62cc8593143a15f45104243902220041218a490b422892121d2410486167427842438b3e2b6a11bc6db2f6908b6284830a844b16d46d5420f8efe55c4a1541e3a9622a5a0d1c6d504da09520a7c6d504aa09c458341498eda5da2075c0eb301a4ab209cd3f92f92118c06194ff2b621eb404140eb81d604e462b859507c503ae09c80eb18ad04e609c83e32d5e312c2d992fa8273160c4538c4b0b2e30ca075cc33101616a463d40d186d60accac440b582aa03ac48940b3837e06e486440aba23e069c878409b848a092437f4081a256068c87d406b8f364c3411892110de608b413b84390c7a26140a0947480cf184445d82ec804b408c0128fff00ce060c035901b00a60fac0e04067804a3ffc03381811fd6026c7bd806b20360154806808106460d14059900a81034c3c033cf7b004a3ffc035901b00aa40340298fe1004601e47e581470102402c03380ab041e1a8c13e80d1027102ae0298fe100aa40347e58081201600947ff806b2036008c03c83230d8a211c41b80ab042209f405a80d181ce0342055cfcb00a63f8419186c5108e01548068081201601ac80d8147004a3ffc02b903506ca1844821823d089a21d406840679ef600947ff806b2036019c19180ab051203461fa853e80cf014c7f08055201a020480580670d4502ae02b9035205a014c7f08f7b0d8a210442388b5106e14dc0558cf3207d02ae02b903500a63f840a381070bba547402b9035088e01ac80d8055201a157c499904309fe18841124081851626aa033d02d00a63f840a38107004a3ffc035901b00ae40d4011807900f617f4033900b041e020427984ef208240fc9c387bf079502064f98128804b015c81a80531fc2008c03c8149004a0204805820f0d4609f42fe80ab1ef62b7409c902d080e034402b9035205a111c13e80531fc205241b289648273015c81a8055201a0d943089043047a11344b2410d83124102055c0250102402c03c80230186083a040c0531fc2052402b903500aa403401d8237010240b4055810d1f961504423848b03c640ea086c0531fc2061c2de40ab80aa403401280531fc23dec14589ab261e3f2a040c055201a08dc0298fe10292015c81a8365088e02047bd8add05162592040c081021a3f2a040c055201a08dc01d80531fc2052402b90350a82211c0f180ab2075009602b903500a63f840408fcb004a2b7409c8a388157123c05541398916123c81680ab8c2a4102012c32300a63f840408fcb0d8a211c4578837108600e40a481c900ae40d402a900d004a0d9405590430272402c121882729a640b4203944100aa403411c853f00d6406c02b9035004601e410893ff04fa3dec29b814f2a5e1efc81f424380ae40d401284470af504e619180531fc202047e586c5108e219401c814900ae40d402a900d06ca08dc6e081e3260e3dec81d8447091640b2040c32300d6406c02a900d068a402c040810d1ef60a2ca6f8dc0821b014c0e48af68103072456e8187010101ae0298fe10ae6163c03582431f9501ae0298fe100d606340c385bd1ffd01ae7bd80370ae6015c81a8025021a01ac09c844d088e410c81694d32d7e402c2fe82e68273163c02a8053201a08ec7f0814b06ca59a2086c58f0ae6014c7f0814b03023fac086813910aa225493985c08b870634202458f8b86163c7e545c386464c3a2e0c1b70a7e0fbc81345bd83423faa2c7c331204515eea69902c8ae7015c81a80530a0e3f82173c055201a08dc0298fe102960b9c7e5930f064659744308333911e0e02173c33304872a9c435414f846a053c11c901b0a7e11ac0818242829f112c7ff814f00d600dc1b2823b260e209c423933f05ce13bc816857320160ccca668c408ae7095c30894d3006253ac4b242e786ca01ac7ff814f006e0b9c413455f89de13cc81f904102da1efc2e795e28a830cd4362406785160cd4033453f8a82445429f90c70abe06e4877455f8a82445429f90c703861ebc809454982ce562408795ab2512142416a443f88c22b94318843e8a7f15cc2a49077039223dc8ca91a50abe43bc41f8849112a14fa2b9cb170abf060c7d0854920ee1ebc80991a5070a20d4448855f232a14fe0a8853e8abf1ebc1ae8af08a7f0dec19883ff0a7e0e022aac29f14ea2ab44e44549830215241ee81d50aaa035c8094555837a43ba2a5c0dd006e45241c2454987fe043c0ae835d06be4a249fd95aa8a8753541c245418a8206b486345418362069c0d9901321de46a40e4837786ba0dda29fc36713f114de52e962b149914d619081752761074e13182e1109d03e6274813f15d902060298a42808b0204022866d102616243d5408190265aac02286730cea074c2c48813008a01dc29a97ef01f2131c59a9704808b0114040853590260fbc1fa96fc808b020440984c70d3a162439686c7092e17b429a8079004a008cb808045053628fc10745358102131c2c488130bda152c2a489088a571bcc93f4527a8f6374228fc3c5078e2cca27ecabb09ef) (ReplayFast.packedGroup 6 0x34dc31f81ed1a7251a497b92b70f321a7c13d827902ea18d430c840900650856a3b80bd0fb651a497b83d709b20e3c13c821508790ee669f8b6f074a34f419594770fb60ee41e48c3b017a4bdc1eb84d9071e085430243b9885a24fc90c947717ba5f0463f8d40874b0ee402283a50af90ee669f8d3b0a8a0ee423a4545902e116a1dcc55f07723502268c4bf057112f63ca93fa88eb15f461d81f50d7249845ee847516de0b8491b8821123a15ea23ac6b9069e22dc930801c86db2a8466c42a1a83211d469f86b90b3a0a842b785890fbe07d44a3890f06aa59e469b972919b10d5669f83a70d720072150c4751a7e50645ee82670d72030c1b682a103b230ec1aa819a86db11d469f941917ba099c36e83a70d721f3406186d503ea0d3c2cc836d1a6e59e400e447581861b542c68ef3116e19acaa88d37192634f435b87d3102250640fa8bdd0b321b74133836c854322dc64987d319b2030c2c494f32cf234fc69b859d0be21af41508d3b231e1cb457d8bdd08de23d41339422854312f466c86db0b1253cc69f96791a6e1af42f8859d217222dc64987d308ea1f7c4a3890f122a11bc9ee80430966081c1508700897b22dc64982670ad511d669f856b074e030c36a856f03b20f94822819b187604c4b3c8bcc869f15bc35c87cd03ea1b5406188b72832324c5ee855f04ce1b746a0859907ca30ec1a796791a7a34dc1b6c4bd2aa611d21a7c8050f12030c36a827d0df230eca17839f2cf22aec2a2854700ea11e41b6834f09a1168e35c832b1a7a1f7c4a3890f03ea33642c797de8b3b1d8c3b38d372cf230ea2ccc4b519b1163e31f864929ee34e22bec55f1a8115ee11b8cd88ae7167466c456ba8322f722afc5a103e90d2e085834a8a831d843bf877288b7116c3d9945b02ba24841cb83d7116e0754a3b83ff12de298222dd45b0f660e5c1eb83190776108422d82f50f9114de0b084c88a2f17542ec85d108fd141e28e85ba829f099c04e400b8016053a09cc00b027101ae005806a81f3002c07c44d98016136222dc00b08b5106e005841a86db002c1b643a980160ea2187c00b061d140e0058c888a03002c4e544ef80163262274c00b1019132e00584ca89c7002c49b42c980160b2203ec00b00f91376005922089a3002c50841db8016076a17ac00b05e9010e00580428993002c46044ab80165a3a247c00b0d9510e6005899a880f002c4cb43cb801626521c8c00b13210de6005898c862f002c3cb430b8016262a183c00b13090bb6005872885cf002c4bf42d7801625f215fc00b12f10ad600584e28567002c4bb4271801625d212fc00b12e1090e00590ba843b002c4b540cd8016259a05cc00b062d02a60058930802f002c00b4091801659ca03dc00b015101e6005921480ef002c49440758016248a02bc00b12190156005890880a7002c4814033801600ca028c00b0121009600584e88047171c2e28ff680431b6c10e401f835a3fd2005c00b0041006635b82be8017014c00580510032076401189d08033015c029851700ee01ec173801f0031008e2ed84c8804320e400c401f8b5a168454a4019803e0064005802300ae014c2ed8517152217840288a6f034a149401040238046007c56d80250ad62ad2012c0230ade007c56d937314de1cfc2bb92291661008e00f8adb0032002c03b807500ae0154029807b004a0b5c52484d10c722c4c26e85170b22008c05c40258016006403a807b04bd008e2c18ab4803f006400f88090045007e40580198032007c183800b0b12076403b85e7004a2414a8c402583b201d403c92b900ee0144029807b149d007e00f8019001617742648a9100ae014c01285010a064352012c051004a006400580530bba070c86c40b994de2b6c02b8a91126610bc29191fe80330064005807500f65f0426840238172002a00cc00b00ea01ec2688a4900a2009406789c507ba090a005c00b003217ba00fc05100a6274200cc01f00a601440ec89d0801709c400f8019146a01440128791145e0154029807900f64e4c00583df133a19fc51d86490199006600f82710032015c028802507be0bb200cc3cd0032008c02989a706320de200cc79100ae014403c807b27260c2c3ce867f003226dc4d88649004a480c90584ab1339006603c879100f60c2c3ce867f00a20e4400c8025056a0aca1c8c3cf14110c2e9c9879100a601e4185800b137d0c2e1e78a0d060f1e440298079001500663c880190c9228ba00cc3cd00aa014400c42eda3d212ac8f24271803e015c028894d05da200c524804504e22892176c05100ae2534176974f100e2924b57862e85db015c028894d147601dc02b805300f6285c2ab8cc50a2e4364900850714390ace028802500ae01548c484ab231509de1e280ea8487015402883068043205c594401f8486202c12182770566007cb7289fa803f014c02889d5144a008400f83a702fe24142cd8a1c85670fcc1fc89a684ef090c13b859f152a24142d88a7684ef090c03b807b0b22168c53b84c9100a155a121c24304ee0acc2d1830b04860acc13b82ed0b222b6a176c30b048609dc176859d14ed0bb6185807700aa014c03d84c905da155a185c24305660c2c13b805700a20e441e584c90ba22aac2ba85a914dd0f2e02b80510b122aac2ba8a4a8723090c15985a304ed0c2e13b85a91661))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc45a8b230c3e18843269187091a01c2247c04b23c64754282814d08ee4694290844d006e123c45a88d50a725ee432b881f01ca0fd4893448f88ee469422680371646187c31086430c8e461ca3e848dacaa03748114477889a00dc0738247104e207ca3e88ab116a10743218b2288e3014cbb342a9a3663cd411d82450492461c8d291e30c560aa2215c2a72045105e0c290f6877b1ebc811428d851a53421bfc39b24560ada1a9d33f12150d2608794e0867b095c308933480af094c02b425b927a153a03cc25b00f1019e23386d700ce095c308878f0a31079e232848f29ae26b412b81e709562b5a19bd0c903864072130c1470072012c22584e683774e4424681ba83a7201422d41739f123dec0d48f90824b09845cf80988163131c564409982e600fe0e98099024a490401f80b11a3237d2058c1d308ee0f2405882618ab22812058c03f05ba0cf423b81d303ee02642fe88170b120764202958f22c100fe19e847703a61afc09280b1066e0d241e49429128e21cc9b282610d26098c01f852d02de4b4a1a4c09924820d246ec92410b22349a1a4c099248202c42a28cd4867b026492080b1066e15d42b88cd50a8a37620e9c5ab16d505ce05888b72d4102662fe81730ef6049423b80b1066e074c04c8cd51792334c2ba86dd0c9e22b458f97fd16ba0b741a44099916e0cf46fb8baf183615d41e494292d3a026219ec64f28d20b5c19e88d117621d7c5c1433d983a1d7c5f541d382e6049423b80b1066e17c46678df5182e22dc35e85751756098ca1489470e0634820b9c12508ee02c42ac817303a6333a0b9c32b0d6e0edc5e48cd316ba2bcca264125816251dcb5040b1866e0d4c0588c7911d22d3c13286b7074e17f44c385f1164e31f42ba87e7127e30dc3e88471085502c61a9833709ae17f44c385f10fa20c240588bab15f22c6c35f83c304ca0dfc6fa85750fce2c745ed889702e6251c4a28417049220bc43988870f3e345450a833c81630d4c09296990d6e0e9c2fe8337130e2c9c058857d176102c6184826510ee02c2092c353074e0cdc2fe898706fe2c9c2ca8dd9173a2b642ba83bc816309940fb86b7061223d4437888526c6181ca328d15067a2cbc3288653024a02c21bfc6d10b2a0db21a9c32b074e0cdc1a983371bea1af42ba837e86a70cac7de86b70aea0d4c23bc5ab186d0ef635b87e7128a221c4a388731e0a0c240fb8265163a225c6428d15067a19443298a14866f16ac672417386120f149b140b184ca0f0c18481f70d7e135c3b5882b106a05cc058829510e2221c46283370f3e2852058c477016105ce13283c3061207dc35f876b0caa0ef40b980b088ef0f0c04b84770ac515f62ba83528af7074c19582c48ac7135c13283090caa0ed444e889f1e0a239491884f30ac5008e01190370b923fe2253c36f27960dc21d2d2410b4213c20e9c3b703a616b41d241d3a48215ec1db857d0b5a51dc25381d3076d15f6920940d0f0d129e9d284a70b6e15cc1db44a7894e49042bdd699152d129e1db857b2d32129a2bdc3b70b260e922b9c5ad0b42365a18ac27b02f24bca0e9c77f116e4adca3488d30ae61a7cadf831503a6193c609891f11f255d43f7857a8ae722dc95b88d32b7e074c32783d70efe0b742b989392aea2ecc1bd83ff102215ee66283a48ae722dc95b88d32b7e074c327875d062a51a4358869f1e0a243c30097b1082612cc33d41d3862a1dfc5f788ff07aa1a441708955160a3c1432485730f32074a2b9cb8918a632146cf456b878232ba2afc58904be3324a168425018201422a3c39b04bd14b65de852d0b562f02296d797177e16c45de44898e7218b2195d19b065511d692180c4887b09b4b87432b916e0caa217caa501d50cae2c6832b0da63bcc01a80c327ea1d0439c955107720fe41f983fb2f460dc21dcd71b03350e36296882a86571b4c3f7832b02731be409c432b8da60cac1b6d2410fde13c21b0c311017a5624161836106a10cae9d2832a86ab0e3410386d6869f1e6c16a432b8b6e16548cd921b027216846da42d987164fec1b7879b2b1100261e98008859b119c2308499242202ec33b820506150a861e38265051d00761668d3f1b46350415083df2f8234ec00e9261100a11d496582d8803b0b3469f8da31a825f0469d82a103ea0e946498d3d065600745b783c7085a251c4878cd90d7208dc1aa8aa0803b0b3469f8da31a825f0469d82a1069e1ae43ca83df074a0db4257801c86db07d4be08d3b06564fa44a3890f1a7a163c1b642a19b46350440582cd1a7e0a841d28c9327260f7c47180cb0e4e2f7466c8d391a52122434b83cf085e30ec1e28441238d0b3615083a51926490477994a91a7a34dc69d864f077235042b981f52efe204461d9551059a2dba1dcc2a1295234ec9208d3d1de634dc32783a5192620048ef976d2aa20f3461d8acf16dd0a862c682a086ab163c1708bdc859b09f419183c303ee267a150c5890ade34fc2af8d41054207d49c983df2f824b2c69d8d3919b2286469e82d908e90a861d28c930b12157c6a08d3f0ade20144048d3d065634ec9f482a1128e2dbc43983c70b462f7416681ed0fe60d521d2c3a50772162c1eb89ce87730e942af83b6874b22dc69f947717ba2dbc13183a51a7a0cac1dc8d3b0dba0b8410a8c3b07925a8c519828f118e) (ReplayFast.packedGroup 6 0x3f9a04bc0b321e607148514093838a071c7eb407181860a7c261831308c601d202bc2c72485013e0b397ec8007000c0a980258006013c8668025204603740da82e91f5500963d794c100060ddc79a8fab033a03a407391d903764692001c0250006015c671938300e2408c02790cd036a105a02bc071009e0f9c04980712046013c8668377211e041c0a38129036a211c87b8837070a015a049c02523ba0ddc847979f09da121c8f04071800616dc01291dd1e6a01c42228455054e4762038c003004a025c8eb807123b24e0c079802523ba013c866850506ee423cb4b94872982024c7d584770202042411a82a902d20142084c0392a220e82080c2ab009e43341bb908f020e051c01c804b08ce478c2b391a507ea0aa45a44071804a477402790cd0b6e0ddc79a94c1054e3eac231846b2f3e01c204bc003004a013c8668097224e0a8c9c14097800616dc79a80f329821ebcb4b937b1f56521c87b80a3012e117415340978006009479a91d919c6025c295849304a9025e012804f219a0ddc84781472f3e0a32001c02523ba04048eb8377211e000c04b84ed23c2013c8668109224e068487b83e70356473c43f853f02ae09842c48cc4821300948ee8377211e000c04b84ed03ce4782080c02523ba0ddc8478003012e13b48f0979f009e433424a8fab020206e487b8109106a0e141de4109809e43341bb908f10a221aa080c377004a025cbcf91dd211e13b48f0848723b2449c2c484f1021204049e64097809e43341bb908f020e051c0948841109a21aa001c02523ba013c8668377211e041c0a3804b09fe14148eb816b0252211c0019651055d000e02790cd06ee423c083814702d604a442588df004a477428291d709fe3cd4037853d0f3a025c89381b723665ee4122823b08c246948c3840d087e0cfc1608002836f08d40db91e3048e12320dbc169009e43341bb908f020e051c23088bf012206da0b5c02523ba013c866850523ae13fc1bb84aa812f072402790cd07ce06840d590f7239e025c9d64025804a095a0abc239048a461c1ad91b280af060c7d5402583b2009402790cd06ee423c083814700ae055c0b59599030606de81185431f5505ae0ab8057009e05aa0abc04f219a43dc0ab81a1224d055e87b8057009e43340da94872045015e012834123b2013c8668377211e041c0a3804b02ae0b2c87b81b5036e408c8e783ef07d60b3c29f91b313f203bc4168129025a111402b88468597055c0c18fab009e43341bb908f020e051c01285430779055e012834123b2013c1f3804f219a0ddc847912701da0aac0838147009604a442388430356220442c91cf039e0b2c167853f230e08e4bfb84b905d5009602790cd004a055a0b5d3ad07cd00960b58377211e079c8f084f323aa11944dc855708ca05ac027978d01e60144012840e83cf013c86681850839015e191804f219a0ddc84781470072012c8d991c500ae14fc0778245260e032422b91d503ce478a1a0c469085643dc02790cd1e6a0d02215c42b009e1ebcbc6442ba9da5e8204bcad3059e025c29f441d837243da1bbc25706ee013c0dc90cc86ef060487b4341836a10aa174c18321ed0a8ea7682a2855f4f348ea42a3834243da12bc04f219a055e0d6912682a71074893410982ae03b422f810b0975013e02791272f4206cc0d391cf06ee43da080c78d211e4774bcf84ed23c204044f8927f243a4f8a080d1d70952121c8ec404f809e4774263810123b216fc084818102a612a425691d720461444079948726f615b49c997ff2ca5054e084818121ee013c8ee810123b211542df818d1f5603a49a096a48213076402791dd211e054c08091d908aa16fc26384ff055e235c99f810921ee060c3d78fab070a408a084d1dd211e054c27f91d908aa16fc15788d7267e05bc15181910a163eaa080c34121ee10c40c7908f0212013c8ee815303223eac08082570a020fd41af84e323c614fc8c3844508c6039c123804d2f3e20b212bc04f23ba10c40ae818f211e054c0c88c471f560d0487b8101098e13fc8d9848f000a458c12b8961088a11ac23191e32f3e0ba212bd1b323ba092c1298257230e14fc8f197b9009a039c22c932088630d040ec804f23ba478415185b92b5651e427842a3a11e43dc8ee91e10b720a8a1a0c1d9098e013c8ee8185301a47842dc88a72ca50a8e2769499109622942ae40978472461a027c1d9098e013c0c1980d03224a3c502404f89ae423c263850d23ae013c7d580370682478425890f7012e47642348961072608d48d98151000a458c12982570a7e478c073844d25361e7446c4097896243dc7d58097098e14348eb84ff09520a8c8ea843110765a9a151c15d098e142428691d71f56135c8478449009e3cd4bce879d09ce1edc15144e781d200dc8d982a926e112c61a0818523c10d067d584d70ade067426b908f098e14348eb850902ba3cd43d790230962071c8e7835d06ce0bfc1f791b3230e14fc4fc815105620d04222844d23c61ed42ab44d79e6a03440c091cf037e43da263c15d0286108487b80272d2e06f481144aba79a5e7a0a6c14d2b11123e11a824900a211ac8f1448d87ea469223bd1d52f3e219a154d1b304820aa48b1441d81ca037cc078faa829b0d3cad54071829a14148ea91e3089a00dc0258477234a123c20e89bd1152)) (q (ReplayFast.packedGroup 6 0x23fc6f28c6f27e2099435d83c3061205bc1da8d17113a12d448787b12fbe08dc6f0863f05c253dc606410b807e0edcadf8cca807f0edc085921b007e4e94667403f876e049465a86f90656466c01f412581421d741db858118525a646609165199e193c64786db096a0cac6cc882882270f745fb410b8bfa0284195969524365a649d2919b26b60a34092857b0c9e316c5c88cc513ca0f0c0fb85850be60f343d4878106f65dbc07340ff84460d82050d69524824e0440088ec81030f1c0014079873a0e6c0284063819a20641bf4061849e092c15b405f8142020201ec039007600dc031805f007a23cc7c2906900c2276403c85fd0c22427424584952132426c9e381f515a20d2c3b6857509822a4c37d80c312f615a41508a0080f32adc0308037007200f47c288f3092a426c0fa810b07c6217c56889c10aea0ca42b48a9280c3018401c803b007a41a401b8f8511e6030c245833d159a0aa2030c037007200f47c288f3007641a414d84f1067a0e7c3a4403d806e00ec01e8113037204dc7da8f9702ca018405e813309e20cf403c87c90f86022412d4061806e04dc0b280bd0646044c7d2803d1f6a06e4a2b8133069613c4030807901fe3e420b2c16513b200ec01b81371f2e044c0dc931b12f6000c1e4925715a105961958ad1000622dc1944137826e27640c984f10006217c56883c9018625ea09bc0bd0646044c0dc80fb007a063409984f10f3a01e48df913100c3017c030806309c901e603c87c90f86119412d4113822607d4085839f07c5044e4ec811302ca04d427880030326217c5688329079214d44bd4113806e00ec01e8fb51f2e386c09b8345094a53e427882c10c26044c3c68a72858313fcad593cd05e506e60dc89d900060f6c5688329079222dc4bd42af8352402a0dcc5c3017a00dc20281b9301213c2154c72315890a9e0b783cd0e190a9637c8abe85470c6c8f3428d9b6a04946f2426da9820b42135c3f90005098613582a50d36155212bcb9922b20cd48d74255a0e641ac1588fc6849b374c1e08572848f283c0d242398f421e8c41442359f8606c40d68fc0845b436c8a18637035621fc8f841e78d8e1194236866083b7079c0ed816700aa0c0417b8045045a0fdc1f8870f0a3a10dc11a86ad0a920cb211ac46502ce132424b422d82ce0c0426481e703b601140128a8f09e1079e0b3819300aa119418084c9004a0624505854913a9076e01283a92b120eb40b3805510325c0a0e4c8b900b906e60c081c91f1206e47c541c99c3615220e0c81b0005008e0118bce83775624a388194836f0f14001416b902a0e5c0228803080a076c17a8c83080a05ac0c281b58d0628120b5d7250aca2812022c803008905a6083871682af030c0db406780ce31420a9c6cd0abd051e1f4843480171d34005412988ce182208ac3df0979043e18e802d022e0dca080c10107fd04260ac89a281f313bc334405b82f200ca022c81506020c0c1cb8109008a06ec27787410f9210e433980f900b60e62022c04512b504261cb88150203009420040f3ab521dc41ab402587f6603408780f308520fbc1fa810909120fec01281d9022a06143f6810105de054a080c3fb07ea03cc1f78489085203fc0e88051021e040408a81850fda060c222810906de0094acc81292b52051c593412987f60fbc1fa80f3085203fc0e88051021e04540c2848906de01c41ab85eb0cce4efa08ac36f01fe070416380d68203043c0e883ef07ea03cc214836f0e8612241fd8181026a04540809554821f0fbc07983f506de0fec05b92870fe606043cc81010bd5042618f947719e103ce0ae80ff07ea0fbc07981090fba1fcc628958304a60b64028810f060a10dc2f5410f82ba03fc1fa81090fe6094c02883ef18a20b6407994c507de04241fa8c5105b20bdc3f980f324ee057407f825300a21f740c7807b0cde0b32084c16901e7057403a83f501e61f743f98c510e560a6c0c781b681e70bf4177810f02ae0fec01280f302520fd41f782dd039205ac2b781292b5604220b5c1e702d631f42bb8c4482d705ac8dc83312b56424a0b5c1b502d5079e66a85771935072613e822d046a05ac59681b519aa1ae42398947121e08dc647410f82ae07641fd802501e604a41fa83ef03ce2d6413e82ef05fa043c0e48235823608b68dc91f121f6063c0c890931f5a20fc1989379108e20dc94641e781fe07641fa83fb017a1f743f9958309e2094c0ddc4ef3011043e1fa81d907f603cc094815702ba0fbc17782f905fa043c6018cc103920f3c05e87dd06223d04944958309e20dc41169808821f057403a856f02520424087818d2b561cac0db410985de0fd41f783fb033a0a6c08d810882af05741fa83ef02ae06ec03a41c9980637646338dd307ca33020ddc15d2796045c0c181bb030a06dc13681e52b4106ee0c28371063606de36a8053178e4f720dac3cf078a30720b5c92b185105a61fd802501e604a459383fb004a07642d08b5882af0fec01280f3025207640c080b702a71d3c5ac414795160d944969093237203a48b496d9204e05441208b33018e59a2094c15d01fe0fd41f7831f25ee51dcb5a831908424f2c1b8824d14c25f1421b823282370f4c1ea852c8213424c8dc9169000a43ea080c2c7038103ce1fd938081d327dc39240e78e72046a059c1c7037e) (q (ReplayFast.packedGroup 6 0x56541f140198032044a153c1ef01d5044e5f4818f19460d5c08982a70866202404083cb16fd0a9e0c78ca3079e099c1ab83e501d607bc1e38943058e21e200cc18f19460d5c37a83e119de506415f82b516fe10cc34f86b50d9a0f1c25a86db1afe0b1c48e8019261a360a0c7c18f2dca363a0c7c5a107c6063c0938d8e8497099c1e886e70fe907be5bf82a703de0f8c1a78517062e0be41fb87dd04950c5e1f19737062e0b7e3ee824e83df10cc69883570d720b7ca9a894706aa07bc1bc8d7f0be25064ab292f917d207b4651885308265f246b7889b19dd0de6949820d09160a7a0f7c35703de59e46bf41ef818648b4ab281ef03da104c429435586ae10cc35c8d312a6a251c48782dd046e33ba1a7c357086634c43b286b907c60d3c16e82ef05f22fa436e837909660c5c38087dd123a0d5464e4379896e0e8c1f143558ade092a1a7cae707c50c5e1ce8546854f2dfc1c88b7f10320f8c18b82a685bf0d5c2bb8d30858f20841ab94b11a610a9e2d08d8e850f16ac645410f8b560c4a02fc80b2f222aec96582870b120a9c3ca81d900be22f40879589031e5f4a153c80b0ff61ff43a397f2850f162414341c384f60b5c1bc80c4831f202c95c416ba2420714858411397d2033c67740e38d9a02dc1c787f302620814105825f00df579c185406387e6000a021c215196a0e2c36b81ed18a20b1c00e876500de010c5c886c12a520a841e38265128e251416e8873119a345414a80ad01c6044c6ce85771e52018a089c1d919720a9c0cd4063858e1d941c58c510246018c1918aaf156615dc1d991af23a635cc122834f09a61f94228868a81c700741639529128a233416e83c70d821d940918aaf156615bc0c7851707fa36741e683dd1656249c5fb96a50e6a0b7c41a87e509f611441c6404387161f741c783550e56014c0218bf480df0e2c3ee8cb506220b1c001806f078e2e449d382a90daa2f32031c113042a32d4163801d0eca0e2c36b81ed016e048c0318db50d72104c1918aaf15661f7c4298947128a369c43988cd2cf2184407184fb1722134cbf383c704ca0d3c68a8f2f141e3c22089c215196a0b1c00e876507161b5c0f687dd00c636d42b785771b3a07641278b9105420b74170811307f9018e2098311016e0e3c00e81c302d607642c48ae700c6015423285ec82d705ac6dc82c71b3a33145bc857700de48320e1c38b0dae07b400e80b702460b1c0b58db90eb620646ce8cc50aee038c42988cd1b4e2514b3c9435172101be163800300de070c5c883c725ee32d20e1c1c30ade22dc00182c7196a0f1462d83e71b6a00743b283eb05ba0bbc5fb86dd25a218fc94b8da70c82193c6d78db90f1630ba1f5c38b08090f9e00182c7196a0f141c88c5a80df000c0c4806e8387063c001806f816e0b1c62d83c5079232d445b8b90805f00bc0138141164100360378331107a14cc006401f8386007a1edc16709910596236816d00a100fe01f8164844b00fc11241c1807e07021dec03f0a4d0ede01f84de875b00fc9bb43a9807e2e6a1d2c03f16b10e8601f8aa2873300fc60f437f807e2c9a1bbc03f2a610dce01f881a86db00fc5dc4361807e2eb21adc03f1a450d5e01f8d8c869700fc6684347807e37421a0c03f1b350cfe01f8ca4867b00fc6db4335807e35c2196c03f1b590cae01f8c18865300fc6fb431d807e364218dc03f1b110c4e01f8d1e85eb00fc60a42f3807e349a175c03f1be90b6e01f8ccc85ab00fc67f42c7807e36ea14bc03f1b65095e01f8c4c848f00fc5a64233807e2e020dfc03f16d1035e01f8d66818b00fc3bd4087a242172c8e44073848e220c06280732e3229fc06b80d9032a021c042802904660b6413741a7834e06cc0df90e0834f44840d390f2848f0314a608073048e095c1fe815f071609be950819484af0bdc9214247848e095c06294c100e64b841638027032a056c16c8134848f00fc06294c1048d095e01f80c52982490c123c4031736145c0cd412b88d604aa0ebc31b2ea9038612b8afe809f013c1ee81d929824eb42c4819a809f02f417f89cd05b60d3c1c780b7009e07644ea8a85031219dc40c96c4809f0b541b480bd05fe273416d834f07ba08541c5838f016e0c8c53181d90b6e275458c8fd50312061c53582492d8a110c40c83f1083e09bc0eb80e1070e091c7c38a790bb6013c144814b125e2592123c2471fa909d637b829712dd09be13a826f0c8619245714287a722521c2f64285850e0bac7ce82851f250bae145828922a10a1e8af9197050e3e9a174c04b29dd00feb4c803e85cf1b641a386fc82c718fc324816285a318fc32494f71695058e0b1852c85330a644f4912d09da414a112c22519fe16b469342cf94d24eb40eb41eb89b64dbc159848103d50b361c583110f320f74b9742cb85360cea160c7550636047417342a98daa030c0cd819d03a200940ea80712e6e2ab424f846300a2081c1049662853327a427584f320a90a362ed89d084b732b488d424f86aa092e85c86d50186097c21e84dc83ef16c461c41b988da11ac23f4165806200bc185877a826f2b540e381b31fdd0496447838882170a6c129848506760a64388848b176d02860c28a6a807f0e9490d803f02160284368935b06da1dd447e40a18da20284920832b274a1fbc8cd935b09e21cfc3ba8d571b4e) (ReplayFast.packedGroup 6 0x9041978381111a21a41e682dd06ce001c140801503be073411082bb254a07ca04fc0ab04820fc4001832f0b422f8202ac3d7022e027c0c5817f08f60154b3a85090ac901562db83df07e200944ad8a51027e0154a83400190c24cfc197828b000202ba00dc3f100360fc43f980250362402c43f800f014606520b3c15500720cc409696690a522f8201fc03f01d5052e1d080ea81bb0cc4276812c8147056c137401ba17e06a40d0900b10fe43a2003c15500760cbc1c0888f10c207e4a4780072cd2037c0728015a01a003c7cc400b84fa02ac1f88003004a028c43f828f001642f4883814b00760cbc1208381111e210c43081ff291e17f488480151112287a00ac87f07e200947ff8365002a03740c38f90802b0bf405583f107d20094b34844500ea059c8a0821108960054899400b851e028c43f82fd05f609f405583f100060f7c0128155052604443f981872df25c7c00d8add0312002c0e7885910b64cfc4488295065e597a14ad00b2cee3e5a005c5b714a2256c936879b0016146a149c28f014621fc13e80ab07e2000c012815505260cbc1208381111e21840fc80112a46287a149c2af217d0a3e1f880a310fe0d9413e80ab00060fa401287f306ce56ac57581fd02aa0a3c805906901be00e4198812d2cd22f84222852900ea05848b8428f865e0e04447884310c20a3a0fed1072212416451181fd291d028e3f982fb05de09f405583f1000600941498a432bfa034c05195a0852756ac1b3800502aa20745758381111e210c430828f20d220fc874428f83f2523c008962920d9001682c90e7000a441a13cc0252d5502ae1f483f1004a447c05581b110fe406a131c253059507c60f88ffe84af16c418e425588362b5a119c6f906e5087e9d680728423447c8a08a0f228907ae2b98822829f16841d24149970e0954198901722fe0ac48c8411584662d541e28b4282270cfc11983c304ad02b64228262813b0eb4179409985ae4892040c32928322ebc1e3800300ff04546b48329043e206421986b900fe026466987cd28322ebc13283c7085a251449f9251010203ac184809d2ab605bc1e680ad1b7207ac00b931d029237ba056c11528322ebc04c8cd306520204075881908661ae413281710139020604c8cd306520454a0c8baf078e087c216894710e609946b4881908661ae40ec807f010205bc0cd80ad02260a52040c329078e099438683cd01010456194881908661ae40ec807f0132334c60d8019175e4114061819b02de04440a7824f01d5026640c807f0ad236e497b817502f204541ec943327be0c7c3a08033116e0264b9a8de8822b20642198019116e2eba06bc0d70229018618881d90fe64fec071821b03ca018410842639b1616c469042378f06061477a421bacf21b540618035077103fe3ec838f01fd07c681f85cb207507be2c38a66836f08ec5f0404f8fe60e2c3ee8589049e038c93b80b706221f64b5784bf05b20dd43a3804e831f0aacb2c8901275a521c4ae41278032049c65b85ab16cd049e00c8361167230045ad83e501d6088c00b84bf057216cc5d7407f8a2e0dca02fc23b05d100fe1e483c30695006602f801904c61b7417086bb0df201fc194812701d652541e496a315365f341478de9128e334c0f6890f28d24bdc27c87010d3e09ec13c81c1000605d431f84b30c2e00cc28b803e824f0ca410a87f319a6087c0f682a080ff049c35d818f036e0d2c03f80eb0446078e19e85ab06b501fe1e185a10b5a01fc1f1833d08de4dba0dbcc010b5a0cf20c7c3d50ef206dc07583c9031d06de11184d9034f16b4658418f84c61b7417086bb246e1d9cb51894725820a3c439887b121e1e140f88293057613e40c787008033017c00c8c1a81030e2c92287f280bf1aec1ef805f07c6020419581a701d65b942968265013a05bc2ca8bf30f062f642cb8016834f1e5425740d7875e1052040c79507be020406b838b27f61b5c44185ea81af03ac1e183c901ad063e1c283530cb902061ef88830101044e0f687f28103044c04082e107be017c1f186bb01d6035c54d8947121e08dcb728c8a81af5b941a5408187be017c1f18081022603ac06b82e10d76143c4a3890f046e3382089c79507be063a040c79507be020408980eb031f4fec2f587f282270f3caad889d10f65f1c1ad408185c2098c3b2828f03da1fcc1f280ea803316d45ec401786ae005c00c8d8f031e328c00480191b1e1b94677401796fe00646c78113031e328c1ab808102de07bc00b84330d720c345f481b707ba0dcc0ec81a6802f063c65180191b1e0d5c07587a50226005c6bf86bd061a2fa41ee96b6802f00646c7818f1946005c1e8941917d1005e0c78ca30032363c1ab83090226086c3c28d830dd65dd400b8be91a6235bc2ba875881032dfc0f78113031e328c1ab80eb0f4a0c24040809d076a1ae498a843312961f8c698857503c65df46b74081831e328c00c8d8f06ae03ac18487a502261a241e983b08033063c6518357003205bc040880908661ae415481ef0e6203ac0a78be885530d5c040880908661ae400c816f031e328c132809d054f13440754113831e328c1ab83c5078e0a9a040c18f19460d5c04081b6803300646b781130b2233ba0dbc18f19460d5c0f781b701d5044e0c78ca306ae0f8c405858901020aa45bf40198032)))) (q (q (ReplayFast.packedGroup 6 0xae18d97190b660baa011d3cd005600c43a095a50d3e5ba200ac3130b5e0c6a008c7930ffe1bd403993ad001f005489081c71fe50036000802500e600340078583008a2064278870907ee5f0417b8301000200bc011801102ed00be08b811f0e860dbc244955480471b1c0bf8a07014d004600683f700021e6c01782f7008a0c7ca3482d7038656dc073400f808a003440c84f10e320fdcbe086c705ee0c0c000802512b6579c06988a70b76076c0cc879b005e05fc18f946905ae0c2c062400d801e009413c8045001a13d2007c001004a09e4080804509e21b1c17b8303001e0044054869d0046119424d818b08e90036262800c804713140f38a50802b06cc6bd401180020094187959a801f0c04181800102ca1c54080400d85ee0004012821f06020c0c0808041028d002e01f814a800f2c647ea8331046900162ba814480032b4c000800506ce094c1f883df07d2009400383dd0016003429b816107ae0d8c0688351001e045cb3a94e10a120bfc00882fb05fa0a7403a80f908da0314a8a82030dee09d417682c8802300041f8800307be56bc1bf8a570e66053a007c00107e20f7c012819504c609e40da400d815600941f8800d22820564000800506ce442411d800306ca001c1f481bd21ce003c82c8039066204b406e8381300a450c447818b197a3e4410892ff0d15003e8a0815906ca56240ad818709fe062465e8f91174e00dc2a58109227601ec8a2400d8362001a005c1b11d6d001e1ee802507e200047ff8e3f000e0044055800506ce403411d815506ca094c001800b01a214dc0068fcb207640d401c83311789002e0128fff1c7e004411d815506ca094c81f81671f96056c0058f7b006e008c081927d060a014400790430df2111481a86210029008e81f8fff06ca40ec0f8845526ad002e0128fff1c7e00441b2825301f6002c0c98051004617b4222803d26ad004665e800b1471003628694e1097e00b4ad7400781560fc40128fff02aa0d94002800104a6000c13e82fb053632f47bd8367201a08ec003903513de40fc0078fcb0662270c00694e30a5e0492007ce3f2b1214440a6400781560fc4000800506ce403411d829b1ef6009465e82fd04fa3ffc0aa8003000e3f2c19894e3111e0d944e18389089a111c3ce904329ca40b2003c3f100020a6c7bd8037004a32f413e80ab1ffe055471f8365000a03440ad8367207e4034225823b000e4d5c821807b03e1001e01b8bd52cce20d46e7400587e2009400282fb05de0ce2002c3dd248602ac1f88007001e430411d804d004a42f40028f8901ca00dc6388fe10022128200ac7a311dd004600383dd00020fc41f4801521ae49f486e801108b24362008c01521ae094c1ed801118a2271a00ace7d08ae113c86e90d300ce26b2008ce7d04a6040c93e830521ba1c2c20c845321a5003e1f8802500ae2742003c3dd000202ac1f88025000e003c12480110bd649dc0d089d110fe016433190fe802302ac007823b07e2009458883f10156003c11d83dd04924634775800104a603d418295090e0e0292007c3f101560004008931b06460fa4581800707ba094c0d48015001e0c1200ac02501b603d40818be11486005451e4011800e012c1ee8005004a0fc40558c710002094c001800f136a25bc18289af01b6040c0b481a902e6290c51e8a1f006e00440e780158b920432008cc7110b621744f680c9144e1844816400f86060f741f880250671001e1ee8005004a0fc40558c71248600941f88f91006e3adc00080ab07d232f4003800f049208ec8a2910903ca56a493b836900ce31441418470801f00941f88f91006e32f4003913b1ffe02540258001001e45140088449089e44cc898840929a5004601b837c801f00941f8913b1f223ffc65e8037015627b423e40078096000412980ab07e2000c1f48025020649f41829145049205a482c81db22824eac22c929a800b0f74afe800104c6001405583f10006001c007818b030e004493e800b09161cec98f4011804a28e4a4685eb045a287c51e8b110b920cc40db400f804a290a005d27d0215001e02283f107d2009498d8b0303b62bbc0c9813309e2140c5284005804a0fc485e83dd2bfa2bdc000826301560fc400183e9004a41645fd81070e2e092411d91452212198c2f5400181560fc40018025000e441c19783e9001e0d3482c800b002a01a403680011f22111412083d7070200140969523111e062c0828011020e21848a197d303f642f427985fd00aa44c41d2840b2735003e012800707e202ac00a806900da00047c8803b030e003cad58a4280770fa436b4001a20e0904001832f00020cca00ac3e90dae005200dc6f906750056055802507e2001c883824100060cbc01d800b07be0fa41ee83d706fe00541458f91001e0d947ff801b2cd2031c1b6851f0a59006e0a88c712b56416200ac003220e090419783cd048e25b400d9109002a523c13f863f10c21e14976888f12a60e041c188f902b2128a00dc3dd0482000c197803b06ce31c4b3480db067100568a291070482000c197910903fa523c13f88610c42223c8998381070631c41a493aa800f02ac00d824107e2000c197815500160f7c01283dd07ae1fcc1c0837f111e210c04f806901da039406f8007002a290c0b98fe1030e1b1450f401590fe4e44516400782aa) (q (ReplayFast.packedGroup 6 0xbc37081dd133100be0ec868c803707641e6801b06325dda00dc3cd020201bc45b947707fa029405385170452298497b801b005e040c10a96fb0bc9018663183fc80bb018406240578e0a51c405383fc80930f5c04c404780de0034b60400783b25abc0034029901613f2003c007005201b403484e300de00ea014c04700920acc014800724a6007c1e689d502fa15fc58784b300ba179c0d2880b1062000440b83ed00ae0b3c58c8fd5048a037411a818701ea0a2403d8091053e2ab4bfa81d68123049c1bf87a3019101ee15b820103da0814093823911fd017602482b30052001c92980470519001e2bf85e50bd20124159802d0052011c2db80d9003e000440b806f07da015c1678007150a06e453886230121001e7ea86fb14da0e1c19196f9000d01262bf8049056600a406a80f70bd2179440b85528093011c1ee801e808f562402383cd06ba15fc15996c7005200b40a196ed011a022c042836b06ce17942f3843b01aa12cc405807b043a205c0378001016e067c9b990450916124439f80490c7e18ec92580af01f6085c6ad842f03920522024c83100920dfc064800a80930174024407b87ba011a024c09d01b62a740fb4047ab120acc01681432dda057c1598029010a03542bf96c7011a10ec2f385e5011614c43ec85b7102e01bc05b937308f61cfc3a3804705461cdc0f4822f00f602440d1841904b20efc30d80a701f6012409b812701fe0e1c05a8659161206bc4ab40ff853225644d940fba0f6356c80c81b12239032ea09801e803b08ac07f80fb05aa03e400e80cb066a182c2a6832c81f7041c11580fa820f041c06583df003a03e467385250a6213c42bb8883129233e2083c595045613c2065c22b019603fe2ca84f0819703fc16a80cb0b3e0d0207fc0cb01f2007407f8cc509e215dc4a4854d19f103fe06580fb8b3e13c207cd6e503c61ae407c80fb07c60ab449280ff020e2fccbe6891901d5041e00c85ab19c22d9c01f824301d503fe1438cb081f716542cf8cfc81f303e40f186b92dca32c407d8bf32f9a0a9a07dd419002e169c5c69719003103e62d3801681eb3e1c0d681b11ee5037e3ad8324813b02741d68256803f037c00f8fd9036242ca079c203061503b6a6089da81cb0f7c00740e188462b2c070409381260cda070d5852161037e00f81b3038e3f3a06dccd70b663392069c13304bd0336169826d289d032617386b90d7616d40df4061862a0c7c03083210615018636695e7063e0eec0ba830a802b018400a400d801a0052058c6f90255015602a8014815f1be420f40ad97460052055c4cb002902a637c8940814f1be44da40a58df225ba051caef0029027ebe08014812b033400a40918df219fa03ec6c7002901ee37c86f680df206400a406d899e0052034c4cd0029019e20194130d19018600688192ddd016e00c8b3880b31624127401f838a007a02bc2c100f9015600680b0807b09740b24031827a050a00ac03d045600540fa8595006100f601e85ad006101361c582de8097205c01d40458d9a08140374041863e1024478817500b500f600a8d64806300c4bcb8015003900c600a8031045634bc2d98d64807307641c5803a806300e40fa8015802a00c42bb803d0082011402580551b16135429180b7009a048c5d586c1078e1f9202ac045007a010402a817117f236d202ac04b008a00f40188041002a15dc2db838b062201345d583c70b2a2f440e08db5079a03fcac5404d802a00c401e804b07161b5c0f680450aee16dcb3c8de510a6104cbe481ea8097011401e8015006215dc0208c7916e6305c01f8db50fb20c241e285b70eca012c1e6804d175609944318945127e49441da816f27e254e40238d8b04625dac913404d85de07041d485550f1e0e5c0e8818d032209b4070822701e60242025c045007a0054018857700822dcc60b83090eca0784a0c8baa808b16840184041806216dc01e83c103d500f6b7280310b2a15ac01e8793280600c42cf80150aee035c6188b7317ad00f601880398b36167c6764031807208ac0184039807202b2011d2470c1e484411887770de6008a01cc79b007200c40ec803d07165abc10a87dd0076145c0208043195e01141278b8a808b00543bc800917e21b7c1668da8808300c40ec838b0076145c10a80150b5a333c0b8806104360f343868baa807b00f401c85ad19ed00fe0b8857d078a0c243448687076a2284b75403d807200c401e96af1b6900f601e8c010b6a33ea01ec03f00820f4c01e404189fe00c464b8cae807f00c4b578c54807b00c4b578031002a0f140ec803d17164bf482294192b562fc49d68cfb019e3fc47f9403d8612249c00a403b880a00040804039819600c601884f1006f0f7ca1e40319ba600e4630803b17fa1fcc00a803719761de45cb86e704ce0f4401887cd03da08346df85f10d7a4fac4298947127e104c48a88e124324944be48d0b1b2e1cbc2b0403b80723184278831107ba144c07f85ad1b2d00e601b8cbb006200541e2941d127e494401c855b172d00e600a803719760f14018941d127e092ca29403789e20e9c0e9824c806315bc00a85751b2e229c6bb85b11a0d00aeba2851a802b00540878296802b005401596af068d00ae2cf8312802b00ac00a82ea805700ac17a83df062614c418d943d077a5b9416d851d031d) (ReplayFast.packedGroup 6 0x8403b80b1190a018a010c011003600cc011805300a20f740268327017e174c49f9251128a23e44a3890f1e0a008406291f9006e01b2029c63f29ee036201bc0a7190a0182010c01b017e0f7435c96af006e01cc05980670db600840358068806f099401b8309190a512402e4037812200dc312807c8067020404c402380220f74026801b017e008c01980110d9a0f740268075072a2d440294075802216241ee81d900ea03b48de819a80eb00442c483dd03b2067c032d4c101c100ceb57858900360764ad581412fa5008e008805107ba013419386cd0b12008c220806500e200cc0294071809207641c9839504be11fa032d7350e7e1b8a029c48906de56a405440338b120f740268023003602fc2e98947120e0764ac48053006602ec0cb817b016900ce1ee82a3060e0dc410c822700665d4409d80a5015e054c03240538192006c1ee804d017e174c4a288f9128e243c2c486b903b21df400395590c92021c2d580a4809b162405b804d0fe50146008800701a9013616c80e324ed011600380108077038c47f40358fba02f40ec86cd005a18fcbd884b3008a579c15b95a3017100b636680bd04e2185c05d95e70416034c0cf402597e6022408d942a8027076400d8589018641140cd81112b5646f404293bb0025007e061856f003e022c047800f116e0be40388209004a04d40cf825501420672012c6d501862ab4213849e803f030c2b7801f005a00d4012819f0222066a012c6d5018607540128051155a109424f403583a200d2016c01f005a030c007856f0106084c0128071006b04bc0cf401f818615bc00f8025033e003401d800f026a023415286d5018600d201dd4190186003c2b781d9208a066cad58111237a022c00f8001019500d623c84c32bce03ca00fc6d50186003c2b78aad04aa0eac041401381862a2400f800104a9003e2b7804d0ade003c06186d5087a004c099813100e2055c26e8345040e014405581d501ae00ea009c6d5018615e40cf81d103aa00940289737155a2f1a007c0db0ade0e7c00780c30daa00d400984e90339004e1cf82010fba055c00786d50186014c24f840b017a04cc0388075068648b435782510f1a004a06dc4070446004a001c00310d9036600196f681af000c119407f800601fa040c0030101010e001804281ab000c11240c980062aa2062c003058901960018064817f000c1bf40b58006072a059c003131d02c60018b5c815f000c6c240a78006313a052c0031a35027e0018c8e813b000c60d40998006334a04bc0031775024e0018cb48123000c62d408980062fda043c0031b5d01f60018c3680f7000c63a4077800630a2039c00316d501b60018b8280d3000c5d440678006264a031c003199501860018d8080bb000c6d34037800631ba017c003188900ae0018b7a8053000c64d401d80062f92009c00312b500460018a0500065e5c4ad400f873e083494b8671069a19bc099805100ea02fa001c09f0052000c1ef8011002600a40074011806e00440789394802300dc40580112dca4eb49ca94ed0112021401798151512604c082811f023a044400e87930055007640280f9101600440098029087600740d9816a805f004c014802f2f52472489181bb0356432a01bc01300e5007686491c92396471c8428087198a115451540119576004c01483df0021004e0148063005209ac441943d004a07443eb80370f2a5c6420a94870d2e1a9c00e8abb058651c4ac1811901ce00b4009808f241e5a1c09380b30a75007611b801c806f00a404987af012d00a606b8028803b50f400e4029805200dc1158138806f00dc00e402980525b9402e80370ab2007202ed797076d015e54f839880535b94025859b0051012e025811280535b941d281d90051012e08a83c9078e308a024c0491576072a024c0071576256a011c3dd004501060ec804a806301f424e402faf2e4dcc25987470d06160c01784f10a0e060ca8287ff07e61fda017cabb0b064fe434184e10e8e1d5439f96e5253a00bc0c19817030e16ec0728c3506a20e92017c47b093a04a424c401ba5ee006c1eb804103b201a200dc1170062006c0ae84210302060c01283d703b2300418a81d528d2061418f803300ee1ac41eb831f06324f7c10a88b7002a545c20884e300a2155c25382292b520bc414280e906ee33ac075401b842a006c01795ab146d00be01883d7116e0c649ef802f013201240c5805c8093006c018811707ae0c6445b87db27be0c7ca34802f0b1209ec03b8049029a067a024d4690d6209ec1eb831f00ee00cc208879b06324f7c07e81c309c60182020c17d2dca281200dd6e5003500c645b8215124256a41cb845b0a8a0f5c18c80152dca1f6c9ef831f28d24adc13d95ab01d200c40128183050a2d1c2d08b4e80631e3c1cb8117005e018409f807700625182017c0570e0a00341fe4015adca005400dcc01140900560ec8015003651dc1e68073005e11fc27b8afd102e007c45b831f02f202c402b8319042a51a4024879b00ee0184612869f0a2a010430c80c4805f0f340399477005e019c1e68069803e51dc10f4067902e176c28b83cd00e6045cb3a850904e6031418f8179061500be1e68066802b0f3400a401b879a0c7c00d9477005e0fe4039817900d2007c382811706be4adc31e4069879a087a017d477079a))) (q (ReplayFast.packedGroup 5 0x1a52007c00b00a200440018001000a001c4a988f912aa243c35c801b055607640b183dd182615440904007803650ac2da83d30b5a001c64040058036000c36c80510022001400485b3002e5abc0d340058016006c001805100222d6c1e9800512a2208434085d327d203ac2d6804f001d002e000801b00061b6402887650eb6037c193826917da00245bb400180a200043b2875b01be0c9c00c967916ed00060018051002a0f54002895110424fa400f8011002a004c000804d00a21ae400a801305ba000c1ea800512aa254441085d30022006c00593e90ade1b6443d801d004651bc02b401d87aa5f342a08a46802b000c0288015000a254441085d327d2006c001801500a21ae4296801f0a3e016c00e83110905005600a83d30a5900762b780030db20144008852d00120f1400f803b1665004e001805107aa00144a8882127d2004c00f801c80431b6404d865b0ddd004e001805107aa00144a888210ba64fa4009877f12a623e44aa890f10f621cc36c86b9002207642db923705220b8448b8a2909f20af4380823d018e18fc32c81ef221e3a8447b910b2cd232ac02f8a5501a242b200ec05100060f54002895110424fa42b786b90022006c00e97cd148d007600d805100060f5400289511042174c9f480130ade2554487887b0022007432788ff0042038c011cb3d04ce506c02b40218c9e23fc32c865b0c7e000c3bf83d5000a254c47c80110b6e0b9437d802112da25a411f802100a2000c1ea800512a220842e9801103b20d642d68b452d5e2cfc024804b00e2033c12d852527223fe2010c05100060f54002895110424fa42b78955121e1ae400881d9017a00d401693bf073a0e6c013807902a603041dc401da7d215bc1ea86b918265ec4377820f05ca0b8c0ac8455003a0c44241803a803b25b44b49668802700640018051003601142d6800f971a32c40078276800b000c00885b5285616b40038cfc8007014435c8011003600840018099013a01fcbe6803901d5000e01080510022004c1c587dd00b21fcc0f6875b000a000c00e804f008500763f981ed0072145c0b8804d01c60f3400e40038056000c150401d8e1a15d40a288fe800b1fcc0f680390a2e006c014804f01c6010c0028062802701443ad801b002602fc2e9893f24a2486401086b90022001c0128023005e0074be68028804b008400d80510d72024401297cd0125008e05f85ab013e00fca3680968027008400880070025008600d8051002207641ee80330eb6008492382ef019a0ff410c837b07160d7cb70826100f6321c1e280648043004400d803307ba014402680bf064e174c4a38f050046) (q (ReplayFast.packedGroup 2 0x5b40514005802216240088001001a01bc001825d012a02b40ec85ed007a0004060803080070044023800180020e5c00080410021000600094190006000400883dd0099000e00180050efe002c00086d900a21ae4008800712aa254c48788f9001e00241e987d5004225a44b682d10dfa304c09084a301de) (ReplayFast.packedGroup 0 0x2004402a8011000201bc0ec8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38409 : (runProg 6 (evenMask 217) (s38409,get4 s38409 0) p38409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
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
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h47 h64 h78 h91 h94 h96 h102 h103 h106
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38409 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z3294 96),Z6946,(R u1 Z4 1)⟩,⟨Z895,Z4393,(R Z7826 u64 64),Z895⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5296,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2581,Z5970,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z166 68),Z3548,Z7126,(R u68 Z166 68)⟩,⟨Z1081,Z4606,Z1081,Z1081⟩,⟨(R u117 Z1917 117),(R Z5534 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2718,Z6238,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z378 68),Z3784,Z7400,(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),Z4696,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u47 Z2194 47),(R Z5731 u103 103),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z2883 u64 64),Z6486,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4169,Z7586,(R u78 Z679 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5163,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u102 Z2382 102),Z5806,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u57 Z3001 57),(R Z6738 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3331,(R Z6999 u94 94),(R u65 Z25 65)⟩,⟨(R Z941 u27 27),(R Z4524 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u102 Z1739 102),(R Z5330 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2623,Z6038,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3596,Z7176,(R u65 Z212 65)⟩,⟨(R Z1124 u94 94),Z4637,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z1976 102),Z5555,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2742 117),Z6304,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,Z3829,(R Z7444 u94 94),Z436⟩,⟨(R u121 Z1280 121),Z4722,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5749 u103 103),Z2242,Z2242⟩,⟨Z2909,(R Z6546 u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u15 Z706 15),(R Z4214 u106 106),(R Z7648 u94 94),(R u15 Z706 15)⟩,⟨Z1436,Z5180,Z1436,Z1436⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5824,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3068,(R Z6828 u64 64),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3412,(R Z7033 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4548 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1816 u103 103),(R Z5379 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2667,Z6102,Z2667,Z2667⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3690,(R Z7226 u64 64),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1156,Z4655,Z1156,Z1156⟩,⟨(R Z2056 u38 38),Z5571,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2762 53),(R Z6362 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3874,(R Z7482 u64 64),(R u91 Z535 91)⟩,⟨Z1317,(R Z5078 u106 106),Z1317,Z1317⟩,⟨Z2274,(R Z5767 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2934 121),(R Z6600 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4246,Z7723,(R u15 Z722 15)⟩,⟨Z1499,Z5227,Z1499,Z1499⟩,⟨(R u47 Z2461 47),Z5840,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3099,Z6884,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3489,Z7087,(R u4 Z149 4)⟩,⟨Z1023,(R Z4574 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5399,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,Z6170,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z340 4),Z3733,(R Z7297 u94 94),(R u4 Z340 4)⟩,⟨Z1186,Z4676,Z1186,Z1186⟩,⟨(R u121 Z2126 121),(R (R Z5714 u103 103) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),Z6426,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3959,(R Z7527 u94 94),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R Z5140 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2310 47),(R Z5783 u106 106),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u57 Z2950 57),(R Z6670 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4290,(R (R Z7765 u64 64) u94 94),(R u1 Z817 1)⟩,⟨(R u96 Z1588 96),(R Z5271 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2500,Z5856,Z2500,Z2500⟩,⟨(R Z3180 u64 64),(R Z6916 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3299 96),Z6957,(R u1 Z11 1)⟩,⟨Z903,Z4408,(R Z7839 u64 64),Z903⟩,⟨(R u65 Z1689 65),Z5300,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z5986,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z170 68),Z3568,(R Z7132 u94 94),(R u68 Z170 68)⟩,⟨Z1090,Z4613,Z1090,Z1090⟩,⟨(R u102 Z1962 102),(R Z5538 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2725 53),(R Z6254 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3793,(R Z7422 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z4701,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,(R Z5735 u103 103),Z2219,Z2219⟩,⟨Z2894,(R Z6496 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z685 78),Z4177,(R Z7617 u64 64),(R u78 Z685 78)⟩,⟨(R Z1420 u32 32),Z5167,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u102 (R u78 Z2389 78) 102),Z5812,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 Z3026 121),(R Z6763 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,Z7009,(R u65 Z29 65)⟩,⟨(R u91 Z952 91),(R Z4530 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2639,Z6054,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z219 65),Z3632,(R Z7187 u64 64),(R u65 Z219 65)⟩,⟨(R Z1128 u94 94),Z4641,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z1982 47),Z5559,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2747 117),Z6318,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3837,Z7456,(R Z462 u14 14)⟩,⟨Z1293,Z4728,Z1293,Z1293⟩,⟨Z2253,(R Z5753 u106 106),Z2253,Z2253⟩,⟨(R u57 Z2917 57),(R Z6556 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4222,(R Z7659 u64 64),(R u15 Z710 15)⟩,⟨Z1450,Z5186,Z1450,Z1450⟩,⟨(R u47 Z2415 47),Z5828,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3075 u64 64),(R Z6843 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3418,Z7068,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4552 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z5383,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z290 15),Z3696,(R Z7248 u94 94),(R u15 Z290 15)⟩,⟨Z1162,Z4659,Z1162,Z1162⟩,⟨(R u102 Z2071 102),Z5575,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2783 117),Z6378,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3878,Z7499,(R u4 Z551 4)⟩,⟨Z1330,Z5082,Z1330,Z1330⟩,⟨Z2285,(R Z5771 u106 106),Z2285,Z2285⟩,⟨(R u121 Z2938 121),Z6614,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,(R Z4269 u103 103),(R Z7735 u94 94),Z758⟩,⟨Z1518,Z5234,Z1518,Z1518⟩,⟨Z2469,Z5844,Z2469,Z2469⟩,⟨Z3103,Z6899,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3498,(R Z7094 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4584 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),Z5403,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,Z6186,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z347 4),Z3743,(R Z7319 u64 64),(R u4 Z347 4)⟩,⟨Z1205,Z4680,Z1205,Z1205⟩,⟨Z2145,(R Z5718 u103 103),Z2145,Z2145⟩,⟨(R u53 Z2822 53),(R Z6446 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4125,(R Z7538 u64 64),(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R Z5146 u103 103),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2345 u111 111),(R Z5787 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 Z2954 57),(R Z6686 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4296,(R Z7786 u64 64),(R u65 Z849 65)⟩,⟨(R u96 Z1637 96),Z5282,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2504 u111 111),Z5861,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3205,Z6923,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3306 96),Z6973,(R u1 Z15 1)⟩,⟨Z913,Z4417,Z913,Z913⟩,⟨Z1706,Z5304,Z1706,Z1706⟩,⟨Z2602,Z6002,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3583,Z7143,(R u68 Z174 68)⟩,⟨Z1099,Z4620,Z1099,Z1099⟩,⟨(R u102 Z1966 102),(R Z5542 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2732 53),Z6270,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3801,Z7429,(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4706,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,(R Z5739 u103 103),Z2230,Z2230⟩,⟨Z2901,Z6510,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z693 78),Z4186,Z7639,(R u78 Z693 78)⟩,⟨(R u91 Z1424 91),Z5171,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2403 47),Z5816,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 Z3036 121),(R Z6792 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7018,(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R Z4537 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,(R Z5369 u103 103),Z1787,Z1787⟩,⟨Z2649,Z6070,Z2649,Z2649⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3639,(R Z7192 u94 94),(R (R Z250 u14 14) u38 38)⟩,⟨Z1135,Z4646,Z1135,Z1135⟩,⟨(R u47 Z1995 47),Z5563,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2751 117),Z6334,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3858,(R Z7467 u64 64),(R u78 Z472 78)⟩,⟨Z1300,Z4732,Z1300,Z1300⟩,⟨Z2258,(R Z5758 u106 106),Z2258,Z2258⟩,⟨(R u57 Z2922 57),(R (R Z6565 u64 64) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4236,(R Z7695 u94 94),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨(R u47 (R u15 Z2419 15) 47),Z5832,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3088,Z6859,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3425,Z7073,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4562 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z5390,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6133,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3713,(R Z7264 u64 64),Z304⟩,⟨Z1176,Z4665,Z1176,Z1176⟩,⟨(R Z2081 u103 103),Z5584,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6398 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3882,Z7503,(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),(R Z5104 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2291 u106 106),(R Z5775 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2942 121),Z6634,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4274 u106 106),(R Z7743 u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1568,(R Z5261 u103 103),Z1568,Z1568⟩,⟨Z2492,Z5848,Z2492,Z2492⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6904,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,Z7113,(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),Z4589,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z5408,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2707,Z6206,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z361 68),Z3762,(R Z7352 u64 64),(R u68 Z361 68)⟩,⟨Z1212,Z4685,Z1212,Z1212⟩,⟨Z2152,(R Z5723 u103 103),Z2152,Z2152⟩,⟨(R u117 Z2843 117),(R Z6454 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4146 u103 103),(R Z7560 u64 64),(R u15 Z615 15)⟩,⟨(R u91 Z1389 91),(R Z5150 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2349,Z5794,Z2349,Z2349⟩,⟨(R u121 Z2974 121),(R Z6710 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z875,Z4303,(R Z7793 u64 64),Z875⟩,⟨(R u96 Z1641 96),Z5288,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5868,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3209 u94 94),Z6935,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3310 96),Z6990,(R u65 Z21 65)⟩,⟨Z917,(R Z4517 u103 103),Z917,Z917⟩,⟨(R Z1734 u38 38),Z5310,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2609,(R Z6026 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z182 1),Z3591,(R Z7162 u64 64),(R u1 Z182 1)⟩,⟨Z1105,Z4628,Z1105,Z1105⟩,⟨(R u102 Z1972 102),(R Z5548 u106 106),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2738 117),(R Z6290 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3823,Z7435,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4718,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2238 u111 111),(R Z5745 u103 103),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2905,(R Z6530 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4209 u103 103),(R Z7644 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u91 Z1430 91),Z5175,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2407 47),Z5820,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6817 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3378,Z7023,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4542 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z5373 u106 106),Z1805,Z1805⟩,⟨Z2662,Z6086,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z262 78),Z3645,Z7198,(R u78 Z262 78)⟩,⟨Z1152,Z4650,Z1152,Z1152⟩,⟨Z2047,Z5567,Z2047,Z2047⟩,⟨(R u53 Z2755 53),Z6350,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3862,Z7477,(R Z517 u27 27)⟩,⟨Z1311,Z5070,Z1311,Z1311⟩,⟨Z2266,(R Z5763 u106 106),Z2266,Z2266⟩,⟨(R u121 Z2930 121),Z6578,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4241,(R Z7704 u64 64),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z1495 u94 94),Z5206,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u47 Z2455 47),Z5836,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3095,(R Z6868 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3470,(R Z7081 u64 64),(R u4 Z143 4)⟩,⟨(R u68 Z1013 68),(R Z4568 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z5395,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z6150,Z2683,Z2683⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3727,(R Z7286 u64 64),(R (R Z333 u79 79) u103 103)⟩,⟨Z1180,Z4671,Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R (R Z5709 u103 103) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),(R Z6410 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3934 u106 106),Z7518,(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),Z5108,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,(R Z5779 u106 106),Z2295,Z2295⟩,⟨Z2946,(R Z6652 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4285,(R (R Z7758 u64 64) u94 94),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1581 96),(R Z5265 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2496,Z5852,Z2496,Z2496⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6908,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,Z7119,(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),Z4597,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5414,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2714,Z6226,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z371 68),Z3778,Z7365,(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),Z4691,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2160,(R Z5727 u103 103),Z2160,Z2160⟩,⟨Z2859,Z6466,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z633 78),Z4158,(R Z7568 u94 94),(R u78 Z633 78)⟩,⟨(R u91 Z1393 91),(R Z5155 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2370 u14 14) u38 38),Z5799,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R u121 Z2981 121),Z6719,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z885,Z4311,(R Z7817 u64 64),Z885⟩,⟨(R u96 Z1651 96),Z5292,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5954,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3259,Z6941,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3295,Z6948,(R u1 Z8 1)⟩,⟨Z897,Z4398,(R Z7832 u64 64),Z897⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5297,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2582,Z5974,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z167 68),Z3550,(R Z7127 u64 64),(R u68 Z167 68)⟩,⟨Z1082,Z4608,Z1082,Z1082⟩,⟨(R u102 Z1951 102),(R Z5535 u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2721 53),Z6242,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3786,(R Z7401 u94 94),(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),Z4697,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u47 Z2196 47),(R Z5732 u103 103),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z2884 u64 64),(R Z6490 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4172,(R Z7587 u64 64),(R u78 Z680 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5164,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z5808,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u57 Z3002 57),Z6744,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3337,(R (R Z7000 u64 64) u94 94),(R u65 Z26 65)⟩,⟨(R Z942 u27 27),(R Z4526 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u102 Z1744 102),Z5331,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2634,Z6042,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3601,(R Z7178 u94 94),(R u65 Z213 65)⟩,⟨Z1125,Z4638,Z1125,Z1125⟩,⟨Z1978,Z5556,Z1978,Z1978⟩,⟨(R u117 Z2743 117),Z6306,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,Z3830,(R Z7447 u94 94),Z440⟩,⟨Z1288,Z4725,Z1288,Z1288⟩,⟨Z2243,(R Z5750 u103 103),Z2243,Z2243⟩,⟨Z2910,(R Z6549 u94 94),Z2910,Z2910⟩⟩,⟨⟨(R u15 Z707 15),Z4217,(R Z7650 u94 94),(R u15 Z707 15)⟩,⟨(R u96 Z1438 96),Z5182,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2412 47),Z5825,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3072,Z6831,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3413,(R Z7036 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4549 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1817 u103 103),(R Z5380 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2668,Z6106,Z2668,Z2668⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3691,(R Z7228 u94 94),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1158,Z4656,Z1158,Z1158⟩,⟨(R u102 Z2067 102),Z5572,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2780 117),Z6366,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3875,(R Z7485 u64 64),(R Z541 u79 79)⟩,⟨Z1322,Z5079,Z1322,Z1322⟩,⟨Z2275,(R Z5768 u106 106),Z2275,Z2275⟩,⟨(R u121 Z2935 121),Z6602,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4250,Z7725,(R u47 (R u15 Z723 15) 47)⟩,⟨Z1505,Z5229,Z1505,Z1505⟩,⟨(R u47 Z2463 47),Z5841,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3100,Z6886,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3491,Z7090,(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R Z4578 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5400,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z6174,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z341 4),Z3735,Z7298,(R u4 Z341 4)⟩,⟨Z1189,Z4677,Z1189,Z1189⟩,⟨(R u121 Z2128 121),(R (R Z5715 u103 103) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2819 53),Z6430,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3962,(R (R Z7530 u64 64) u94 94),(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),(R Z5141 u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2320,(R Z5784 u106 106),Z2320,Z2320⟩,⟨(R u57 Z2951 57),(R Z6672 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4291,(R (R Z7768 u64 64) u94 94),(R u1 Z819 1)⟩,⟨(R u91 Z1592 91),(R Z5275 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2501 u111 111),Z5857,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨(R Z3181 u64 64),Z6917,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z3300 96),(R Z6958 u64 64),(R u1 Z12 1)⟩,⟨Z905,Z4409,(R Z7842 u64 64),Z905⟩,⟨(R u65 Z1694 65),Z5301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,(R Z5990 u94 94),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z171 68),Z3570,(R Z7133 u94 94),(R u68 Z171 68)⟩,⟨Z1093,Z4617,Z1093,Z1093⟩,⟨(R u102 Z1963 102),(R Z5539 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2726 53),Z6258,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3794,Z7423,(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),Z4702,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2223,(R Z5736 u103 103),Z2223,Z2223⟩,⟨Z2895,Z6497,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z687 78),Z4178,(R Z7622 u64 64),(R u78 Z687 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5168,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u78 Z2390 78),Z5813,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 Z3027 121),(R Z6778 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7014,(R u65 Z30 65)⟩,⟨(R u91 Z954 91),(R Z4532 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1771,(R Z5366 u103 103),Z1771,Z1771⟩,⟨Z2646,Z6058,Z2646,Z2646⟩⟩,⟨⟨Z225,Z3633,Z7189,Z225⟩,⟨Z1129,Z4642,Z1129,Z1129⟩,⟨Z1984,Z5560,Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6322,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z464,Z3839,(R Z7460 u64 64),Z464⟩,⟨Z1294,Z4729,Z1294,Z1294⟩,⟨Z2254,(R Z5754 u106 106),Z2254,Z2254⟩,⟨(R u57 Z2918 57),(R Z6561 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4230,(R Z7688 u94 94),(R u15 Z711 15)⟩,⟨Z1453,Z5189,Z1453,Z1453⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5829,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3076,(R (R Z6847 u64 64) u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3420,Z7070,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4556 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5387,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2674,Z6122,Z2674,Z2674⟩⟩,⟨⟨Z291,Z3707,(R Z7251 u94 94),Z291⟩,⟨Z1163,Z4660,Z1163,Z1163⟩,⟨(R u102 Z2072 102),Z5576,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2784 117),Z6382,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,(R Z7500 u64 64),(R u4 Z554 4)⟩,⟨Z1334,Z5083,Z1334,Z1334⟩,⟨Z2287,(R Z5772 u106 106),Z2287,Z2287⟩,⟨(R u121 Z2939 121),Z6622,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4270 u103 103),(R Z7736 u94 94),(R u15 Z765 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5258 u103 103) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2472,Z5845,Z2472,Z2472⟩,⟨Z3104,(R Z6900 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3500,Z7103,(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R Z4586 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z5404,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z6190,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z351 4),Z3746,(R Z7333 u94 94),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),Z4682,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2147,(R Z5720 u103 103),Z2147,Z2147⟩,⟨(R u117 Z2833 117),(R Z6448 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4126,Z7544,(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),(R Z5147 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2346,(R Z5788 u106 106),Z2346,Z2346⟩,⟨(R u57 Z2955 57),(R Z6688 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4298,Z7787,Z859⟩,⟨(R u96 Z1638 96),Z5284,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2505 u111 111),Z5862,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨(R Z3206 u94 94),(R Z6931 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3307,(R Z6981 u64 64),(R u1 Z17 1)⟩,⟨Z914,Z4418,Z914,Z914⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨Z2606,Z6006,Z2606,Z2606⟩⟩,⟨⟨Z175,Z3585,(R Z7144 u64 64),Z175⟩,⟨Z1100,Z4621,Z1100,Z1100⟩,⟨(R u102 Z1967 102),(R Z5543 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2735 53),Z6274,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3803,Z7432,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z4708,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z5740 u103 103),Z2235,Z2235⟩,⟨Z2902,Z6514,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z696 78),Z4187,Z7641,(R u78 Z696 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5172,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2404 47),Z5817,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u121 Z3037 121),Z6797,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z7020,(R u65 Z34 65)⟩,⟨Z966,(R Z4538 u103 103),Z966,Z966⟩,⟨Z1788,(R Z5370 u103 103),Z1788,Z1788⟩,⟨Z2659,Z6074,Z2659,Z2659⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3641,Z7193,(R (R Z253 u14 14) u38 38)⟩,⟨Z1137,Z4647,Z1137,Z1137⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6342,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3859,(R Z7473 u64 64),(R u78 Z478 78)⟩,⟨Z1302,Z5057,Z1302,Z1302⟩,⟨Z2259,(R Z5759 u106 106),Z2259,Z2259⟩,⟨(R u57 Z2927 57),(R (R Z6566 u64 64) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4237,(R (R Z7696 u64 64) u94 94),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1471,Z5194,Z1471,Z1471⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5833,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3089,Z6861,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3427,Z7074,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4563 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z5392,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,Z6138,Z2679,Z2679⟩⟩,⟨⟨(R Z328 u79 79),Z3715,(R Z7271 u64 64),(R Z328 u79 79)⟩,⟨Z1177,Z4666,Z1177,Z1177⟩,⟨Z2083,Z5585,Z2083,Z2083⟩,⟨(R u117 Z2788 117),(R Z6400 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3883,Z7510,(R u4 Z561 4)⟩,⟨Z1338,(R Z5105 u106 106),Z1338,Z1338⟩,⟨(R Z2292 u106 106),(R Z5776 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2943 121),Z6638,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4275 u106 106),(R Z7744 u94 94),(R u78 Z797 78)⟩,⟨(R u15 Z1569 15),(R Z5262 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2493,Z5849,Z2493,Z2493⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6905,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,Z7114,(R u68 Z159 68)⟩,⟨(R u117 Z1062 117),Z4593,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1887 53),Z5409,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2709,Z6210,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z365 68),Z3763,(R Z7353 u94 94),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),Z4686,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2154,(R Z5724 u103 103),Z2154,Z2154⟩,⟨(R u117 Z2845 117),(R Z6455 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z619,(R Z4149 u106 106),(R Z7563 u64 64),Z619⟩,⟨(R u91 Z1390 91),(R Z5151 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,Z5795,Z2351,Z2351⟩,⟨(R u121 Z2976 121),Z6714,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z877,Z4306,(R Z7796 u64 64),Z877⟩,⟨(R u96 Z1642 96),Z5289,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5870,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3211,(R Z6936 u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3311,(R Z6991 u64 64),(R u65 Z22 65)⟩,⟨Z924,(R Z4518 u103 103),Z924,Z924⟩,⟨(R Z1735 u38 38),Z5311,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2610,(R Z6028 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z186 1),Z3593,(R Z7169 u64 64),(R u1 Z186 1)⟩,⟨Z1114,Z4629,Z1114,Z1114⟩,⟨(R u102 Z1973 102),(R Z5550 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2739 117),Z6294,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3826,Z7438,(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4719,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,(R Z5746 u103 103),Z2239,Z2239⟩,⟨Z2906,(R Z6534 u94 94),Z2906,Z2906⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4210 u103 103),(R Z7645 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1431 96),Z5176,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5821,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6819 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3380,(R Z7026 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4544 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1813 u103 103),(R Z5374 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2663,Z6094,Z2663,Z2663⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3647,Z7200,(R u102 (R u78 Z263 78) 102)⟩,⟨Z1153,Z4651,Z1153,Z1153⟩,⟨(R Z2052 u38 38),Z5568,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2757 53),Z6353,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z522 91),Z3866,(R Z7478 u64 64),(R u91 Z522 91)⟩,⟨Z1312,Z5072,Z1312,Z1312⟩,⟨Z2267,(R Z5764 u106 106),Z2267,Z2267⟩,⟨(R u121 Z2931 121),Z6581,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4242,Z7707,(R u15 Z719 15)⟩,⟨(R Z1496 u94 94),Z5207,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u47 Z2456 47),Z5837,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3096,(R Z6873 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3471,Z7082,(R u4 Z144 4)⟩,⟨(R u68 Z1015 68),(R Z4569 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5396,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z6154,Z2684,Z2684⟩⟩,⟨⟨Z334,Z3729,(R Z7289 u64 64),Z334⟩,⟨Z1181,Z4672,Z1181,Z1181⟩,⟨(R u121 Z2121 121),(R (R Z5710 u103 103) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2809 53),Z6414,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3942,Z7520,(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z5112,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2297 47),(R Z5780 u106 106),(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨(R u57 Z2947 57),Z6654,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4286,(R Z7759 u94 94),(R u96 Z803 96)⟩,⟨(R u96 Z1583 96),(R Z5267 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2497,Z5853,Z2497,Z2497⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6912,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3540,Z7120,(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),Z4600,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5416,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2715,(R Z6230 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3780,(R Z7369 u64 64),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),Z4692,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2161,(R Z5728 u103 103),Z2161,Z2161⟩,⟨Z2878,Z6470,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z634 78),Z4161,Z7576,(R u78 Z634 78)⟩,⟨Z1394,(R Z5156 u106 106),Z1394,Z1394⟩,⟨(R (R Z2372 u14 14) u38 38),Z5800,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R Z2998 u106 106),(R Z6730 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z888,(R Z4380 u103 103),Z7819,Z888⟩,⟨(R u96 Z1652 96),Z5293,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5958,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3260 u111 111),Z6942,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z3297 96),(R Z6949 u94 94),(R u1 Z9 1)⟩,⟨Z899,Z4404,Z7833,Z899⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5298,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2584,Z5978,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z168 68),Z3563,(R Z7128 u94 94),(R u68 Z168 68)⟩,⟨Z1087,Z4609,Z1087,Z1087⟩,⟨(R u102 Z1954 102),(R Z5536 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2722 53),Z6246,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3787,Z7402,Z387⟩,⟨Z1231,Z4698,Z1231,Z1231⟩,⟨Z2198,(R Z5733 u103 103),Z2198,Z2198⟩,⟨(R Z2885 u64 64),(R Z6492 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),Z4174,(R Z7593 u94 94),(R u78 Z682 78)⟩,⟨(R Z1418 u27 27),Z5165,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u78 Z2384 78),Z5810,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3010 57),(R Z6747 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,Z7004,(R u65 Z27 65)⟩,⟨Z947,(R Z4528 u103 103),Z947,Z947⟩,⟨(R u102 Z1750 102),Z5332,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2635,Z6046,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z7179,(R u65 Z214 65)⟩,⟨(R Z1126 u94 94),Z4639,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u47 Z1979 47),Z5557,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2744 117),(R Z6310 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z456,Z3833,(R Z7449 u94 94),Z456⟩,⟨Z1289,Z4726,Z1289,Z1289⟩,⟨Z2245,(R Z5751 u103 103),Z2245,Z2245⟩,⟨Z2911,(R Z6550 u94 94),Z2911,Z2911⟩⟩,⟨⟨(R u15 Z708 15),Z4220,(R (R Z7651 u64 64) u94 94),(R u15 Z708 15)⟩,⟨(R u96 Z1439 96),Z5183,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2413 47),Z5826,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3073 u64 64),(R Z6838 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3415,Z7038,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4550 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R Z5381 u106 106),Z1818,Z1818⟩,⟨Z2669,Z6110,Z2669,Z2669⟩⟩,⟨⟨Z281,Z3692,Z7229,Z281⟩,⟨Z1160,Z4657,Z1160,Z1160⟩,⟨(R u102 Z2068 102),Z5573,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2781 117),Z6370,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z546,Z3876,(R Z7488 u64 64),Z546⟩,⟨Z1328,Z5080,Z1328,Z1328⟩,⟨Z2276,(R Z5769 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2936 121),Z6606,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4252,(R Z7733 u94 94),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1507,Z5231,Z1507,Z1507⟩,⟨Z2465,Z5842,Z2465,Z2465⟩,⟨Z3101,Z6887,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3493,Z7091,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z4579 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5401,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2694,Z6178,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z345 4),Z3739,Z7302,(R u4 Z345 4)⟩,⟨Z1192,Z4678,Z1192,Z1192⟩,⟨Z2138,(R (R Z5716 u103 103) u106 106),Z2138,Z2138⟩,⟨(R u53 Z2820 53),Z6434,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3967,Z7535,(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R Z5142 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2342 u111 111),(R Z5785 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 Z2952 57),Z6674,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4293,(R Z7781 u64 64),(R u65 Z840 65)⟩,⟨Z1594,(R Z5276 u106 106),Z1594,Z1594⟩,⟨(R Z2502 u111 111),Z5859,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨(R Z3182 u64 64),Z6920,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u96 Z3303 96),(R Z6970 u64 64),(R u1 Z13 1)⟩,⟨Z908,Z4412,(R Z7845 u64 64),Z908⟩,⟨(R u65 Z1698 65),Z5302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z5994,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z172 68),Z3581,(R Z7135 u94 94),(R u68 Z172 68)⟩,⟨Z1095,Z4618,Z1095,Z1095⟩,⟨(R u102 Z1964 102),(R Z5540 u103 103),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2728 53),Z6262,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3799,(R Z7424 u94 94),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z4704,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2224,(R Z5737 u103 103),Z2224,Z2224⟩,⟨Z2898,Z6502,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z689 78),Z4182,(R Z7632 u64 64),(R u78 Z689 78)⟩,⟨(R u91 Z1422 91),Z5169,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z5814,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u121 Z3028 121),Z6779,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R Z7015 u64 64),(R u65 Z31 65)⟩,⟨Z956,(R Z4533 u103 103),Z956,Z956⟩,⟨Z1773,(R Z5367 u103 103),Z1773,Z1773⟩,⟨Z2647,(R Z6062 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z228,Z3635,Z7190,Z228⟩,⟨Z1130,Z4644,Z1130,Z1130⟩,⟨(R u47 Z1986 47),Z5561,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2749 117),Z6326,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3841,Z7463,(R Z466 u14 14)⟩,⟨Z1296,Z4730,Z1296,Z1296⟩,⟨Z2255,(R Z5755 u106 106),Z2255,Z2255⟩,⟨(R u57 Z2920 57),(R Z6562 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4233,(R Z7692 u94 94),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1459,Z5190,Z1459,Z1459⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5830,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R Z3078 u64 64),(R Z6855 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3422,Z7071,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4558 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z5388,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2675,Z6126,Z2675,Z2675⟩⟩,⟨⟨Z297,Z3710,(R (R Z7256 u64 64) u94 94),Z297⟩,⟨Z1165,Z4662,Z1165,Z1165⟩,⟨Z2073,Z5582,Z2073,Z2073⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6386,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,Z7501,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5086,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2289 u106 106),(R Z5773 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2940 121),(R Z6626 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4272 u103 103),(R Z7739 u94 94),(R u15 Z767 15)⟩,⟨Z1553,(R Z5259 u103 103),Z1553,Z1553⟩,⟨(R Z2480 u64 64),Z5846,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6901,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,(R Z7106 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z4587 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5405,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,(R Z6194 u94 94),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z352 4),Z3749,Z7334,(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),Z4683,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2149,(R Z5721 u103 103),Z2149,Z2149⟩,⟨(R u117 Z2834 117),Z6450,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4127,Z7550,(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),(R Z5148 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2347 u111 111),Z5789,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 Z2956 57),Z6694,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z864,Z4301,(R Z7790 u64 64),Z864⟩,⟨(R u96 Z1639 96),Z5285,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2506,Z5865,Z2506,Z2506⟩,⟨(R Z3207 u94 94),Z6932,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u96 Z3308 96),Z6985,(R u1 Z18 1)⟩,⟨Z915,(R (R Z4514 u103 103) u106 106),Z915,Z915⟩,⟨Z1720,Z5308,Z1720,Z1720⟩,⟨Z2607,Z6010,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z176 1),Z3586,(R Z7151 u64 64),(R u1 Z176 1)⟩,⟨Z1101,Z4624,Z1101,Z1101⟩,⟨(R u102 Z1968 102),(R Z5544 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2736 53),Z6278,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3805,(R Z7433 u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z4714,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u111 111),(R Z5741 u103 103),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2903,Z6518,Z2903,Z2903⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4190,(R Z7642 u64 64),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5173,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5818,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6804,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z7021 u64 64),Z35⟩,⟨Z970,(R Z4540 u103 103),Z970,Z970⟩,⟨Z1789,(R Z5371 u103 103),Z1789,Z1789⟩,⟨Z2660,Z6078,Z2660,Z2660⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3642,Z7196,(R (R Z254 u14 14) u38 38)⟩,⟨Z1146,Z4648,Z1146,Z1146⟩,⟨Z2038,Z5565,Z2038,Z2038⟩,⟨Z2753,(R Z6346 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R Z490 u106 106),Z3860,Z7474,(R Z490 u106 106)⟩,⟨Z1305,Z5059,Z1305,Z1305⟩,⟨Z2261,(R Z5761 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2928 57),(R (R Z6568 u64 64) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4238,Z7701,(R u15 Z716 15)⟩,⟨Z1472,(R Z5198 u106 106),Z1472,Z1472⟩,⟨(R u47 (R u15 Z2421 15) 47),Z5834,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3092,(R Z6862 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3428,Z7077,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4564 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z5393,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,Z6142,Z2680,Z2680⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3725,(R Z7277 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨Z1178,Z4668,Z1178,Z1178⟩,⟨(R u57 Z2086 57),Z5586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6402,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R Z7511 u64 64),(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),Z5106,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2293,(R Z5777 u106 106),Z2293,Z2293⟩,⟨(R u121 Z2944 121),Z6646,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4276 u106 106),(R (R Z7747 u64 64) u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u15 Z1573 15),(R Z5263 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2494,Z5850,Z2494,Z2494⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6906,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,Z7116,(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),Z4594,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5411,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2710,Z6214,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z366 68),Z3775,(R Z7357 u94 94),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),Z4689,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2158,(R Z5725 u103 103),Z2158,Z2158⟩,⟨(R u117 Z2847 117),(R Z6456 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4150 u106 106),(R Z7566 u64 64),(R u78 Z631 78)⟩,⟨(R u91 Z1391 91),(R Z5153 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2354,Z5797,Z2354,Z2354⟩,⟨(R u121 Z2977 121),Z6716,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z879,Z4307,Z7797,Z879⟩,⟨(R u96 Z1649 96),Z5290,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5871,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3233 u64 64),Z6937,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z6992 u94 94),(R u65 Z23 65)⟩,⟨(R Z938 u27 27),(R Z4520 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨Z2611,Z6030,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R Z7172 u64 64),(R u65 Z202 65)⟩,⟨Z1115,Z4633,Z1115,Z1115⟩,⟨(R u102 Z1974 102),Z5552,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 Z2740 117),Z6298,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3827,Z7442,(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4720,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2240 u111 111),(R Z5747 u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2907,(R Z6538 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4212 u103 103),(R Z7646 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1432 96),Z5177,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u47 Z2409 47),Z5822,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3052,Z6820,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3382,Z7027,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4545 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1814 u103 103),(R Z5375 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,(R Z6098 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z264 102),Z3649,(R Z7201 u64 64),(R u102 Z264 102)⟩,⟨Z1154,Z4652,Z1154,Z1154⟩,⟨(R Z2053 u38 38),Z5569,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2758 53),Z6354,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z523,Z3868,Z7479,Z523⟩,⟨Z1313,Z5074,Z1313,Z1313⟩,⟨Z2268,(R Z5765 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2932 121),Z6582,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4243,Z7708,(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1497 u94 94),(R Z5224 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u47 Z2458 47),Z5838,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3097,Z6876,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3472,Z7083,(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4570 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z5397,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z335 4),Z3730,(R Z7292 u64 64),(R u4 Z335 4)⟩,⟨Z1182,Z4673,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z5711 u103 103) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),Z6418,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3954,(R Z7521 u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),Z5114,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2299 47),(R Z5781 u106 106),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u57 Z2948 57),Z6658,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4287,(R (R Z7762 u64 64) u94 94),(R u96 Z804 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5269 u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2498,Z5854,Z2498,Z2498⟩,⟨Z3158,Z6913,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3546,Z7123,(R u68 Z164 68)⟩,⟨Z1076,Z4604,Z1076,Z1076⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5417,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2716,(R Z6232 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z373 68),Z3782,(R Z7387 u64 64),(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),Z4693,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2162,(R Z5729 u103 103),Z2162,Z2162⟩,⟨(R Z2880 u64 64),Z6474,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4162,(R Z7577 u64 64),(R u78 Z635 78)⟩,⟨Z1409,Z5158,Z1409,Z1409⟩,⟨(R u102 Z2376 102),Z5801,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩,⟨⟨Z889,(R Z4381 u106 106),(R Z7822 u64 64),Z889⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5294,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2560,Z5962,Z2560,Z2560⟩,⟨(R Z3261 u111 111),Z6944,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3298,Z6952,(R u1 Z10 1)⟩,⟨Z901,Z4406,(R Z7836 u64 64),Z901⟩,⟨(R u1 Z1663 1),Z5299,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z5982,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z169 68),Z3566,(R Z7129 u94 94),(R u68 Z169 68)⟩,⟨Z1088,Z4612,Z1088,Z1088⟩,⟨(R u102 Z1961 102),(R Z5537 u103 103),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2724 53),Z6250,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3789,(R Z7410 u64 64),(R u1 Z389 1)⟩,⟨Z1235,Z4700,Z1235,Z1235⟩,⟨(R u47 Z2207 47),(R Z5734 u103 103),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2892,(R Z6494 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z683 78),Z4175,(R (R Z7596 u64 64) u94 94),(R u78 Z683 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5166,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u102 Z2388 102),Z5811,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u57 Z3013 57),Z6749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7008 u64 64),(R u65 Z28 65)⟩,⟨(R u91 Z948 91),(R Z4529 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1762 u106 106),Z5333,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2636,Z6050,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z218 65),Z3620,Z7183,(R u65 Z218 65)⟩,⟨(R Z1127 u94 94),Z4640,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1981,Z5558,Z1981,Z1981⟩,⟨(R u117 Z2745 117),Z6314,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3835,(R (R Z7452 u64 64) u94 94),(R Z461 u14 14)⟩,⟨Z1291,Z4727,Z1291,Z1291⟩,⟨Z2248,(R Z5752 u103 103),Z2248,Z2248⟩,⟨(R u57 Z2914 57),(R Z6554 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4221,Z7655,(R u47 (R u15 Z709 15) 47)⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5827,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3074 u64 64),(R Z6839 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7052 u64 64),Z88⟩,⟨(R u4 Z989 4),(R Z4551 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z5382,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,Z6114,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z289 15),Z3694,(R Z7237 u64 64),(R u15 Z289 15)⟩,⟨Z1161,Z4658,Z1161,Z1161⟩,⟨(R u102 Z2070 102),Z5574,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6374,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3877,(R Z7491 u94 94),(R u4 Z548 4)⟩,⟨Z1329,Z5081,Z1329,Z1329⟩,⟨Z2278,(R Z5770 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2937 121),Z6610,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4258,(R Z7734 u94 94),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1509,Z5233,Z1509,Z1509⟩,⟨Z2467,Z5843,Z2467,Z2467⟩,⟨Z3102,Z6897,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3495,Z7093,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4582 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5402,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2695,Z6182,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z346 4),Z3741,(R Z7306 u64 64),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z4679,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2140,(R Z5717 u103 103),Z2140,Z2140⟩,⟨(R u53 Z2821 53),Z6442,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4122,Z7537,(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R Z5145 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2344 u111 111),(R Z5786 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 Z2953 57),Z6682,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4295,Z7782,(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),Z5278,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2503 u111 111),Z5860,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3183,(R Z6922 u94 94),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u96 Z3305 96),(R Z6972 u94 94),(R u1 Z14 1)⟩,⟨Z911,Z4414,Z911,Z911⟩,⟨(R u65 Z1700 65),Z5303,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z5998,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3582,(R (R Z7136 u64 64) u94 94),(R u68 Z173 68)⟩,⟨Z1098,Z4619,Z1098,Z1098⟩,⟨(R u102 Z1965 102),(R Z5541 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2729 53),Z6266,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3800,Z7425,(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z4705,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,(R Z5738 u103 103),Z2225,Z2225⟩,⟨Z2900,Z6506,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z691 78),Z4185,(R Z7633 u94 94),(R u78 Z691 78)⟩,⟨(R u91 Z1423 91),Z5170,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2402 47),Z5815,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6781,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7017,(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R Z4536 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,(R Z5368 u103 103),Z1782,Z1782⟩,⟨Z2648,Z6066,Z2648,Z2648⟩⟩,⟨⟨(R Z249 u14 14),Z3637,Z7191,(R Z249 u14 14)⟩,⟨Z1134,Z4645,Z1134,Z1134⟩,⟨Z1987,Z5562,Z1987,Z1987⟩,⟨(R u117 Z2750 117),Z6330,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3854,Z7464,(R u78 Z467 78)⟩,⟨Z1299,Z4731,Z1299,Z1299⟩,⟨Z2256,(R Z5757 u106 106),Z2256,Z2256⟩,⟨(R u57 Z2921 57),(R Z6564 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4234,(R Z7693 u94 94),(R u15 Z713 15)⟩,⟨Z1469,Z5191,Z1469,Z1469⟩,⟨(R u47 Z2418 47),Z5831,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3086,Z6858,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3424,(R Z7072 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4560 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z5389,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,(R Z6130 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u15 Z301 15),Z3712,Z7260,(R u15 Z301 15)⟩,⟨Z1172,Z4664,Z1172,Z1172⟩,⟨Z2076,Z5583,Z2076,Z2076⟩,⟨(R u117 Z2786 117),Z6394,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,(R Z7502 u94 94),(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),Z5087,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2290 u106 106),(R Z5774 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2941 121),Z6630,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4273 u106 106),(R (R Z7740 u64 64) u94 94),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1567 15),(R Z5260 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2491,Z5847,Z2491,Z2491⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6902,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3527,(R Z7108 u94 94),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R Z4588 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨Z2706,Z6202,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),Z3756,(R Z7342 u64 64),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z4684,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,(R Z5722 u103 103),Z2151,Z2151⟩,⟨(R u117 Z2836 117),(R Z6453 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,Z4134,Z7559,Z599⟩,⟨(R u91 Z1388 91),(R Z5149 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z5793,Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R Z6698 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z869,Z4302,Z7792,Z869⟩,⟨(R u96 Z1640 96),Z5286,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2507,Z5867,Z2507,Z2507⟩,⟨(R Z3208 u94 94),Z6934,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z3309 96),Z6988,(R u65 Z20 65)⟩,⟨Z916,(R (R Z4516 u103 103) u106 106),Z916,Z916⟩,⟨Z1726,Z5309,Z1726,Z1726⟩,⟨Z2608,Z6022,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z180 1),Z3589,Z7156,(R u1 Z180 1)⟩,⟨Z1103,Z4626,Z1103,Z1103⟩,⟨(R u102 Z1971 102),(R Z5545 u106 106),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u117 Z2737 117),Z6286,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3806,(R Z7434 u94 94),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z4717,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u111 111),(R Z5742 u103 103),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2904,Z6526,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z700 78),Z4198,(R Z7643 u94 94),(R u78 Z700 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5174,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u47 Z2406 47),Z5819,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u121 Z3039 121),(R Z6805 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3376,Z7022,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4541 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5372 u103 103),Z1799,Z1799⟩,⟨Z2661,Z6082,Z2661,Z2661⟩⟩,⟨⟨Z257,Z3644,Z7197,Z257⟩,⟨Z1151,Z4649,Z1151,Z1151⟩,⟨Z2040,Z5566,Z2040,Z2040⟩,⟨(R u53 Z2754 53),(R Z6348 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z493,Z3861,Z7475,Z493⟩,⟨Z1310,Z5066,Z1310,Z1310⟩,⟨Z2264,(R Z5762 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2929 57),Z6570,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4240,Z7703,(R u15 Z717 15)⟩,⟨Z1473,Z5203,Z1473,Z1473⟩,⟨Z2454,Z5835,Z2454,Z2454⟩,⟨Z3094,Z6867,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3430,Z7078,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4566 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z5394,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z6146,Z2681,Z2681⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3726,(R Z7282 u64 64),(R (R Z332 u79 79) u103 103)⟩,⟨Z1179,Z4670,Z1179,Z1179⟩,⟨(R u57 Z2089 57),(R (R Z5708 u103 103) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2807 53),Z6406,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3930 u103 103),Z7513,(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),Z5107,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2294 u106 106),(R Z5778 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2945 121),(R Z6650 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4282,(R (R Z7753 u64 64) u94 94),(R u78 Z799 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5264 u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2495,Z5851,Z2495,Z2495⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6907 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,(R Z7117 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),Z4596,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),Z5412,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2713,Z6218,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z367 68),Z3776,(R (R Z7361 u64 64) u94 94),(R u68 Z367 68)⟩,⟨(R u96 Z1217 96),Z4690,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2159,(R Z5726 u103 103),Z2159,Z2159⟩,⟨(R Z2857 u103 103),Z6462,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z632 78),Z4154,Z7567,(R u78 Z632 78)⟩,⟨(R u91 Z1392 91),(R Z5154 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2360,Z5798,Z2360,Z2360⟩,⟨(R u121 Z2979 121),Z6717,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z882,Z4310,(R Z7814 u64 64),Z882⟩,⟨(R u96 Z1650 96),Z5291,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3258 u111 111),Z6940,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z6997 u94 94),(R u65 Z24 65)⟩,⟨Z940,(R Z4522 u103 103),Z940,Z940⟩,⟨(R Z1738 u38 38),(R Z5329 u103 103),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2613,Z6034,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3595,Z7173,(R u65 Z206 65)⟩,⟨(R Z1123 u94 94),Z4634,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z1975 102),Z5554,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2741 117),Z6302,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3828,(R Z7443 u64 64),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z4721,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),(R Z5748 u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2908,(R Z6542 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4213 u106 106),(R Z7647 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1433 96),Z5179,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5823,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3061,Z6827,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3385,(R Z7030 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4546 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5376 u106 106),Z1815,Z1815⟩,⟨Z2666,(R Z6100 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z268 78),Z3651,(R Z7214 u64 64),(R u78 Z268 78)⟩,⟨Z1155,Z4653,Z1155,Z1155⟩,⟨Z2055,Z5570,Z2055,Z2055⟩,⟨(R u53 Z2760 53),Z6358,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3873,Z7481,(R u91 Z529 91)⟩,⟨Z1316,(R Z5077 u103 103),Z1316,Z1316⟩,⟨Z2273,(R Z5766 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2933 121),Z6594,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4244,(R Z7711 u64 64),(R u47 (R u15 Z721 15) 47)⟩,⟨(R Z1498 u94 94),Z5226,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u47 Z2459 47),Z5839,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3098,(R Z6877 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3488,Z7086,(R u4 Z148 4)⟩,⟨Z1018,(R Z4573 u106 106),Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z5398,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2691,(R Z6166 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z339 4),Z3732,Z7295,(R u4 Z339 4)⟩,⟨Z1183,Z4674,Z1183,Z1183⟩,⟨(R u121 Z2125 121),(R (R Z5713 u103 103) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z6422,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3958,(R Z7522 u94 94),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R (R Z5138 u103 103) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2306 47),(R Z5782 u106 106),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u57 Z2949 57),Z6666,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4288,(R Z7764 u94 94),(R u1 Z814 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5270 u106 106),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2499,Z5855,Z2499,Z2499⟩,⟨(R Z3179 u64 64),Z6915,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3547,Z7124,(R u68 Z165 68)⟩,⟨Z1077,Z4605,Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R (R Z5532 u103 103) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2717,Z6234,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z377 68),Z3783,(R Z7397 u64 64),(R u68 Z377 68)⟩,⟨Z1224,Z4694,Z1224,Z1224⟩,⟨Z2189,(R Z5730 u103 103),Z2189,Z2189⟩,⟨(R Z2881 u64 64),Z6478,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4166,Z7584,(R Z651 u79 79)⟩,⟨Z1410,Z5162,Z1410,Z1410⟩,⟨(R u78 Z2378 78),Z5804,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3000 57),Z6736,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z890,(R Z4382 u106 106),Z7823,Z890⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5295,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2576,Z5966,Z2576,Z2576⟩,⟨(R Z3263 u111 111),(R Z6945 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38409 ok38409)
