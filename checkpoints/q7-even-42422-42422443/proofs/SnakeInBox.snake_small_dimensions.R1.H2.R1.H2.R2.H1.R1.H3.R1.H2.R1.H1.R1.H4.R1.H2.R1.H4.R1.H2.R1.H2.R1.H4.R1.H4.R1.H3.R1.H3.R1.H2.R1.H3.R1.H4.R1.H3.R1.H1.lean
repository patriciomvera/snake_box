import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s25117 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855693643828) (lf 90117) (lf 90117)) (node (lf 8486322024707362447494) (lf 8265060179407863906358) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 51133264076869) (lf 16845586458) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507057856689) (lf 8560118000500578123808) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1646737) (lf 112159246745676) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 1008918473160114252) (lf 12282388643) (lf 12282388643)) (node (lf 9150562459341049888920) (lf 1044959920468590648) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13872496543863466033208) (lf 120959567364166) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013707411) (lf 1080987064797626464) (lf 12013707411) (lf 12013707411)) (node (lf 12416589985) (lf 8855464092651374805076) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 114358605185036) (lf 53332287299617) (lf 53332287299617)) (lf 3309863)) (node (node (lf 1810593) (lf 116559910174766) (lf 1810593) (lf 1810593)) (node (lf 44535388921869) (lf 1022398488803180558) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803241) (lf 8117396136133673811988) (lf 136905372803241) (lf 136905372803241)) (lf 3482023))) (node (node (node (lf 1204359) (lf 981884783251111990) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 139651667968076) (lf 15637749927) (lf 15637749927)) (node (lf 9003002018649834406084) (lf 1022408385884373028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 7231916400593078714404) (lf 2023651) (lf 2023651))) (node (node (lf 11476885643) (lf 136348368306254) (lf 11476885643) (lf 11476885643)) (node (lf 105015777091735) (lf 8486511192379956658252) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605909) (lf 1022435875957178438) (lf 68725718605909) (lf 68725718605909)) (lf 1007707)) (node (node (lf 5838921751) (lf 1117019160485757030) (lf 5838921751) (lf 5838921751)) (node (lf 125908377247941) (lf 1008923972597448790) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859779) (lf 8117261024846317568014) (lf 1859779) (lf 1859779)) (lf 3277113)) (node (node (lf 4228079639) (lf 8265105211006091182126) (lf 4228079639) (lf 4228079639)) (node (lf 121509793800333) (lf 1022438071222370318) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 6789122477532624715798) (lf 1958059) (lf 1958059)) (lf 3473789))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 119861129461846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1108004270019068102) (lf 1022424878693253158) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566549) (lf 8117423167627042734118) (lf 8389566549) (lf 8389566549))) (node (node (lf 79174434898054) (lf 1035944471588290644) (lf 79174434898054) (lf 79174434898054)) (node (lf 66524279136309) (lf 1035945568885194830) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832804045) (lf 14764761180) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 5972893717) (lf 1008906378532012076) (lf 5972893717) (lf 5972893717)) (node (lf 1035945575462789254) (lf 9150666044325327929434) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003074083391570215076) (lf 91268994875406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457359)) (node (node (lf 1843361) (lf 1015860) (lf 1843361) (lf 1843361)) (node (lf 62128917192783) (lf 1044959918052671508) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389500973) (lf 8560181045397803286550) (lf 8389500973) (lf 8389500973)) (lf 119855693643820))) (node (node (node (lf 598033) (lf 112159246368844) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 131956428636256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441764505) (lf 936845487771353136) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986798679) (lf 104465953177656) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456911) (lf 1144031962022789206) (lf 11879456911) (lf 11879456911)) (node (lf 69823216672815) (lf 1144039658134208590) (lf 69823216672815) (lf 69823216672815)) (node (lf 745551) (lf 6051252709085342334988) (lf 745551) (lf 745551)) (lf 3244303)) (node (node (lf 119857170497674) (lf 112158508154924) (lf 119857170497674) (lf 119857170497674)) (node (lf 15638012103) (lf 1022398488668962828) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 120955809267726) (lf 66528037642343) (lf 66528037642343)) (lf 3359079)) (node (node (lf 1026913085091496068) (lf 1080987063388209204) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080978823225868432) (lf 1044959918186889238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449731119) (lf 104463939911706) (lf 7449731119) (lf 7449731119)) (lf 963865986695086126)))) (node (node (node (node (lf 155655) (lf 125351036878855) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 8043744286519220420662) (lf 3288670247) (lf 3288670247)) (node (lf 121510599237843) (lf 1130500274231050272) (lf 121510599237843) (lf 121510599237843)) (node (lf 8892402629997261095088) (lf 7305793446681575456800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7379454317793767374980) (lf 116553870327815) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 64324987297813) (lf 8043735291414593568844) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241869851) (lf 936853182742134846) (lf 6241869851) (lf 6241869851)) (node (lf 136905641238713) (lf 127557308317776) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 1035953267547095140) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 9150621005030519259220) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 5903624714399380570126) (lf 123709622460577) (lf 123709622460577)) (lf 3359023)) (node (node (lf 990879889287708812) (lf 126455514972206) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 51132727140421) (lf 1022405085873045518) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150634525732254580904) (lf 107762072190996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424627))) (node (node (node (lf 1335435) (lf 100064484622390) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 15301640270) (lf 12416589993) (lf 12416589993)) (node (lf 9003002017000365523092) (lf 1130507971080994852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 139647037456462) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015642841239) (lf 8855464088253328293964) (lf 105015642841239) (lf 105015642841239)) (node (lf 68725987057741) (lf 16845946950) (lf 68725987057741) (lf 68725987057741)) (lf 1711436586065756268)) (node (node (lf 819738705199775878) (lf 136348368339064) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8412670172895966150788) (lf 9372026971011221946454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280644) (lf 7010483402019495477262) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 516123) (lf 8855446057362144362542) (lf 516123) (lf 516123)) (node (lf 8707854109071898132620) (lf 1022399588717477908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056363) (lf 87970996813846) (lf 2056363) (lf 2056363)) (lf 3408255))) (node (node (node (lf 188423) (lf 15436128358) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 131955757547606) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270018969750) (lf 1022431475763118118) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114405) (lf 8117396151526836600880) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973581) (lf 116557159039060) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 1144031961552699470) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523620443) (lf 5903597691702104670220) (lf 8523620443) (lf 8523620443)) (lf 3227913)) (node (node (lf 10268893333) (lf 639020) (lf 10268893333) (lf 10268893333)) (node (lf 5436416071) (lf 8486529217773582450784) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 96766553096206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841)) (node (node (lf 11208532131) (lf 112158508154932) (lf 11208532131) (lf 11208532131)) (node (lf 101553901283135817486237712) (lf 1022405086409916438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676941) (lf 118757322850326) (lf 15906676941) (lf 15906676941)) (lf 131950321729580))) (node (node (node (lf 79791760605869320014184452) (lf 981896878013235276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695688749) (lf 136354743648356) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043081) (lf 11811971120) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130775) (lf 7969930293024530235454) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940557) (lf 1026940570734198874) (lf 14026940557) (lf 14026940557)) (node (lf 17114325175) (lf 8265123246295321624660) (lf 17114325175) (lf 17114325175)) (node (lf 1040471) (lf 7674566187574735667212) (lf 1040471) (lf 1040471)) (lf 3227925)) (node (node (lf 14832378011) (lf 981901273039798316) (lf 14832378011) (lf 14832378011)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 6789077440436839301140) (lf 66527500738601) (lf 66527500738601)) (lf 3211625)) (node (node (lf 1368103) (lf 1080989262411497524) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1022407285701640218) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 120956614574106) (lf 17114718439) (lf 17114718439)) (lf 1026916381478387758)))) (node (node (node (node (lf 548875) (lf 136347495333895) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 13690847308) (lf 3825541157) (lf 3825541157)) (node (lf 121510599237829) (lf 1022425977802244128) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 108862389141536) (lf 974947) (lf 974947))) (node (node (lf 1812062219) (lf 119855827861582) (lf 1812062219) (lf 1812062219)) (node (lf 34638441930791) (lf 8855392030659290234956) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820175514) (lf 15235268670) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 1117018059967332359) (lf 1220629) (lf 1220629)) (node (lf 55531042054213) (lf 1117009264142909524) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709823778976) (lf 5903633721598635327502) (lf 123709823778976) (lf 123709823778976)) (lf 3211569)) (node (node (lf 270363) (lf 8265060175009817395246) (lf 270363) (lf 270363)) (node (lf 100344827939109294114947140) (lf 1022413881966198798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 120956211920916) (lf 1958125) (lf 1958125)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1089614) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 1015886) (lf 3154485291) (lf 3154485291)) (node (lf 5973401623) (lf 1022435873675477028) (lf 5973401623) (lf 5973401623)) (node (lf 1728691) (lf 127554355527716) (lf 1728691) (lf 1728691))) (node (node (lf 13758472331) (lf 1008922873689800788) (lf 13758472331) (lf 13758472331)) (node (lf 135801968320663) (lf 1080976069077368908) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977997) (lf 13959454800) (lf 123709890977997) (lf 123709890977997)) (lf 14093884496544902529086)) (node (node (lf 963870385950048390) (lf 426028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 8486511200076538052698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 87970459942926) (lf 134705812644037) (lf 134705812644037)) (lf 3342661)) (node (node (lf 516111) (lf 12214255668) (lf 516111) (lf 516111)) (node (lf 44535523106831) (lf 1022413882368851988) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 7010555464011580047382) (lf 7584194661) (lf 7584194661)) (lf 126452897726469))) (node (node (node (lf 1237127) (lf 16644087928) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169870) (lf 125358956118106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526426882133) (lf 15235072038) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 104465416306736) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 981902375571374166) (lf 2214731789) (lf 2214731789)) (node (lf 12416639129) (lf 119855089664078) (lf 12416639129) (lf 12416639129)) (node (lf 794711) (lf 5903624713299868942348) (lf 794711) (lf 794711)) (lf 3178765)) (node (node (lf 12416393365) (lf 15033172012) (lf 12416393365) (lf 12416393365)) (node (lf 5973286981) (lf 8855473106447699329120) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 8560145012202737745934) (lf 135805189808295) (lf 135805189808295)) (lf 3342685)) (node (node (lf 8338730055520019054755) (lf 8322138164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132505178579145) (lf 1022413882503069718) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 8117288053041151606810) (lf 8523751535) (lf 8523751535)) (lf 139646903238700))) (node (node (node (lf 1384583) (lf 1026932871938015237) (lf 1384583) (lf 1384583)) (node (lf 11879702697) (lf 136354877866086) (lf 11879702697) (lf 11879702697)) (node (lf 123709622493337) (lf 1022421581366280248) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114783927) (lf 127556100358206) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252850316) (lf 1117012563281772634) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564857) (lf 9150566961834990714964) (lf 1564857) (lf 1564857)) (node (lf 6510321745) (lf 7674593209172499939340) (lf 6510321745) (lf 6510321745)) (lf 3326231)) (node (node (lf 1269901) (lf 1008926169741606956) (lf 1269901) (lf 1269901)) (node (lf 6107537483) (lf 1022421578413490188) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 6789122476433113088020) (lf 132506789404901) (lf 132506789404901)) (lf 3391851)) (node (node (lf 100616656707747) (lf 1117024657037197364) (lf 100616656707747) (lf 100616656707747)) (node (lf 14295916739) (lf 1022421579353014298) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 90170691190816) (lf 62129454063665) (lf 62129454063665)) (lf 1116988373152940039)))) (node (node (node (node (lf 1204357) (lf 100064484245558) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 123158993305676) (lf 7046897705) (lf 7046897705)) (node (lf 119311307415701) (lf 1130524463487221792) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 120957017227296) (lf 2007267) (lf 2007267))) (node (node (lf 13624254603) (lf 125353386082382) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 8265123241897275113548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 1044959921273897028) (lf 53332555817045) (lf 53332555817045)) (lf 1121530463204868280)) (node (node (lf 14295408787) (lf 1144039658738401380) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115941660810297348) (lf 8855419057754612645974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 8117243010447808053262) (lf 827491) (lf 827491)) (lf 3424565)) (node (node (lf 4228128783) (lf 1144009971320078382) (lf 4228128783) (lf 4228128783)) (node (lf 114912724033677) (lf 1130512367651176462) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 7010456384819777716246) (lf 1941675) (lf 1941675)) (lf 3375485))) (node (node (node (lf 303109) (lf 14362386518) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 16845668388) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131109) (lf 96768163708966) (lf 8121131109) (lf 8121131109))) (node (node (lf 5301985295) (lf 1026937272199315540) (lf 5301985295) (lf 5301985295)) (node (lf 9076626847213796245654) (lf 116556554731598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1044959922616074328) (lf 14832853197) (lf 14832853197)) (lf 140204511707326)) (node (node (lf 3825410071) (lf 100060793061420) (lf 3825410071) (lf 3825410071)) (node (lf 127008023060679) (lf 8486529214475047567450) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 7305658328797149446158) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260743)) (node (node (lf 1319065) (lf 14630469684) (lf 1319065) (lf 1319065)) (node (lf 1712209) (lf 936830092997951508) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 8117423158830949711894) (lf 8389501029) (lf 8389501029)) (lf 112159112134700))) (node (node (node (lf 335879) (lf 17046741118) (lf 335879) (lf 335879)) (node (lf 105015105904783) (lf 14630748250) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297449857048) (lf 1022425978875985968) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 118759067680816) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436088337) (lf 1026938371845161046) (lf 5436088337) (lf 5436088337)) (node (lf 16711622825) (lf 123153624596558) (lf 16711622825) (lf 16711622825)) (node (lf 6107619407) (lf 81373255860236) (lf 6107619407) (lf 6107619407)) (lf 3293453)) (node (node (lf 14564139161) (lf 17046683692) (lf 14564139161) (lf 14564139161)) (node (lf 7047159881) (lf 1144039658134405220) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 108861181181966) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 88253503491431971867082756) (lf 1008926169741606964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353737) (lf 1130512368188047382) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927759) (lf 7010555466210603302938) (lf 7449927759) (lf 7449927759)) (lf 11678031918))) (node (node (node (lf 1384581) (lf 1080976069681348684) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 16644014200) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930329) (lf 936849884207251512) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 118760409858116) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1026943867054456837) (lf 3422724115) (lf 3422724115)) (node (lf 12819243169) (lf 8855446078252865290324) (lf 12819243169) (lf 12819243169)) (node (lf 6510223393) (lf 8117396131735627300876) (lf 6510223393) (lf 6510223393)) (lf 3195173)) (node (node (lf 1319061) (lf 1144037459110920236) (lf 1319061) (lf 1319061)) (node (lf 14698504387) (lf 1022438071088152588) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803301) (lf 6789194534027151147028) (lf 136905372803301) (lf 136905372803301)) (lf 3285391)) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569923) (lf 1022435873004388378) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 6789194540624220913696) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1089588))))) (node (node (node (node (node (lf 155653) (lf 123154228576308) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 9371864823832450269238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133264076821) (lf 1022407286104293408) (lf 51133264076821) (lf 51133264076821)) (node (lf 132506789224625) (lf 101165807632416) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1384601) (lf 1144026464464650316) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 1035940071326990412) (lf 12282388627) (lf 12282388627)) (node (lf 9150593986187843141784) (lf 15235219512) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905775456473) (lf 127556637229126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161191059) (lf 123154228805728) (lf 14161191059) (lf 14161191059)) (node (lf 104465954111648) (lf 9150611997831264501844) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709890961617) (lf 120955675049996) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)) (node (node (lf 1220749) (lf 117659421818926) (lf 1220749) (lf 1220749)) (node (lf 51132458688581) (lf 1022399588314824718) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063176) (lf 8560117993903508357140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539313))) (node (node (node (lf 1335431) (lf 981884783385329718) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 14362001486) (lf 11879653541) (lf 11879653541)) (node (lf 8117540287063797563540) (lf 1022413883442593828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635))) (node (node (lf 13624369291) (lf 136347495546887) (lf 13624369291) (lf 13624369291)) (node (lf 101717107859607) (lf 8855446073854818779212) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 1022438074980466758) (lf 68725718605901) (lf 68725718605901)) (lf 2089211)) (node (node (lf 84023517546404981246148614) (lf 126452763689062) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7822338331541218279556) (lf 9371954913417183887446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 84671925010446) (lf 1859747) (lf 1859747)) (lf 3309881)) (node (node (lf 221207) (lf 963865986091106350) (lf 221207) (lf 221207)) (node (lf 8707854109071898132676) (lf 1044959917650018318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 7010483406417541988374) (lf 1859787) (lf 1859787)) (lf 3539325))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (node (lf 972895731106496662) (lf 1022425978204897318) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 108862791794726) (lf 8389566517) (lf 8389566517))) (node (node (lf 95667176464518) (lf 1080980467727859796) (lf 95667176464518) (lf 95667176464518)) (node (lf 66524279119897) (lf 1080981565829988430) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008927827197329612) (lf 15235514460) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3383707)) (node (node (lf 3825475609) (lf 1080963973643681836) (lf 3825475609) (lf 3825475609)) (node (lf 1035945575395639430) (lf 1117012562677792858) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 15100813465) (lf 17046683700) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192781) (lf 15234924564) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 108861718052886) (lf 7315497005) (lf 7315497005)) (lf 123154228576300))) (node (node (node (lf 335897) (lf 954875280248963148) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 136354475212896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509769) (lf 1022435874480783408) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 114361557975096) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940559) (lf 1144031962157006934) (lf 14026940559) (lf 14026940559)) (node (lf 8523341879) (lf 1117024657037197390) (lf 8523341879) (lf 8523341879)) (node (lf 1040475) (lf 6125039685380314759180) (lf 1040475) (lf 1040475)) (lf 3293455)) (node (node (lf 10805797013) (lf 123151745400876) (lf 10805797013) (lf 10805797013)) (node (lf 14027399365) (lf 1022399588180606988) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 127552879132686) (lf 66527500754985) (lf 66527500754985)) (lf 3408231)) (node (node (lf 1026913085091496068) (lf 123153624596532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069898653840) (lf 15234940950) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194343) (lf 7969930273233320935450) (lf 16175194343) (lf 16175194343)) (lf 963865986829303854)))) (node (node (node (node (lf 548871) (lf 126452763508788) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 9150548930943806783542) (lf 3825541159) (lf 3825541159)) (node (lf 119311307530437) (lf 1022418281220735008) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367919390896) (lf 8560172043696106668064) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 117656670355534) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741530148) (lf 8265096220299510841420) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 121510733373595) (lf 1022431477373730878) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641107641) (lf 120960775323736) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 1035953267681312868) (lf 12013756563) (lf 12013756563)) (node (lf 13624729795) (lf 1035944470850093140) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844560) (lf 8559955861018387841038) (lf 123709823844560) (lf 123709823844560)) (lf 3408175)) (node (node (lf 2214813719) (lf 11677958190) (lf 2214813719) (lf 2214813719)) (node (lf 44535388872717) (lf 1022407284896333838) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 108861583835156) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3252619))) (node (node (node (lf 1597579) (lf 1144014369970962486) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 15435874382) (lf 15637815465) (lf 15637815465)) (node (lf 9003002018649834291348) (lf 1022425978070679588) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056371) (lf 104464611000356) (lf 2056371) (lf 2056371))) (node (node (lf 9887797105876965343236) (lf 963886877416013908) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100617327796375) (lf 9150611993433217990732) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 1022435876628267088) (lf 68725718556749) (lf 68725718556749)) (lf 1711436586065756252)) (node (node (lf 963853893275631750) (lf 1144050653250650119) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8412670172896167501956) (lf 9372062999808240975958) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076773038304280612) (lf 7231844330904412749838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 4228046863) (lf 1008901982364893230) (lf 4228046863) (lf 4228046863)) (node (lf 8707854107422429315212) (lf 1022401787740766228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 90170020102166) (lf 1663147) (lf 1663147)) (lf 3441023))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 136353804124246) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108003719927611542) (lf 1022435873809694758) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 8560118009296671146032) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214731791) (lf 116557293256788) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 1008926169741606990) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794715) (lf 6493893502061884063756) (lf 794715) (lf 794715)) (lf 3260681)) (node (node (lf 10805780631) (lf 14227767340) (lf 10805780631) (lf 10805780631)) (node (lf 5973286983) (lf 8855464099248444571744) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 8560117990604973473806) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211609)) (node (node (lf 11476967587) (lf 119852807864372) (lf 11476967587) (lf 11476967587)) (node (lf 101553901350691461298454544) (lf 1022407285433204758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131957302001868) (lf 120956346138646) (lf 131957302001868) (lf 131957302001868)) (lf 136348368306220))) (node (node (node (lf 1106053) (lf 1008918475643289676) (lf 1106053) (lf 1106053)) (node (lf 11215841098488869093392) (lf 15301836900) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762043033) (lf 15235153968) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130743) (lf 114361960628286) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 1026940570868416602) (lf 11879587985) (lf 11879587985)) (node (lf 17114325167) (lf 8412697198885266473044) (lf 17114325167) (lf 17114325167)) (node (lf 1040463) (lf 87970325725196) (lf 1040463) (lf 1040463)) (lf 3277077)) (node (node (lf 10403094669) (lf 1008922871206674476) (lf 10403094669) (lf 10403094669)) (node (lf 15638077641) (lf 1022408384273760268) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 82473304375316) (lf 66528037642313) (lf 66528037642313)) (lf 3260777)) (node (node (lf 56628540203047) (lf 1117018059967332404) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107603027) (lf 1022408385213284378) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 127553684439066) (lf 16040911023) (lf 16040911023)) (lf 1035923580733145134)))) (node (node (node (node (lf 286739) (lf 8926494772) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 116561923440716) (lf 7046766629) (lf 7046766629)) (node (lf 134705007239381) (lf 1022431475360464928) (lf 134705007239381) (lf 134705007239381)) (node (lf 111830139851395718072385586) (lf 7969930276531855818784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9597722763) (lf 123154228576334) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 9150539935839179931724) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 16845881406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1121531563521802424)) (node (node (lf 10182836929063844724740) (lf 125353252061284) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55531042086981) (lf 1144030862041382996) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709555343520) (lf 6789077437138304417806) (lf 123709555343520) (lf 123709555343520)) (lf 3244337)) (node (node (lf 2214780943) (lf 918829989817319470) (lf 2214780943) (lf 2214780943)) (node (lf 121510062301387) (lf 1130500273023090702) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941731) (lf 127553281785876) (lf 1941731) (lf 1941731)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1105998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 17046683726) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 1022438072698765348) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 6789194543922755797030) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758505101) (lf 1008922871206674439) (lf 13758505101) (lf 13758505101)) (node (lf 7010591510958326464662) (lf 9372026965513663807564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 15235416144) (lf 15101305051) (lf 15101305051)) (lf 140204511772910)) (node (node (lf 1253401) (lf 112155286732844) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 8855446081551400173658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 7674584203072756809742) (lf 134705812644005) (lf 134705812644005)) (lf 3162439)) (node (node (lf 1318945) (lf 639028) (lf 1318945) (lf 1318945)) (node (lf 5436465167) (lf 1022418280415428628) (lf 5436465167) (lf 5436465167)) (node (lf 8389533805) (lf 96767089967126) (lf 8389533805) (lf 8389533805)) (lf 95666437472300))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (node (lf 105015240155303) (lf 126458467762266) (lf 105015240155303) (lf 105015240155303)) (node (lf 66526963769431) (lf 16845684774) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 107763951239216) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 1008923973201428566) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 1144034160575987790) (lf 16711622839) (lf 16711622839)) (node (lf 8523620431) (lf 6051198665889813790732) (lf 8523620431) (lf 8523620431)) (lf 3195149)) (node (node (lf 14563877013) (lf 15301640236) (lf 14563877013) (lf 14563877013)) (node (lf 7047028805) (lf 1035951067919859808) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 104463134605326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 29140078370853) (lf 981901273039798324) (lf 29140078370853) (lf 29140078370853)) (node (lf 132506252353741) (lf 1130500273559961622) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 87971265249306) (lf 7584211023) (lf 7584211023)) (lf 95666437521454))) (node (node (node (lf 1646727) (lf 1026932874152804428) (lf 1646727) (lf 1646727)) (node (lf 11879702673) (lf 15436054630) (lf 11879702673) (lf 11879702673)) (node (lf 136903762026697) (lf 882806688678707256) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577781975) (lf 8560181070686570725444) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 119855693922394) (lf 1204243) (lf 1204243)) (node (lf 1564849) (lf 981901275321548884) (lf 1564849) (lf 1564849)) (node (lf 6510321697) (lf 7674638245168773726220) (lf 6510321697) (lf 6510321697)) (lf 3211553)) (node (node (lf 14832328845) (lf 119855089664044) (lf 14832328845) (lf 14832328845)) (node (lf 13758980291) (lf 1022425976460066828) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 7969714097152671875092) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 100617059377319) (lf 139646433460276) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 6789149504627947126816) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666438111278)))) (node (node (node (node (lf 1335429) (lf 100064618463286) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 126457528238156) (lf 11342766245) (lf 11342766245)) (node (lf 134704738771093) (lf 1044959918857977888) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007251) (lf 127554087092256) (lf 2007251) (lf 2007251))) (node (node (lf 10403045515) (lf 126452763508814) (lf 10403045515) (lf 10403045515)) (node (lf 93696104703966975552176150) (lf 8412697194487219961932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332555817037) (lf 15235317828) (lf 53332555817037) (lf 53332555817037)) (lf 2056315)) (node (node (lf 14295441557) (lf 1080990363332509798) (lf 14295441557) (lf 14295441557)) (node (lf 97926681115943860034904068) (lf 9150566962934502342742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 82472901722126) (lf 843875) (lf 843875)) (lf 3424567)) (node (node (lf 270351) (lf 8043735274921919152174) (lf 270351) (lf 270351)) (node (lf 130306960662733) (lf 936826794463068174) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 8117261029244364079126) (lf 1958115) (lf 1958115)) (lf 3391869))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 126458065109076) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415255) (lf 1022413883576811558) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131093) (lf 8117396146029278461990) (lf 8121131093) (lf 8121131093))) (node (node (lf 81605370723237347941498886) (lf 1026937269984591879) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651826838) (lf 981902372551442510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890928845) (lf 15235481688) (lf 123709890928845) (lf 123709890928845)) (lf 1148555360443678910)) (node (node (lf 5972893719) (lf 954863182198259756) (lf 5972893719) (lf 5972893719)) (node (lf 963880284776317062) (lf 1026940570130219098) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041039229092) (lf 7674593210272011567118) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293511)) (node (node (lf 15100813465) (lf 15033172020) (lf 15100813465) (lf 15100813465)) (node (lf 53331750412365) (lf 1022431474555158548) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693645) (lf 8560145016600784257046) (lf 7315693645) (lf 7315693645)) (lf 8926117932))) (node (node (node (lf 598023) (lf 17046757502) (lf 598023) (lf 598023)) (node (lf 131404458745999) (lf 139652607492186) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709622509781) (lf 1130512369932877872) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800679) (lf 120958090969136) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 5436219409) (lf 5436219409)) (node (lf 16711622809) (lf 1144037459110920270) (lf 16711622809) (lf 16711622809)) (node (lf 8523571287) (lf 5903633720499123699724) (lf 8523571287) (lf 8523571287)) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 981896874993221676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13490512069) (lf 9372063014101892137072) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7969930266636251168782) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 88255274414891845003001860) (lf 119855089664052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132506252353681) (lf 1022431474689376278) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 96767358402586) (lf 7449927727) (lf 7449927727)) (lf 918829990421299246))) (node (node (node (lf 1646725) (lf 1117004866700378188) (lf 1646725) (lf 1646725)) (node (lf 1080961229026295952) (lf 139654620758136) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9150593986187843240136) (lf 1022431476971077688) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 66527500640313) (lf 120959433146436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570207763) (lf 1026943869269082208) (lf 5570207763) (lf 5570207763)) (node (lf 1515697) (lf 9150593983432754987092) (lf 1515697) (lf 1515697)) (node (lf 53332555800657) (lf 7674701295563557027852) (lf 53332555800657) (lf 53332555800657)) (lf 3260709)) (node (node (lf 14832378005) (lf 139646433460268) (lf 14832378005) (lf 14832378005)) (node (lf 14698504331) (lf 1044959917515800588) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 7674638249566820237332) (lf 132506789388457) (lf 132506789388457)) (lf 3375473)) (node (node (lf 6715398561535624495238) (lf 136351656640566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698569875) (lf 1022438072027676698) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 7674638256163890004000) (lf 132507192074449) (lf 132507192074449)) (lf 8926117940))))) (node (node (node (node (node (lf 548869) (lf 123154362794036) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 981884780365332534) (lf 1384489) (lf 1384489)) (node (lf 48933972254741) (lf 1022408385615937568) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 8117423164328507850784) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1646745) (lf 116553870327813) (lf 1646745) (lf 1646745)) (node (lf 100067571941522) (lf 1117004865827618892) (lf 100067571941522) (lf 100067571941522)) (node (lf 9150593986187708924056) (lf 16845832248) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905775325369) (lf 118761215164496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 123154363023456) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 1026937271595335764) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 127552744914956) (lf 123709890961569) (lf 123709890961569)) (lf 3457325)) (node (node (lf 1810581) (lf 119858445107246) (lf 1810581) (lf 1810581)) (node (lf 42336231399437) (lf 1130485979371716622) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 101165002326036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359091))) (node (node (node (lf 1597575) (lf 1026920779524898870) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 14630469710) (lf 12416524453) (lf 12416524453)) (node (lf 9003002018649834406036) (lf 1022418281489170468) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023603) (lf 96768029491236) (lf 2023603) (lf 2023603))) (node (node (lf 7453250302387237781643) (lf 8926494798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 1008918475039309900) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555767885) (lf 1044959921408114758) (lf 53332555767885) (lf 53332555767885)) (lf 2056411)) (node (node (lf 118209782161559) (lf 1144040758115811430) (lf 118209782161559) (lf 118209782161559)) (node (lf 8412634141899923931268) (lf 8486529212276024311894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3326265)) (node (node (lf 4228079631) (lf 8265123225404600696878) (lf 4228079631) (lf 4228079631)) (node (lf 8117504253868195217548) (lf 15234875406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 7231844335302459260950) (lf 1859755) (lf 1859755)) (lf 3359103))) (node (node (node (lf 1105927) (lf 15301910628) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 125358687682646) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108004270019068054) (lf 1130512369261789222) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852564565) (lf 120957419880486) (lf 7852564565) (lf 7852564565))) (node (node (lf 95667109314694) (lf 1117009263874179079) (lf 95667109314694) (lf 95667109314694)) (node (lf 11511025036863824265240) (lf 1117010363385823310) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305367) (lf 16846127196) (lf 6510305367) (lf 6510305367)) (lf 3178761)) (node (node (lf 5972959257) (lf 100063880069164) (lf 5972959257) (lf 5972959257)) (node (lf 1646665) (lf 9372063002007264231514) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 8117360104038119899150) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 15100813457) (lf 981896874993221684) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192777) (lf 16845537300) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 7969930271034297679894) (lf 16175177957) (lf 16175177957)) (lf 123154362794028))) (node (node (node (lf 598041) (lf 963882479503720524) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 15033401440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136904298930391) (lf 1022438073504071728) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114800375) (lf 118759604551736) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 1008926172224684122) (lf 10805715085) (lf 10805715085)) (node (lf 8523341871) (lf 1144050653250650190) (lf 8523341871) (lf 8523341871)) (node (lf 8523538511) (lf 6493974566855176880140) (lf 8523538511) (lf 8523538511)) (lf 3178773)) (node (node (lf 10805797005) (lf 126450682937388) (lf 10805797005) (lf 10805797005)) (node (lf 14564270277) (lf 1022401787203895308) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 5903633724897170210836) (lf 66528037642341) (lf 66528037642341)) (lf 3424615)) (node (node (lf 125355399856260) (lf 1144037459110920244) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080987069898621072) (lf 16845553686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17114734831) (lf 114359544709146) (lf 17114734831) (lf 17114734831)) (lf 981880385204600878)))) (node (node (node (node (lf 155659) (lf 131950321729588) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 9150611981338590085174) (lf 7046766631) (lf 7046766631)) (node (lf 119311307530389) (lf 1022421579755667488) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367650955440) (lf 107762877497376) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1006739467) (lf 117656804573262) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530132) (lf 8412670172889455689804) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1126020867820241098) (lf 1022435875420307518) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136904835801273) (lf 127558113624156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161240211) (lf 1080989263955099748) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 9150666041026793046100) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 81373390077966) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457327)) (node (node (lf 2214813711) (lf 139649654702126) (lf 2214813711) (lf 2214813711)) (node (lf 51132727140365) (lf 1022408384407977998) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052578913616040) (lf 114359142055956) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375481))) (node (node (node (lf 1335443) (lf 13691297868) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 16107044942) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 936838889090973732) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 114360215797796) (lf 1859795) (lf 1859795))) (node (node (lf 9887797121270128132100) (lf 963886877550231636) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015642742935) (lf 8855473095452583051340) (lf 105015642742935) (lf 105015642742935)) (node (lf 12839366271999406669900) (lf 1022438075651555408) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 14020088513050675347548)) (node (node (lf 7896026202252887867526) (lf 139646903238780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 1144031961553010774) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 7674566188674247294990) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)) (node (node (lf 188431) (lf 9371954891426951331886) (lf 188431) (lf 188431)) (node (lf 8707854109071898083468) (lf 1022405086275698708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 116557158711303))) (node (node (node (lf 581639) (lf 16107217008) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 14362312790) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777753) (lf 1022438072832983078) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 101166881374256) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288473615) (lf 1144030862511161428) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 1080983764853276750) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510272591) (lf 7674485122781442850828) (lf 6510272591) (lf 6510272591)) (lf 3293449)) (node (node (lf 12416393367) (lf 14362001452) (lf 12416393367) (lf 12416393367)) (node (lf 7047028807) (lf 1026943868665102432) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 101164599672846) (lf 128108608413863) (lf 128108608413863)) (lf 3227993)) (node (node (lf 12013838499) (lf 123151745400884) (lf 12013838499) (lf 12013838499)) (node (lf 101553901350691461164236816) (lf 1022408384944848918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999)) (lf 136347495268359))) (node (node (node (lf 1187975) (lf 1008918473160097799) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795094032) (lf 139653278580836) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709622493385) (lf 11812167728) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114783975) (lf 118760007204926) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 1035947769988956250) (lf 14027071633) (lf 14027071633)) (node (lf 140200551833775) (lf 8486484175180238897236) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 7231862344203410636812) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 1269909) (lf 116556554731564) (lf 1269909) (lf 1269909)) (node (lf 15638143177) (lf 1022413881831981068) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 6051225691885624573972) (lf 66528037642281) (lf 66528037642281)) (lf 3342697)) (node (node (lf 88859811120682653817520134) (lf 1080990361923141684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430150867) (lf 1022413882771505178) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 6493992592248802672672) (lf 17114718383) (lf 17114718383)) (lf 1080959577006932014)))) (node (node (node (node (lf 548883) (lf 139646903238708) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 117661435084876) (lf 3825606697) (lf 3825606697)) (node (lf 121510599237781) (lf 1022435873407041568) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 114359947362336) (lf 2023669) (lf 2023669))) (node (node (lf 10403029131) (lf 123154362794062) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 954875279510765644) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 1022425980218163268) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 9187586568371679461560)) (node (node (lf 10182981044251920580612) (lf 125353386279012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926090784102505085681668) (lf 8265123247394833252438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 7010438366023221690382) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260721)) (node (node (lf 4228128791) (lf 1008901980485697582) (lf 4228128791) (lf 4228128791)) (node (lf 121509793849541) (lf 1022418280012775438) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 5903651740395191353366) (lf 2056429) (lf 2056429)) (lf 3187075))) (node (node (node (lf 106501) (lf 14228168788) (lf 106501) (lf 106501)) (node (lf 95668988559498) (lf 119860995244116) (lf 95668988559498) (lf 95668988559498)) (node (lf 5839052823) (lf 1044959919126413348) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 8117360117232259432486) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 1008922873824018516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 1144026463994871884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455565) (lf 16846028880) (lf 121510733455565) (lf 121510733455565)) (lf 1148555360443678910)) (node (node (lf 1677910037) (lf 117653515960364) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821732469624815622) (lf 1008926171620704346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 8560027918612425900046) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 6509830169) (lf 14227767348) (lf 6509830169) (lf 6509830169)) (node (lf 5302181903) (lf 1022421578950361108) (lf 5302181903) (lf 5302181903)) (node (lf 7584194637) (lf 8117396137233185439766) (lf 7584194637) (lf 7584194637)) (lf 3490021383))) (node (node (node (lf 1630343) (lf 1089660) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 131956025983066) (lf 97318524477583) (lf 97318524477583)) (node (lf 103971162662587912732344344) (lf 1022418282294476848) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147495) (lf 108863462883376) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 1026938371710943318) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297257) (lf 1026943867054456910) (lf 136901614297257) (lf 136901614297257)) (node (lf 794703) (lf 7231790286609372577804) (lf 794703) (lf 794703)) (lf 3244301)) (node (node (lf 12416458905) (lf 16643981356) (lf 12416458905) (lf 12416458905)) (node (lf 5973352521) (lf 1144037459111149664) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 107761669537806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 55528357437477) (lf 1117009263874179124) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085556881) (lf 1022418280549646358) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584210991) (lf 90170288537626) (lf 7584210991) (lf 7584210991)) (lf 819750798618968110))) (node (node (node (lf 1187973) (lf 1026932874287022156) (lf 1187973) (lf 1187973)) (node (lf 16174686383) (lf 139653412798566) (lf 16174686383) (lf 16174686383)) (node (lf 136903762026649) (lf 1022425979412856888) (lf 136903762026649) (lf 136903762026649)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 119855828140122) (lf 1543675923) (lf 1543675923)) (node (lf 1564833) (lf 8412724220483030745172) (lf 1564833) (lf 1564833)) (node (lf 6510288977) (lf 96766418878476) (lf 6510288977) (lf 6510288977)) (lf 3244321)) (node (node (lf 1810587) (lf 1080987063388209196) (lf 1810587) (lf 1810587)) (node (lf 14698520779) (lf 1022431474018287628) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803303) (lf 8117288049742616723476) (lf 136905372803303) (lf 136905372803303)) (lf 3506539)) (node (node (lf 127005875314855) (lf 12214452278) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134467) (lf 1022425977399590938) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 8560036935707285307424) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1144009971790233646)))) (node (node (node (node (lf 1597573) (lf 954863185486839862) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 131955086458956) (lf 11879653543) (lf 11879653543)) (node (lf 121510330671253) (lf 15235022880) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007219) (lf 7231871364596804927524) (lf 2007219) (lf 2007219))) (node (node (lf 11476787339) (lf 131950321729614) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957911) (lf 981896877275037772) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 16845930564) (lf 68725987057755) (lf 68725987057755)) (lf 1024123)) (node (node (lf 954846693886673028) (lf 1080990363466727526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840311491) (lf 981902374833176662) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 5903651735997144842254) (lf 1876195) (lf 1876195)) (lf 3211577)) (node (node (lf 516129) (lf 8265096203806836424750) (lf 516129) (lf 516129)) (node (lf 121510062301325) (lf 1022431474152505358) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 8559982887014198624278) (lf 2056431) (lf 2056431)) (lf 3416479))) (node (node (node (lf 1155205) (lf 14630821978) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292772) (lf 14228095060) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118211661586583) (lf 1022418281623388198) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 8560118003799113007142) (lf 8121131061) (lf 8121131061))) (node (node (lf 96216999387275) (lf 1026937272333533268) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653868811560468630) (lf 1008923970718318670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 16846094424) (lf 15101305045) (lf 15101305045)) (lf 3416479)) (node (node (lf 2214797333) (lf 963870381587218476) (lf 2214797333) (lf 2214797333)) (node (lf 1035937878814244998) (lf 9371972930014716657754) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8707908163813707907236) (lf 8117315068041846112270) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3342663)) (node (node (lf 1319057) (lf 16107044916) (lf 1319057) (lf 1319057)) (node (lf 62127843434573) (lf 1022435872601735188) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693613) (lf 104463671476246) (lf 7315693613) (lf 7315693613)) (lf 116557158711340))) (node (node (node (lf 204817) (lf 112155421147141) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 125359358771296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441764553) (lf 936845486160740400) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523800663) (lf 127555160834096) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 1080981567373705302) (lf 9731956877) (lf 9731956877)) (node (lf 1116994424628641944) (lf 1035953265466703950) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 745559) (lf 82472767504396) (lf 745559) (lf 745559)) (lf 3162383)) (node (node (lf 14698111123) (lf 1008918473160097836) (lf 14698111123) (lf 14698111123)) (node (lf 14027399367) (lf 124808529403984) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 114358739402766) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 125905424130211) (lf 1026943867054456884) (lf 125905424130211) (lf 125905424130211)) (node (lf 1080987069898653896) (lf 1022435872735952918) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523735119) (lf 8117423161029972967450) (lf 8523735119) (lf 8523735119)) (lf 95666437734446))) (node (node (node (lf 1253521) (lf 1117004866834595916) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 17046683772) (lf 1466419) (lf 1466419)) (node (lf 8265118743802991411352) (lf 1022435875017654328) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13872496543863466164312) (lf 127556503011396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 1026943869403299936) (lf 10134659219) (lf 10134659219)) (node (lf 1515681) (lf 1008922873085821012) (lf 1515681) (lf 1515681)) (node (lf 53332555800609) (lf 107761535320076) (lf 53332555800609) (lf 53332555800609)) (lf 3309861)) (node (node (lf 1319053) (lf 954858784151732270) (lf 1319053) (lf 1319053)) (node (lf 981896882577490058) (lf 15234859020) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835899561) (lf 96766955749396) (lf 136904835899561) (lf 136904835899561)) (lf 3408241)) (node (node (lf 8486285992611741450374) (lf 12214829110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 1044959918455324698) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 96767761055776) (lf 132507192074417) (lf 132507192074417)) (lf 116557158711348))))) (node (node (node (node (node (lf 90119) (lf 125353251864628) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 8043735279319965663286) (lf 2751782949) (lf 2751782949)) (node (lf 51132995510293) (lf 1022413883174158368) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587504) (lf 104464342564896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1646761) (lf 116557158711374) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 7896161338824648720460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1022425979815510078) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 120960238452816) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 1144037459715145824) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 8855473099850629562452) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 5534689832924518449166) (lf 123709890896033) (lf 123709890896033)) (lf 3522861)) (node (node (lf 1810573) (lf 123156980039726) (lf 1810573) (lf 1810573)) (node (lf 51132458688525) (lf 1022401787338113038) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855486620552901755048) (lf 104463537258516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391859))) (node (node (node (lf 1204363) (lf 1080963975053443126) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 15033172046) (lf 15637749925) (lf 15637749925)) (node (lf 9002984002601856041108) (lf 1022421580024102948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056419) (lf 7674674287159932289060) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 9060712526) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 8486529206778466173004) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725987057749) (lf 15235334214) (lf 68725987057749) (lf 68725987057749)) (lf 14020088513050675347548)) (node (node (lf 118209782145171) (lf 131950321827952) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670170696942895236) (lf 9150666042126304673878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 6789122473134578204686) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 221199) (lf 981880384600621102) (lf 221199) (lf 221199)) (node (lf 8707800064226900869260) (lf 16845488142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 8117288050842128351254) (lf 2056395) (lf 2056395)) (lf 3383707))) (node (node (node (lf 122887) (lf 15301927012) (lf 122887) (lf 122887)) (node (lf 26941189349391) (lf 126458199326806) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076770979996205891734) (lf 936839988602601510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 127554489745446) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 1117009264881107028) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750364184) (lf 117656066375758) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510305359) (lf 15571116136) (lf 6510305359) (lf 6510305359)) (lf 3211529)) (node (node (lf 5973155865) (lf 1144014369366392876) (lf 5973155865) (lf 5973155865)) (node (lf 4899528773) (lf 1144034160576266330) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 8560081961807954444302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)) (node (node (lf 2617548835) (lf 1008918473160097844) (lf 2617548835) (lf 2617548835)) (node (lf 101553310987325458780586000) (lf 1022401787874983958) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177933) (lf 114359276273686) (lf 16175177933) (lf 16175177933)) (lf 125353251864620))) (node (node (node (lf 598057) (lf 981896877879017548) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 1044959919931719728) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130791) (lf 120958627840056) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 1008926172358901850) (lf 11879456909) (lf 11879456909)) (node (lf 12819292335) (lf 139646433460302) (lf 12819292335) (lf 12819292335)) (node (lf 712783) (lf 6789122472035066576908) (lf 712783) (lf 712783)) (lf 3195157)) (node (node (lf 1319067) (lf 8322138156) (lf 1319067) (lf 1319067)) (node (lf 15638012101) (lf 1022405085738827788) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 6051207677487115059220) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)) (node (node (lf 125355601207428) (lf 1035953265466703924) (lf 125355601207428) (lf 125355601207428)) (node (lf 8855446076609772716176) (lf 1022405086678351898) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194287) (lf 118757591285786) (lf 16175194287) (lf 16175194287)) (lf 1008901982968873006)))) (node (node (node (node (lf 286731) (lf 136348368306228) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 9150620988537844842550) (lf 3288670245) (lf 3288670245)) (node (lf 121510330785989) (lf 1022424878290599968) (lf 121510330785989) (lf 121510330785989)) (node (lf 1085497268139327664) (lf 8560181050895361425440) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812045835) (lf 119855693643854) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 8486457149184428113996) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 1044959920871243838) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1121531563521933528)) (node (node (lf 7748434236364146507923) (lf 1117018060839911524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 1080980467123880020) (lf 1613893) (lf 1613893)) (node (lf 123709823844512) (lf 5682272792713718054926) (lf 123709823844512) (lf 123709823844512)) (lf 3522863)) (node (node (lf 4228128795) (lf 918829986730311726) (lf 4228128795) (lf 4228128795)) (node (lf 51132458639373) (lf 1130494775464869902) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 118757188632596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249))) (node (node (node (lf 1597587) (lf 13691314252) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 16643981390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973401671) (lf 1022431475628900388) (lf 5973401671) (lf 5973401671)) (node (lf 1859763) (lf 120957285662756) (lf 1859763) (lf 1859763))) (node (node (lf 9887797121270329483268) (lf 981901276059746388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802505322647) (lf 9150621000632472748108) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709890978005) (lf 1044959922079203408) (lf 123709890978005) (lf 123709890978005)) (lf 2089087)) (node (node (lf 963870386017198214) (lf 139647037456508) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 56630687948871) (lf 8412724223781565628506) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 8117288046444081840142) (lf 130307766132933) (lf 130307766132933)) (lf 3260741)) (node (node (lf 516119) (lf 1144009971320455214) (lf 516119) (lf 516119)) (node (lf 5436465223) (lf 1022408384810631188) (lf 5436465223) (lf 5436465223)) (node (lf 1941613) (lf 8117315072439892623382) (lf 1941613) (lf 1941613)) (lf 125353386082309))) (node (node (node (lf 1171591) (lf 16107233392) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 123159932829786) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287348821) (lf 1044959919260631078) (lf 53332287348821) (lf 53332287348821)) (node (lf 136355885383892) (lf 8117423173124600873008) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 5435957263) (lf 981902375437156438) (lf 5435957263) (lf 5435957263)) (node (lf 12416639145) (lf 1117012562409111630) (lf 12416639145) (lf 12416639145)) (node (lf 8523620439) (lf 78074720927756) (lf 8523620439) (lf 8523620439)) (lf 3326217)) (node (node (lf 14563877015) (lf 14630469676) (lf 14563877015) (lf 14563877015)) (node (lf 5436416069) (lf 9371972933313251541088) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 8117423154432903200782) (lf 131407143297191) (lf 131407143297191)) (lf 3277145)) (node (node (lf 12013854883) (lf 126450682937396) (lf 12013854883) (lf 12013854883)) (node (lf 123709085556937) (lf 1130494776001740822) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 7010483408616565243930) (lf 7584211047) (lf 7584211047)) (lf 8926494764))) (node (node (node (lf 1253511) (lf 1008918475777507404) (lf 1253511) (lf 1253511)) (node (lf 11216124826914660876304) (lf 131956831289446) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930389) (lf 16845766704) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783959) (lf 120959030493246) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 1080983766262743130) (lf 14027202705) (lf 14027202705)) (node (lf 139650796011694) (lf 8855419056655101018196) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321753) (lf 7674584201973245181964) (lf 6510321753) (lf 6510321753)) (lf 3326229)) (node (node (lf 14832328853) (lf 117656066375724) (lf 14832328853) (lf 14832328853)) (node (lf 5302231115) (lf 1022418279878557708) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 6051252713483388846100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359083)) (node (node (lf 88859811120685952419553286) (lf 1117019159478976564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698586323) (lf 1022418280818081818) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 6789140497428692369440) (lf 1974385) (lf 1974385)) (lf 1116988374025961518)))) (node (node (node (node (lf 1138821) (lf 12214902838) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 119860458373196) (lf 7046832169) (lf 7046832169)) (node (lf 134704738771141) (lf 1022438072430329888) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056437) (lf 118757993938976) (lf 2056437) (lf 2056437))) (node (node (lf 11476770955) (lf 125353251864654) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 8486466156383682871372) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 1022431477776384068) (lf 1810525) (lf 1810525)) (lf 1121531562716496056)) (node (node (lf 10182981059645284720644) (lf 1144039658604183652) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97926681079912863791333380) (lf 8412697199984778100822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 7305586271203111387150) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 270359) (lf 1116988373153202222) (lf 270359) (lf 270359)) (node (lf 121510062301381) (lf 1022425976594284558) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 6493947550754970746902) (lf 1941707) (lf 1941707)) (lf 3219847))) (node (node (node (lf 172037) (lf 14228185172) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748119) (lf 15235055652) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389599349) (lf 8560081975002093977638) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 1026937269984591877) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1008922871206674510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 1022438076188426328) (lf 14832853205) (lf 14832853205)) (lf 140204511772862)) (node (node (lf 2214797335) (lf 918834384642424876) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821735768226848774) (lf 9371954915616207143002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705543946405) (lf 90169483231246) (lf 134705543946405) (lf 134705543946405)) (lf 3227975)) (node (node (lf 1297089471455625232) (lf 14362001460) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 100949364581849158054887438) (lf 1022425976996937748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 101165136543766) (lf 7584194605) (lf 7584194605)) (lf 1089580))) (node (node (node (lf 204807) (lf 1106044) (lf 204807) (lf 204807)) (node (lf 105015240155279) (lf 136354072559706) (lf 105015240155279) (lf 105015240155279)) (node (lf 103972048106303450790821912) (lf 1022421580829409328) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147479) (lf 114361021104176) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 1026938369496236039) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 1035951066443415630) (lf 136901614297241) (lf 136901614297241)) (node (lf 1040481) (lf 7674512144379207122956) (lf 1040481) (lf 1040481)) (lf 3260685)) (node (node (lf 14563942553) (lf 1015852) (lf 14563942553) (lf 14563942553)) (node (lf 7047094345) (lf 8855473108646722584676) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 8117459183229922230286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461)) (node (node (lf 55528894341157) (lf 1008923970718318644) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178579089) (lf 1022425977131155478) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735143) (lf 91269800181786) (lf 8523735143) (lf 8523735143)) (lf 819750798753185838))) (node (node (node (lf 1253509) (lf 1035940073541779532) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 139654083887216) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930377) (lf 1130512370469748792) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577650871) (lf 114362363281476) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1144034161180262490) (lf 1812111379) (lf 1812111379)) (node (lf 12819308705) (lf 8486511196778003169364) (lf 12819308705) (lf 12819308705)) (node (lf 6510288929) (lf 7674674273965792755724) (lf 6510288929) (lf 6510288929)) (lf 3277089)) (node (node (lf 10805747853) (lf 123153624596524) (lf 10805747853) (lf 10805747853)) (node (lf 13758980235) (lf 1022435872064864268) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 87970862596116) (lf 132506789404841) (lf 132506789404841)) (lf 3539307)) (node (node (lf 127005875298467) (lf 119858981978166) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 1022431474957811738) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 91270202834976) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 100064484048948)))) (node (node (node (node (lf 1138823) (lf 963870384741597238) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 13691224140) (lf 12416524455) (lf 12416524455)) (node (lf 134704470204565) (lf 16845635616) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056439) (lf 91270471270436) (lf 2056439) (lf 2056439))) (node (node (lf 13624270987) (lf 131950455947342) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091751) (lf 8412724216084984234060) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398294605) (lf 1022431477910601798) (lf 51133398294605) (lf 51133398294605)) (lf 1040507)) (node (node (lf 1237015) (lf 1117019160351539302) (lf 1237015) (lf 1237015)) (node (lf 125908377182403) (lf 9371927891819419615318) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 7010456380421731205134) (lf 1892579) (lf 1892579)) (lf 3227961)) (node (node (lf 1812127759) (lf 954858786836348974) (lf 1812127759) (lf 1812127759)) (node (lf 130306960629957) (lf 1022435872199081998) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958091) (lf 84672461881366) (lf 1958091) (lf 1958091)) (lf 3441021))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292748) (lf 139652204838996) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 135804116066455) (lf 1022421580158320678) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 101166210285606) (lf 8389566565) (lf 8389566565))) (node (node (lf 783705509597364358) (lf 1035944471454072916) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 1026938369496236110) (lf 1515577) (lf 1515577)) (node (lf 15101305037) (lf 1044959922884509788) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 3825410069) (lf 981884780365135916) (lf 3825410069) (lf 3825410069)) (node (lf 8486466154191170060422) (lf 1035947769384976474) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 8560036925811680657422) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490125)) (node (node (lf 15100813457) (lf 16643981364) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434569) (lf 1022438071625023508) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389501005) (lf 107762206408726) (lf 8389501005) (lf 8389501005)) (lf 117656670355500))) (node (node (node (lf 335889) (lf 112155421147143) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 126458870415456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136903762043093) (lf 1022431476434206768) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800631) (lf 8117423177522647384120) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715087) (lf 117656670666838) (lf 10805715087) (lf 10805715087)) (node (lf 1564735) (lf 125352647884878) (lf 1564735) (lf 1564735)) (node (lf 8523571279) (lf 84671790792716) (lf 8523571279) (lf 8523571279)) (lf 3211535)) (node (node (lf 14698111115) (lf 1117004865827602476) (lf 14698111115) (lf 14698111115)) (node (lf 14564270279) (lf 1022395190134030348) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 118756785979406) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 92370051022980) (lf 1035951066443415604) (lf 92370051022980) (lf 92370051022980)) (node (lf 1008921229187940496) (lf 1022438071759241238) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735087) (lf 8560145018799807512602) (lf 8523735087) (lf 8523735087)) (lf 95666571952174))) (node (node (node (lf 1384593) (lf 112159112527948) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 954875276826361932) (lf 3691421747) (lf 3691421747)) (node (lf 9150593986187843240088) (lf 1022438074040942648) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 13872496543863466164280) (lf 114362497499206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 1450145) (lf 8486529211176512684116) (lf 1450145) (lf 1450145)) (node (lf 53332555735073) (lf 108861046964236) (lf 53332555735073) (lf 53332555735073)) (lf 3227943)) (node (node (lf 14832377997) (lf 11677581358) (lf 14832377997) (lf 14832377997)) (node (lf 1679437) (lf 16845471756) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 7674674278363839266836) (lf 136905372803273) (lf 136905372803273)) (lf 3457393)) (node (node (lf 8486322021408760414342) (lf 139650191573046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972369429) (lf 15234973722) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 8117396142730743578656) (lf 132507057856721) (lf 132507057856721)) (lf 116553870114823))))))
set_option maxRecDepth 524288 in
private def p25117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c7c2668ad29233133c2698aba914f245c2ba858111d6167448c860b13a2229a4edc9db152a2a9424f8afc952b126424d8a9493b72cd454e84a515e5229e30f86170d2616742d486a30d4a229c4ed8629169e0b9c575826103fe00c4016833d1db62cf2575c61f0c2e1a4c071808908d62baa389c71f0e252d3e30f86170d261a8c35288a718523b5c5a74eb189e63312369cec90da530a659689af134e13244d54b4f93b61a8c35288a7169e314c5d3824b18dd2d3e314861f04020ab40fe8031067a2cf62258aea965b11e4497c3db0111229e47a88a7125d276e30f86170d26324c16f885713b602240ab830293b70b7c076830293a3167448c860b11d62744169885705be16a42ce89db04c6038c75149db8d4627f453e82e11315274648b8581108e14940f386a50d462744596897312f6137c4b349d18d4a1a8c4f989db09be2742596c1d705e230a238dc7930e352c5e32387898f261e2430947958f161d3236ec7950db92bae35286a315372a6c5758b46923323ac30f861712321a4c16d88571df1246648c86a3162e2d5435186a5168e131c5734b178d4624643528b4708ca2bae59684d915cd2466352891908ca2a6a56fc7970da52a6e54d84db1df52a6e58e84e515a124663528919166a134c568491991d6132448c846b09b62c8248cc9051df103ae0ab80eb0111245e2ce89170c0d229e26f88a6922f185c30f8f0491d7187c2ce86170afe181444cc3690d1d21ce0768088908f187c30b88470d2623ac4398157183d21ce47586170c3e211c348857f0b021a4c7838adf183e21cc54d8181198921ce2ce860b196a21cc07580891d72013c6548ba707622262475c6170c3e211c34886931e0e2b7c2ce8917123223ac3058aeb0c3e185c34986910b0215fc7584aeb89f232d256acc0103162f92475c57f0b021a9454d8cc50a062b5457584c307ae13244754aeb8d4a117c26784c9162d2a6e3528b3d15d611bc54d849d15ab2b547864a9b91d62cbc1eb84a915352cf635284a1094e2b544754919922e185c30f88470d2215d42bf86931e0e01bc235814f12322f92575cf1515c3127457549198d4a0d046548f17086a2c5a48bc6a31e0e185c30f88470d2216042bf86a5167a1a4c48b8b4f098e2b8248bc6a31232245c2ce84791e123be41ed860a91d723ac47480889e2f136c26f8abe9d633ac423c8a5c9d6309e47588f0d91f623f40444eb18d4a3ac423284db11b2235477c4eb191d623a477c48479e0e211c75882fb18dd3ac6104820f18a6078461c48479e1a1a3465e85750afe3c1c2d4859d05e20bf417d82db05a6324c60f860b18de051406b8f17198a13f456a8eb1108e314c12f82490fd1211e4238ea295ab1a9435183db15aa2d3c26f8b2e9e2f16743058185197a2f1478b83fd1e313c5e78b8a389e33101464e8043072e0caa78bcbc5006e32f43148617084e010c1cb8325060e32a40ba804d0696300403480f70d971b2c08a87790dd53b360348ecd0e9d3c565758af509460f4c5464f0f9e1e1b22789c355028a140422c83cd1e231d34787c78b0e8921ce65a85a7008600f41d38c9d16fe0e2c4394f0d8b3a3c2e17d86069e13245c48c80889e0f187c2ce86170af2181c782c2fb0d213c0e071808895bf1a8c5ac86a515be2cea780c2f30c152b7e26f8ade9dff05640444efd84ea0c0a77dc4df158d3be613c8277011110ae15e82b5020a053409544238846186c2154ef78d4619b42f486b49deb03bc04447678f021d9a779c5f504ce097a778c5a30c5a124a777c32f0a8d3bb607080c09dd73b34034471f8f161c7a774c2270b151c8e3a987229dcf179c30547738ee6163a772c5e50d653b8e2f3825e93ab19bc359479b8c82275235ec6bd0f353b8630e8631084911fe2f286b888f70414098444988f6021423f44438892188c2214edf8d3e1a9c38786b18d3e196c2eb86b08a97146c2a542ed85da1ad23d5c221043614ea3b7c51f0a4607f2361c6c30ede163a3b2c7650f553b76290852300653b562fa879b0f3a1df23d2c69f0d611c3e76a87a48d831b0438747658f261d923b8c7710b1d3b6e0a781289db30fcc2254ed781c6030a76ac7a70f311c363c0870c9da70314061802700fa04aa768c0fd02393b3e16580690e423b363bc86ca9d970c1c19e41e18082086c0f04ec98f2e1bca763c3f3091d040e08181010c653b16094867702553b0e1ae83e09c1f189431884409c1715341b08eba83c307240f04e099c12383c1a38e0a9c130d341a98e089d1f3a3c1a08ec186b60d741d140018022000420383149d77014c75d4ebf80a6087c0444ebd86ea16b275dc1ff00620cfa75cc05506c2022275bce1b0be2385275ac51f0d4619b431946f98f2e1be2757c0531d5d3ace10d8053039207fa758c053043e3abe0ff801b01113ab6029821d04013aae0088007000201a419886c50e671e543994ea98d4619947524ea7879e0222752c5ed05d61ad2751c2d905b60222750c36b01111dd603e847c8d7f1cfc2c786bf0ee90f8e14082cf03e20ad21eec3dd01020f8a296c5190c8e16f42964e9f8a3a14e274ec6770c653a6e352837509253a661b2868e9d2f147419085409d2b190c2e086a88a5b075c29647718f3a1dc2749c30706b6192432583269d231e9c3d24e8f86160d0a2c2c6710d75160e2c180870b09) (q (ReplayFast.packedGroup 6 0x1cf238bc7530e2d1c063a987008dfb1d4c37e46cf8f2e1caa309c7850c25163e3bb858e80d31b3c03446cd8d9a01a2363c6c700d11b1636280688d5b1a74356452b8a3214aa185c05506153bee0278efa9db7014476d4bcf8d462f3a35ac6a30d693bb60278eec91d7147c4754b858b8e2e1223fc6a308fd3b963518ee493ab1a8c4ea4ec580a23b123d5c51d0f553b4601f8ed09d970154765447b80a211ea763c6a51d8d382e1108e0a9d4b1a8c75241fb80a607ea0fec05303f907fe02981fe8407014c101433f80aa0cfa1a1c05506850cf602a833c8677015419d434180aa0d0235bc6a30d6d1ae635186b88d671a8c35946bb8d461aea2c2c6a30b090806029820089231a94248448f8d4a123a24ac6a509291236352848c89271a9424941d18a460742062c04f0189156628f855882570144095412d80a204b2098c051026104be028812e8187013c06140bf809e02fa060c04f018102d601e80b4823b00fc08e412980a204a229dc51d0a7514fe28e853e8aaf147c2ab45558a3e15522a9c51f0aa5077e02081de83cf01040f341e38082078a0f2c04103c90c9602183248647010c191432980860ca2193c043064d0cae021832a9d2b1a7474a453d8a3a14f22a0c51d0a813c360278f0c9d931a747644e1f8d3a387a642c041190914e62e285389de31a94778476f80a61dba749c0431d253c8e325847c9e4337f46ed818d1a913c7e05f809d013f027c2d64dd79bae37dc0c68d409e3b358c0c68dea9e3707ac2b08e469e33397472c867b1c993c5e19f8521061a18ca78ac633021e3c3e2d28f0e91a3050401d88d09e1f168c0528edc8baf175c2a44f0d81c63bea185c30b06793c1e30c86210d1d3bee04f80c09daf013c02982609d931a8452c4e298b7a075c11e4e1f8d421a7c5a342d780aa110a16ac2d705a920ae334864b08be1a4a34cc64b10551a5e34b86150d3134be344868702b51e7623b879c997b053c0a68692881f192c20786329953192c1f7863285ab0b540444c9d8cd6160416a8690990b01c401181e298ef014402982bc98b737446d3819f1a5d01ae0358ea918a72164622c4eb106130e642c8c2989ae2102035c7f9008614e4422806b0f6e1f6430f8bcf18520b9442c4c298082075c715406b8f6e1fe40218539108a01ac3ec4be5905a12ac41a4b8f807e010c5c7406b83ae005c03a806b017e006c03c8be503fa0bcc5a74be5808234dc1798e1f049638925ecc61b086e1a4a5e9c63f0b721aa634e86a896ff147c5bf4bcf8cca1ad2382c7810e092e660eb8e28971f11bc2114b85807a010c1e983ac8d571a743554b7f8aea199c4754b4f8aea178c3034b3d84323b3a3a0c7810e81234620288d096470a1431947038eb21e4c38147098f4e1c22579c527198d2bae1038c4e952b2bac034491780d22bac05746b58bca1ad2475c5e30aa9229e1f784b70851219e33484650d1d211e2f382750c0d1f8e169866b0d2114e628e86490af214e234dc4df0f75187e30f89170d461a6c30188470fc61f42423c6a50fc61eec26f87c09047117c22047e3807a01043f1475b8f021d6a3f1cc6f187208ec5bf469b8c3e00fc01e8043122e156c42386a50d4618a42d38617074e1f8c34d88351056208c4418867099221aa411c03d0086208a34dc82d0c7e16e428c869b062612ac29487590f261e7c356482b88de109a411ccb5193a0e2c5bf47e391e624b426f88a48a8f175c2a346c98f161b2403443cb87961f5e78780688d4f1d643c9879e8c570534044461f922e1a9c315859d0c1623ac30f861704f23be4751869308d611e454a425384a607f23cec479011118ae02780550c561a343eb88230fc51e1e3ce87870c25208e65a8ca907622e9a3f1c62900a2015430f8447111a32f42198ca88faf01445f2462b80a6014435286a30c56187c15c87d717ca1f8c14a8c848fc7014c62947d79056208c26f881a8d4f211c453891711d61a9c30f86170fae1a4c30187e31d451b2e36580688fc732f463786290c3e16a42ce8051009e014c02a8be5174e314c1308ca9088e092c21987e291a31d3408a874b0dcf1e5c37346a791d6211c48b88a70fae180c2ba855b0cf201b406380e901da0f6c07183d70d4d1d361a884588d4f18fc2dc85250a321a6c6378cbd183e2dfc5d38145006a023402388d10e9a1a9c3d087810eb614ac294820f04760d4403480a915d72b7c363474d87fa32f40a286290c2e125c27e84211d9632a41a584590e9a1e2c54cc6f5036d2346352832b098632746628401071e13f454547d78a4a1a943eb80e901da0f6c1eb8a9508be0cac2618cc5193a307c5bf838f1d622bcc54c47df893a2bca3ebc68d0c0616042d4859d15d611e42328b2d1d720144027805304c22c8c3eb8bd3170a2f6412583b50fbd1f5e02787d711a22e623ebcb230fae234621a88d08faf014430f862b00a60ae42ce85a9009e098462d87d718ed234635286a3111a238c26f88d09647014c0278051171e2f3c6228435076a223258acae909562a62579c4a309422a2a575caeb0b3a013c2d4805304c2014430f862b057232146378be5174e314c3ebc29504961f5a575c08908d62a563518a95154b2a9426284c709922b22552caa515b613645914aa589b6137c55e4a958d4a1a8c54a8b37153b2b2c2728b14952b1a94351891913a3) (ReplayFast.packedGroup 6 0x414c2bf90558c1a0c0434b50539d4602242c08696a0a304a4221504f8cbe1e92826c3750919412e01681e28c1f3be4306c60f0b221832824c5c707a61812823c6ad208b3d4c33e47798ba6146c2b08778a087053409747558eaa1e62820c7a10eb217ca54cc6c9153140fe2ba87e29d2f193474b503d83fa0ad281dc0d304d602a456f871087ff1c643a98789051a0ffc34050398bca27527bdcf7b06460c1c22050378e7e1d7274cc32b06ce3a6281ac22703cd40ce1ba837906493cb626083211e5a108c214836d20630fb4241502f8aca14a2815c6430d5140a619084288d0740a40a7812b1db610dc154868292db0aa476d4969a05640bc4b4849d12d940be24c84a712e540b62c0806b011140ae4b58971094225da814c10702121a0e34386830c65409e14381d88d0b0534346868b0d0a15541519025825a408e08481070c653f9e0a78fe6a04316442cf83a69f33161c7cc858c875b0eb42cb83a4a03f044c162901d8e461bb280dc007015540660a6821f05460b7280bc0d1006a012407a86caa02b16642d583a8a02717fc2fd85ac8a5f0d9c2e3852ea0231a347fb900f8b8a1622806c5030c151bc639586f0a01717a435d5009862a1cc436d50078b1640160418482a00701f4241439d873a0f9a800c0e907c93c8e79186909e770dd479d4fff8c2a188c2124ffd8b22167c1d44ffb82ae120a7fcc08700fe0f9218bc55d062d3fde346858a9dab16cc76a4ff5869a1b227f9c6750bd607e42aa42bb80a6052407e808903e604a2159c2bb0c4a0aca7f8c22d06da1a342c6440b8816105c319452f8a5e0c927e5c0dd1f953fbe29a83269fdb042c3194feb81ea045237ec5350b19019e032806100ce076437e86ed0db23fa6089800d01513f9e21c812a9fcb10b423e4fe3854a0a743194fe1855618ca7efc6fd0db13f7607b81149fb71b9c08a4fd98dfa1bb27ebc1df0a753f5604680ba9fa7024c06e80c09fa318bc31082b89f9f088c0f14ed59daa1ab2112c22503c53f3633582b487970d5428080d907953f2e04980b495db3f2c57b849d15d93f2e25384a116613f261f984449f8f03340658dfa9f8b03640678d249f870d5465743c9840e0f227e0cca11896151465c4fbf880604527dec2a1025d1d962af845115e9151e32d86b10eca151a3c8c35b0f213eee0e381d88e1f130421246ab8e1e1aaa7dcc14b025d3ede06f80c29f6b067c6944fb38c6e1aaa4f0c6d70dd525d64f08b4b03ae25d27d8c10502553e561188f949f5f28b41dd8a1c9f5b0db42c645ed83ae191c29542ed8ce217b41764fab8caa1e227d4c28103f93e9e169882a9f4b192c16986929f4711bc3474fa18ce618ca3d5c6490f553e7e3218f489f3b199435b4f9b812600ca7ccc6670ab13e5e0a48128873f0e7c2d64f95817217841284f93810e020c2424f338c6e3cca7c8c14f025d3e3e21284231f1b19341924f8b87da1092389c71304dd3e2603e83e69f0f19bc35d4f85829604a27c1c07d09093cf62e483268faf10a40ab836509050f263eb83c88f533cf43d44f818b7218fc3564f7f813a0312793c3751e4d1eae33387aa9efb18cc7bdc30906453dc633685e90d651eae2b985530aae16442f587ab1ee207ea7bcc3ef08413dde38786a89eeb07340ef4f7381c6098a7b8c1c90a753dbe183833a9edb02e46a64f6b8bd219b42ac8553044216327b4c18b1b7902f611980bd04c53d9e094802701893d966a68d630cf6357a7b1c22103f53d860828ec49ebf07042894f5d862a1cc403447798ef219f43c6c7550f193d6e0e085149eb3026c05f4f578c9611cc3494f5581fa04a27a9c6bd0f1d3d460a681289e9f08b42c34f4d81360312796c5c91e593d2e70d8e170cf6380a366c6cd0e2e09b248bc5bb122d3d262e086ac9e8f12fc28a4f458c9a3a7a596c669010611ac34b8b2d0d253d0e04d8eec9e83026c0604f3f8cca1aca79ec6bd0d5909ce139827101113cee25a8f3987de123279bc2eb1e6b17b435c4f3389523cc62df86ac9e5f17243268f2d86423a7a5ecc64117b13cae3378ea49e53038c0614f2789621232792c3f30966123278fcd31032a346a789c22b0b0d3bbe01781289da704140944e8f8c6e1aa2654c5bf09523b7a1fbc44308820fdc0944c7787e612325ecc4a70d552cb63248586922f0c4c29447a788a619f23cbc22303bd1e4e07080c28f230c1c19f478b806a245a3c2c04f1e3d1e061ec8b2c885731dc215477f81b23c4a3bcc6611ddd1dde02a8e8e8baf146c2eb47738c462f623b5c6a519510bb635182ec8a8f146c2a3425380a6094a3b0c0511da514a628c8528822700dc08941db8072076a0ecc03903b10c5e01d8316862b00ec18a431980760c62056c035015902a601a80a8815700d405540af806a02ba091c049024502ee02380ba83db012c0f64117806e045a18dc03b063507be02581ee822b00dc08a4333809a0cca19ac04d06690cc60268330866f013419b45498a361522309c7a70c251d563d387608e5f1de439746fb8ef21bea36bc7790dad1ce63bc876a8e2b1de438a47378ef21ce2396c78b0e591bfe3c586fe8dd31e2c37447298f161cda383c7290e0d1cfe3aa873e8edb1e043b947598f021dfa3a9c7930f211c663c987188ea31e4c3ac47278e4e1d42398c7270e611d1e393876c8e7b1c9c3a3472b8e4e))) (q (q (ReplayFast.packedGroup 6 0x325e64b8c99069e32ba575cfe915d630d280cc145027a2ef2705c0dd1c15405e28e85231f9d27c60a98415090927be4f889ee9fd3084c1068c20992f0d5c1a98c969eab034406c8b749e2f1b9c7f44ecd883a0e841944ebb995e140465c4eb38096011c5c64e0b812602fa6a6cc0f18ce08246274c0f842e083461d4be989f213dc6554b09976e10cc5d44b0381ee2342549c24b17452a3e581855d16112a365498a8f0abe2a324f8c55d13e1089628e852304492e9e5d38b490aca2d425d3c55f0ac22d2a55ecbef17d20a1c5d54a9d8a4e303a495c04d00922f5a488cc0b09fa31fa462c6210c5a147c290833d088d22ee6638cbb0cf6320a27dc8a3182e13ec60a48a39146140427f8cb6914732b427e8caa913314742918811844e078a404cc9b080a32ea3ffcc0f080a3052208c51d0a42104419347f1997632cc2808c1c8f9b0e5c3d6c36306491cc614a8bc889f713ec609443d807e10f218dc0690e620c6a3a3c36301d20e641f347398a3a147c03980710b0d0e76074839c8e4b03a41ef46898afe1812342c6210c320dac44c464789d62af22a8c13d041a405a2a7c6470a4e0a2a2a1c6af154a2a7221fcc0b18060a1c5d6443d81fe025476e441f8a3a147c19cc0850106161a158c0ef07c90aae0af815d006507862e886530f49015e02480571a35016e766845480b316442cc826280af2e9c5d2804d009635646a082b10a9a153c2a8841f00ae1a3c34884390d09015e5d28ba7009635040268d590562154420f90230a9a0ce40f080571abe1ffc15581f50816417429f405783c214940258d41203235345d28ba7009a35641588551083e408c2a68d630a86015c02d80590cf615bc3a387390e4a1d3c21f8689025a0a3c16541e18096350480c8d4d009a3564158854d1ac6078469b843d1abe19ec408891103ae1f3221ec04b1a82078469b8ba5174e01346ac82b10aa2107c811854d1ac60ce43ff82ab0c66102c206843c883f01346ac804b1a820ac42a68d630aa20ce45d38ba50c3a192c326901903c2353469b841f1abe102c20d843d9aaa1fc468642b18672012c6a0804d1ab201445d38ba50f5a0ac415582a31a9a202421c843d1056357c32681e1117634dc20f8d62901335340258d41009a35643c88d55118a192c32681e11a6e22ec6b1841f0a4e357c404841b114522ee11088ba918b01346ac87911a9a012c6a08ba71e2e021c1af83611eae357c82e8d631aaa34dc29f905a8f5b012c6a0804d1ab22e9c5d287ad03fe00b40e788c5087a3aec09648c5809a35640258d410f5a07fc01687ff1abe3acc69b83390c96193480c8d4d083e358c45dc3610b11107e326864b20b619ec6aa8811083e228e1438d0c8fff053c21c812c8f5b012c6a08eb31a6e01346ac808701061eb46af8439067e00bc09647ad8096350410f8d4d0442358c041844d0cf61a5c40882871eaa3432344c33907fa015c02d814b029e34c46af84f708b110fe19c83fd009a356402b805b085a10e422b8d5e8673012c6a083390546353421f804d1ab23b4468686891abe053c21c835f09023a4c32486871aaa07844518d628d133b44686804b1a820ce41518d4d087e01346ac87ad080a35541ad86888f5b012c6a087ff050e34dc0f085330c92358c33d88c48d133b44686843f009a1eb46ac4339887e01346ac88bb0872357c19c8ed11a1a1a246aa87ad9d260c1c7b785311256358a344ced11a1a0ce40268d59117610e46af842d087e012c6a084050f5a1ffc8308e0b0a4a078469b8527050e358c6a686892031418602884f709ea34c46ae814b01da022475f821b1a9a0a1c69b505f81da0f7a82dc67b0a4e24427b7c307064d0ce60268d59117610e46af842d0096350419c836106ba0d6c7598d631aba355469b84f50a4e382c2028ed11a19382e005805700b6115418c88d78e5e1d3a45dc8bb010a04ba45dc8d71abe01346ac804b1a82382c6b188bb025a05240a68d0d1a9a1a5c33d88c5080a3dbc6aa48bb887e01346ac802f005a03f419f8d0d117624ae21f804b1a8240646a6867b118a204420282871aaa34dc29b8326917701346ac804b1a82153c30a8e930c92416c6aa8d37080a149c45d48d7809a35640258d411c16358c21f814f06be04b424080fd1d261a2c3248d0d1aaa35340f088a39a6e1fc61438527101110fe0258d41009a35645d38ba50fe2053c21c835f090210fc096802f2046154419f443f80a20ac415582a30d22153478b443d887a10fc31947f1809635040268d59174e2e943f8843d087e18cc81182ab039e228c0ff808320bd228e0268d59174a2e9c21f9023087a357c0258d410a9a41847b88d63114619ec6a6814d20bd228e49584eb11451fc66af804b1a8201346ac88d70a9a15448308d6320ca0ab415181f91aa63bdc6a6867b0fe20b944955065974a2e9c7f0d0230261235e6af804b1a8201346ac8ba7174a1e446aa90651fc23acc7058d370a7e358c29388bb11ae11444884fe185620aac319830d06853aee0428083067e3aec18682b11fc141968338e0b20ca053434b506785620a8c3495065825a382c016869720c7087c0ff50618a9a1544347505f9d8a3f840944ed182923b4282ec1c903bd416e0f181e1044e1552817c541044e3a7a4c7c3c30782263a31cc639205d416607380ef074d415e28981c3038a) (ReplayFast.packedGroup 6 0x44d28b1cc770b3e27528b0c59f22b9457e2468175092945761f98494a2b7364474584051cf5456633c83fd085a11442248e64a2af177c3d248eb9d22078233ac67511d5191e274864695b70f5c75f4acb95b613ac2718aca95b72cdc2708ada8d571aac3d251558c36112a8a9c44508860fd419e515186ea12e463b46619486289c3308a5ea29f19bc35b514d9c2e357c0c98dc8a2970ffc3cf512ba1d60db489545538bd2154a195c36506551afe35f8390a293010c0208540a28f19bc220454b865e152a8a2c37507513eae28d8faa879f0ea41e783aaa28702141f0510b8c92442a6e0c55d1b8145063338552a27f1874312869483db1bfc0f6513d80a601542ac45498b9e158432a8548a27703dc08951398ac2195433f4b23805e00c459145d98a3617643b6513787e618ca18ec031063a442a89ac283006544ce19383aca26307e415a512f853e098a896c0852257020c2c651299f960622893c32d076d0ffe31d83fea24b0d9419151239dee160a890c1e90aa90e061c085f8a23f0c2488f43cf879e0c9a88fc367064544760178160a23704340b04ebd8b8e3af288cc0e7016936962e1876c9a5734ac0d68da49a4f04147f64d139a2636840d68d269a27065c0cd8d129a1335940d68d08a22f33240d68cda8f1b07ac3c651158b22444e2cf83a2a2230d94193510f8baa17d27ebd10b1fae0c8a3d5c6490ae61eac29d853f06b60c1c2e48322a21b054c08e502f843e07f25a2c14f02552cae5a28ae509b22caa707ce0f1db6112a74fd02f0b163a7a7ebd10b010e0d9c7eb478d8caa173c2b085490f1a19fa330c63b0cc1442e2a0902f03bd18fe361877a8a5716e431f852aa21312cc1fdd1030556123c24883fb220f0dec019510583ee0742881c3f906f21232460c51f11823b72753c3d51d4d3c9e1f98f26a203164430a86baa1ff08c41348e951c521e8e38387a2a1fb3ddc3d2492f87b224ba4f5c56513d543ee16086590cfd152e28d854aa0e704f4839502d8afe40b23d4c5b30f5143d62d990f491af0d4446b44578282115a83cc34720f102b610380ac8e6f013439b501f827e407a796c64d1e591d962298764879705141e550e3828e438a86bc35921ad07be10681eea00f0db480342bb807e0aea596c0851659402e337900aa1a304fc868487380a221ca838c13f20e143e609e8114a04f0844813501186da40427fbc22d1fed3e963358fa4a1d3053c874509f844e427a840c157210142260a490888dfb089c37e509d845a42723b1c5090ec53eee1038fba8c7316c431c50f782a204724b6c10712d93f560648fd49f8f033c7e34fc581b63f127dec14d1f79175e32d85d684a708741294057808e015a7b7c35b1edd10461b28410a09f0d74185461f8b2a187a765c35b1d951ea63d4904ea1eb3ddc82750f38cca3b92878c37509721242877c5790c921f8a876c6750ab143ae1b684849dff08a477f50e9887604b2852c323214a0c9a873c64d0a7d43961b48480a13f0d9c84f50e38cf60b2a870c6730aad437e024813b0d914376324853aa1b7014c01981f7025143660718f409f7f03dc0a08fbea1af086486ac1470d91002e01d872d0d92002c18a50d381c23d62137c5ef04dd434614381168da71b4c0db50cf8bde0f827b5cf6b0b0543360128326a19714d481a50c9804a0c92750c22b1d41431e05180a10b59431607683e6a187038c1ef50c18b8e16b2439c14b10e5235e46b831487230dbc1c850bf8c36188c3494773888619a43b98440a17b148428f862d0c42110485dc35d06792c7e8018ac909c22c7a801c4e709ba2b4a132c0812005097613285a104b942e62ea8250a16f15d434b50b59e7a0ea21d2c3a5075217247b750b38a42147419350b181be3d023bcc3c10ef142be30e82b68ef302e46ae46618cc211443bc502b8b6640aa7f5c1351fd53fb60a682a1025104360868feca15b0e34854c08d215142ae2c18e978b923a5a0f7c24f03dd42a606480aaa14f046424250a58b9214ea851c35f011142860268a989fb717bc1ee41ef8a8a07ba3a5c08f01aa2a5484a46f187ae0c92091c1230de20cd222bc4571fb61d2a84fc5350b11235e46b8454a13b056434682dc8a9b15341b0833ca1370d9c193509986c20cea84bc36508f9425606a838b0155424e04780aaa12308b4044508fa04604aa846c1591d7d422e37981b6a11303f40955087844e3ae2842c6710d6d420e1f7848ea1030da42848482a0ff01347fa507d80320084044507b839a0a1282fc017003e022278bcadf1e2d407680e81168f0f0e3c055476386d2417a2a5c7870ec6152a83cc04d060a3d7283bc22d0b1141d609e8fdca0e700dc0db86f30dea1b9c82ec6c9001204527f7c3671fdd3f7e10d905c962b020c043812b025e120c33590228d9700dc36549db829e3ec239ac347060a0cc418a86cf0e691f7e3ef89db162a129c2548a888fbf1f7c4ed40ad815a3f7c7dd507181ee0a1c089506f80fa02141f285c707bd1bf61b386fc8e031c040f6506d820a3b6a3bac0810ee941ae10381c703b541a61f6845f0c96109a39bc7371dd60014198506787ca0f7c832c5c707553a860778ea0a0c310cc5f0505b81363b727f4c05100a63f4264cc0cb17392abe5d68141182927ae2b08afe939f15144e749e98aba2aba4f3c51d0a3e279c4f5856113d1)) (q (ReplayFast.packedGroup 6 0x213c417806d00e620cc1f083bd00aa013c8e4cd5d076a39fa8a0d1c92282216a8e4c4eb10654506419903909ce20ea266d141107e133442d84d31065133641991c9099a20ea8e4c66f07e646f28a0c4c71065421e2f4866d22793c7678e8e1a99f715d48a04cf78082421a678ccf119f633dc14f821f03f546f602880550895227e44f889d006546ae13f82c107fd383e3128e0ea2df12bc8415137a26e29dc2758a2ca2d319dc1408632a26f44dc51684e7235e292289bca2d09aa29827cbc0fd1f2d428e02a90a2a26316ac2cc916e964f12948de4ae395c613545934b41829a3ec2593cae314c62c9c2708b40964f12cc5934b5ba20a14cc2aa4b27964e2d6c2758ae2964f2b8c8b184e7164d449e1ae833ea1db07dc87650b981620eaa7a9c51f0a3a1622583cef703f927462d986a8863f0c7c21447a7812a00ca3aec6a5226d1afe173825f04e6049416882b28caf2a944e84567898a133456845298a321afa188c3110ace14a2322c6570f4d16ee2dd8645094a2c1a39fc73f074512c61ba84b107451cfe0c383a6872316ec3228313094a2b9c3ae873f0721245e48b86449e8f394c2938e2495a713545694f2b9ea63a3a48bc6a7122d2c362ee85df12fd2c1e81b91aa95f712742508afa8d7f0c4c2dd84a50d7d2c061e98f468d7f0eec35f46fb8df61c82547c4b314eb07042884a73846209a485c4a6f81de0f8252fc5df22d1294e30e86152261291e30085ac8eab19542d98561208d15262d985490eaa1ab251dc369056126662e985d5133128ae5808b0d0abe2c1a50dc9eb151d262632586929097021404185870d2d21262bc860c8b9b29cc52f8a470b9a286c79388488b9b1734424c84b14a5173652f8a47239228ec48b87a10e8228ac2e684eb14e917361b783f320722754795916314de17344c48849077a02e48939146948f291c2738a2aa3ab0d7c19f51c9a392297e52f84d51455474e210817b084d431e863911aa3a3009c09551cf820a472e04d8160a39312f48e491cb14e947361749084a1230dac84851cb945613842738a5322c6291a8e4c4eb145545763ba904894e30fbc257848c9093457481c8a751092286c79391c914a521268ae85030a0a1194538845b08c6119c2268a3b207221228aec46514e2116c51d85030a0a118c233844d097e286c537884b14a64574424c84914e9457633786b31e5628ac2cf898901720ef48ae8f4d1ab9212e2708a2a9093194c31d8849109629cc48b879f0f321d4c74886810cfa0afc2ad860f14de078416f82e5060609cc4c451c989be28aa8e3c3ed08be11128e2c12f025219a481151c386ca010c02780e11dfd470634584370c6546d672c8d7d080a394a295c52b0d4e3e028b2c5c7236903d607a86ca86e30dc43b647038a3a1c0a18ec5c906393af63528ebca1c7086487149178c824592322c645122d441614091049fef0db47fb51bf8b8e181a8dec5bb235546ee2c8859723731acc311848ca36712cc0e09163236546de2cf848ca0930da41ef45538cda154a1b9c3d307520eb47fe8373213641228dac3d30c15444e1e984bf22fe142c0dd9112a36714448c291a5810a46927adc3d3097e3d6a8d8c4bf198146be4ea859f1e4946b60cd8d54a3570c4c1c84d89880236228d4c07d07bd3e0e0408f828d7f0dbc35f439187760e428d3c4d515cd469603e83e0a3470c1c19251a19cce398c27f8e02a33f0f042fc519d8ba217ca4adc49d0952256a8cdc4b7210546661a68a98a32f1094214846d064946561928428a327167c1d550fb8c7a43ea889d113090146461b28428a227171c1e9836d06ca444c8245011845a40428c5c4bd2315463e1878428a31b3b2c213518b88b6143a8c4d18502b2143a8c3c5970b3e181a8c2c50f21ca14428c1c3d30c1946062758ad0a2ff12fc1e98510a2f713ac5664f9584d23e52330c0b106ee0ea20a4c149025909f613e866113f145868b089d49edb0b047b65175804245d289cc5e3227145662cf82608cc329948ac866105be18ec17982f122f6299c1758a6112a2261c4dd8269058239328bdca6121eb174487a51218bd219b489051598cc20bc48bd8a4313760b048ac517d8c8e299a8bdcc772072299a8bbc59122ed45e62d986aca2ef3ff41d5836307c945d6037811ca2e701f413d51718476340a8b7c043007a0eaa3c6c2c10f1939b61de8a268cc339b48a7847f14c23bdc3304e6d94ce09f44fc82e31cda453c5338a6512a2170413e89f90cb218ec51385dd21f944e62e29138a2db0dac1ef4e6d8cf20ff42248e6d148545ae56f80ae9b4b0dbc6d24e2984420802381c51f0b06331a2f6c5b104d217b43818e28a2d30b943d24ee784ea3b9a89cc5710c0d441e2f0836f0d85413616881b90605402e25c904c9cdb11447364faba206441c246415f82be0dec24a427d84fa31de2758a2684fb09f45334b498aca2d2213ec2e904f92cc61ba8c7684fb09f45988b3387e63e1c2cf915e84fb0ba413e8b319dee459c3308a6084fb2ccc8b3867120163b2431d8a6514c216cc52783eb09421ab4598879f057e0ad413e8fab14bd2cc62d9863b0d5a1e7c3a991391662138456b4b33a2ce07a477b863b14ca2ccc2508a610b661ab43d087670a92297a599c971166627643aa8e9496672ccc2a48b30a2cf19c417486b4a2cb12ac79851358502) (ReplayFast.packedGroup 6 0x1bfc5b686e30176024436f46e38486092c8f28b6a84db09b4046809121ae2d4c36fc16716c909b605b8f13102214742908367064a0dfc02380bb0dc61b7c38b8adf0156435c5a98b6d21be17bc13691f304122daa86fc6e90a42147484d83fd06ce147c2c38f4f040a089c5b78b690072434486a8b6123ee2dda86bc17d16e93c4e1b386ff24be48ea408c24323ca2044624824b049e317c17c8c8a9023090c8f2836716a61bfc408803516d6092c5b646ff8a3a147c37f48119022090c8f286e90a42147484d83fd008e30ec1268c3f05ee30f410a90d5189647dc5d790d111323082408c6e9008e092c1278f130c06315c40882f718a9204637485210a3a426c1fe85230416435463191f7176243444088c22a1ab0d2c86a4f138a42147484d83fd06ce188428f86190b0e160c7a78f13044e315461190d1176247dc34941ef8a3a147c2908c1306c61f345a990b3064a2d9c1bf8035011a032405586d50da21b7405d824303de4794602824b180e1bfe3018f1283df1ba439483fd008e306c1a681ef182a47dc5d68feb17921bfc605813f04321b2237fc6ff181b0a8c83146ff98360d341969231180a0cdc127842d1f7a30320f7c34d0dfe011c3168619089a435c2128c0b044a300c10990df179203f47cb8fed051e0a8c60681ef1809495e92b8c1ca4bf14742908367213649762608324a4af495c64d525b996e10cc5ef5257816e0ee40be9256a4b302dc92bc18123b148ee0be91d8a3f718b428e85210c320ca41928365084947662d1851d0b2614841d48329064a01cc8ec9127823247d27cdc5ef0b0d3c5e28f8eca974f331c8ef8cb296a71474290836323f52466651843517bd150e48c8542967f32cc27a8cba885f2cfc217843117ad2cfe650843517b903e6028810501f12c2e1af833e95db1884316896180a20154223495b92c2256c4ae47b595da2d4c5858499167d1e9e1888a628c77013c7cd461386d2120a188c51d0a3e2e9a0edc0fd1db90766027923a81f7147c290912681f3148c290803d0f4d02a610e82550edd019e04780d30151003e01b823b01523c5c3da800f00ce1b1a004c6f50e3e1bcc37c86e7027e00dc108828721a2044c16682c50012004c07d80f90cb218ec36481d903b6184c2de87570621495610b907ea4a7095c7ac5251845a1a34781524f8096083436352018196035c5c851f5807e47d28f9c59b0b2648048f991e50c0d48be01f922ea3e747cc2c988471dce49361108f02a3e709d4310861924961a4491082e723e60c0a925c2d320c549263108619226a1a42923c55f0aba2b8a922c193170d48f691e9243831606345c15241852e2f528b8c6210a3a147c30c91710d2148fe28f8523043a07fa398c731181548f65e4819f171148ee01f85230a42026c07f8032a443147c291822103fd1cc63988c04992331449108c90a447166c2d282fb244548e691a8c9ea46348c46084fc39f860d641ab8caa9f873f0c65c5237869a0d2c65c47cd8a3a14843e65235995e151462452338a3a148425b84b9065148c66028545183548ae9158cc6a45f478476850638a3e148c831522d8a3e148419e4c95992a149c615522b98a2151465347ff8ffe2eb2914ccc71936149c61b5227953a306a912cb0317d9488e178825ea4430924635521f8e0e090290dc36d243548761168f02a43708ac7a94f0b8b36164c78552178a3a147c1169216a433166c2c9860aa42f0d9c2c452158a3a14848598329097e4762404c8091785484e5b38c070476300a795cf2b0cfd48461258c04a41f2f1c5c3819317cd48361b68f52a417020403f8f52a3e73fa4310862f056e0ad40a5859b0a3a164c28f860b0c0e0dac0768221205a16228edd1f312b2270c28e91db14d948266328c3304762de2903cc55184a08ec5b752058422085461152018a3e148c9005203861e109a900c27704ea07f28ffc18508413bf61738efca3fb188430c869283e707cc11751fb87320c928fccca309fe327a19fc51f0a4210e419f4c419842149c62051f78832478a378c0430a3a14841b186f105a93f46310862f0a3e148c15b82531fa12a7654e8c02a3eb05dc0b18f0ea3e7147429181e4a03f0a1c80f51f18da602aa85cc5a30b2642e267bc22719ee0db47cc42ab8a46148415551ef850e30c28f6c6210c5e0adc7e882e723c947ae06e8088a3d330dc635823b16f9479e61b8c83050e2f0a8f2c2210edd3eee28e851f0df7020403f858685930b2437d8fba85570aac77851e386ca42ca8f0c16d0232060c78751df8be231aa8eec6210c5e095c12a82b4a3b7075c61b51d98b4618b428e85930a4218641b183650752109419451d7801a43e28b8c69306da3c4a82dc10520b545062af8cc6a26b188428e851f0c32160c1108693189f0db42c34a939526313a843cf831e630da41f245ed846217b2781c36b1ea53a762cc85a10c0d253e1b4892f090925361b48f0290b737c4675823b1bf9215e70c84f91d0d214e70c8e8b0a023a1a427ce571c5a08ec68041f7806207dc19e4843807a010441fce2f22e2396a41bd1351d3920ce2df86370ac24104798482f9292139c27084eb129a253c8b189588eab15fc2c08088899b1334421844d10ae20bc419883b08ca116c7938853106e20fc31b84a109be216c84390390b9a1d54427483b9076139c419482fa282)))) (q (q (ReplayFast.packedGroup 6 0x326c1b386ff167e147c7658b73009a0d2c54c4063801e326c021862d0c320c441b18b532166109408d8119017a0144370812900c6031c06b80d101122d7c5b6822923ba3ca2031cc9b00860c445a9862d0c320d8c85984250236046405e8129051e148429180510066022c28e832506fe003c28f80e500c605144088b77044a0a8c76580ab1862312c7e086d5038e07b2072cc9b00860c445a9862d0c320d8c85984250236046405e81290dc2148429180510066022c28e832506fe0ff400782a1057607645d18b9f17422d7c844835909fa02ac21680e508a90aee64d804300a20d8c3168619216610945a986210b3616943178f0f01c6022479482bb056a08a412f42a199360d8c8598119023604a40288c9b06c642cc08c8b530086166c2d2828f05420ab44f68f0f21121afc79449ed83b22e8c5cf8b5f172a3acc1ac80350cf62cf2370cc9b06220d8c859862d0c32109405e8051016e48ba05ecc9b06220d8c859862d0c32109408c811b0a3a148c4f681e5001e032c28f8c9b06c623143c88ac1157e24ac85983fd16a61b8c05e8b7b16ee2de45b18b7316d213f4219821300b502f664d8b530dc6003c065851d0a420d8c192837f0086166c28f852321521b54364820515d61b8402981ff0066022407780bd0326481414f8bd493db326c1888363216618b430c84250232046c0b6800f19362d4c1b190b307fa18b430c84250a3e23143c88ac117ba010c28e8a9313da32147874a93801e034401a851f19360d8c462879112561474290832506fe2d4c0218523009e038c0198089011608145494bdd96be2d8c0ec89ee967f035c0688b6c95272afc5494ac1a46e32841ac8ca4957f051409b8bdc95271b1c56f80ab16c627be0c58b6493db1b8c4958ba3173e2e845c58b5f17062e5c1ac814509fa084c06889e78866016a49ac04d0096310a451d25b19450c4600788a30366166c2c985151e0e298c3028311198d21ce04380710b11206e28e852303c520460a2876f828631f2371c039006a2da2370c2050ede2baa36fc0d919311b760c68b808daf2bdc2af8af48da332e48308ca48cc330f49208c708b13010c316851d0b26148430c90b3064a109433081191db908be5f0834d17ad080e101822e84db147c4f386e1248e15944f6421b8c5a18bc0b8810e811b013c02185a30a3a164c29083650822056419291eb0751003e046800f1839039636b874e8123477c663400f99360244072850901da003c1b2826d07c9039620891f723f6168c2c983a901ca2e9405dc0930181003e10d925123ee0d9437f8b5301da478c1fe851d0a3e02ec2c4909f249a0814007859b0b4a1b4205dd25123ee0d9437f8b5301da478c0ab80bb0c5e147428f845f0f221b742c39249044e1b7c7dc82f51f991b7e5f18ca723d2479c21a89348dbb164c8168051009e014c7f48b83172a2e3414a881a8123326c36e80910a42147484d862d0c321f340bc842481230d9c04846dd8dba1b7a370c51f13de279a048c5a30c5a14742c985210c3242cc04883248dbf07042c9859b0c0a3c1c6638b3f0f4d024638784c101211b767838c9b017618b428e851f0c320d8c3e690b3084a3b2c85e9089085e2afc560914115891b4606182f504bd003e5c08b5f172a2e445c5813f21a20a1c06989e1001d09b62cd859305fe181a10dc593082247dc8fd85a3075205ee7e98ba4817707045d280df0c423d040618ea523b602ec9198ef0812305dc1d4408d993602340488c9b02f642cc1b1851f1d96329c1d88cb282f7326c05b821b02f618b430c826d03021092136c51d0a420d9420883250b46164c0be83a88437326c0bc862d0f9a186421285090f9a059c310859b0b4618b424982f50d76476c05dc4d31595024628f8ecb076a3042046cc9b0a3e02440468ecb1821023664d851d0a42086c1b187cd16a642cc192837f1e2e2dcc064808d21521b4436e80bb07fa02dc316861904da2f5c0289127084a1b8417a8c8684db42a436a86e9033e3fac5fa8163176d086e64d817d24b107be7658c9e8123326c92b809103dd05ee0bb817b23b102460488cb30c5a1474290861906c61f34859832507fa0dfc13690a90daa1b4437486dd1faa086c36f84250dc21b8c40882f918d5204662b8bb518e2405c8688c268dc303b4284862105be0b948ed86b507c91b7e136851d0a420d8c192837f21521b4436e8fd50c42166c36f82df05ca1aec8ed46df84361b7c37086e386020bdc62b46e198aa0be463846dfa3ee48dc136851d0a420d8c192837f21521b4436e8fd504862b7c36a80c9006a011c02185230dbe21cc3b781e315d61b1c86a813917b91b7e02380b700e2081436390d502722f7407e91f4843709b428e852106c60c941bf90a90da21b747ea82430daa1ba456f80c9006a42cc1fe8047016e147c291824d04961b7c54981fd043e086c1028c81186a43548688cb923ee2f0236fc34d042e1b1c36f813f05ea0bf463846df96a6010c28f85230dbe1b840288f0f01fa2ebc5da82ad04051b861b190b316a6010c37091f702323c3c0298c4b02762f3236fc1330dbe058c370c51f0a462ebc5d481fd043e04e45d946df820a04a40b18baf055a2ed207ac13501e909b65a98b7c81230d9c04880c9019a435c5a986ff16d9024628e852106ce0c941bf826d0daa1b8485490d716a6) (q (ReplayFast.packedGroup 6 0x1665d82a10222326c03187cd1f860aec057800f028a0afc28e8521000a0dfc194832507fa1074042811303b6046c02d842d03da2c247d88bab031e3ef45da41ed87fa41ca0edc18700c5044e64d87cd001e1b7c7e58f54800b326c03187cd0576003c28e851f0a42001406c80d70dbe3d5462f83a101520ca491c84bd154100160318c9b0f9a3f0c088811305760014057800f028a0afc0ed81ed02362df4363806915be1cf48498311176e05bc5fa43118f9a0c440b78bfe86232eec5d583cd076217c45c08f43176107b664d87cd0a3a14847668bbb176e0ec47e98b8083b7018c64d87cd1f86044415d80af001e051401b86c90dea06dc0074005815e003c0a282bf19361f34021851d0a4200141fe90b3065201cc1d08f5502361b1c0348adf0e7a0f1c64f8b7521262fdc05590a91d562e74219905b17b5046e01c803503d902be49a8c0d12550016007814519361f34021851d015e0c440ed83c70e8a1cf4374879508b2046c0028337069610745db803720ea01a45fa80471256416c5cb434b8a3a147c3b28af6866f051428e851f066e12ec4f5888511120f2a19bc85d10be01a2002c72920fe0014199855f11f222dc25d887083b710b4007814519361f3464f804d08662f6c0a68fb117ee0d540ed8bba8623326c3e6800f030e3d52057c14508aa1d2439980af01b2035c36f8c9f18be0cdc0549234815f11543a780af0e6e327a15dcc9b0576018a089cc9b0a3e3b2c0078c9b00c61f3465780d9028a3f0c28e8521194a01340898b7b006a1b1c56f831121660ca4040837f015642a404580c117450c4600781451936018c3e68ebb02262dec65780d91f86329402680350d8e1b9c08883fd083a016c5e0842d0da243e40a680f30255044e652804d001e326c03187cd195e036475d81451f8614742908ecd07422f04194803707fa0d2a088cc9b00c61f347e1800f0a3a148440883110222044c65c8caf16f63aec06c8ecd07422f041948325006e0ff41ad8ca5009a0d2e02d86c70da21b9c07c907517f9044e64d80630622044400788110f9a3f0c28e852106960ff420e811318fa31ec5b78bb30a0203641d08037064a0d6c63a804d00b61b1c21986e717aa41d407c8bee8227018c64d834b083a0ff418881110c42186434a800f10221f347e184bd02260f246558bbd16ee03640b986cb01ee2fe21e4c67b14c614040c38b748227326c28e85210c5a0d2c30c8063083a1c3c192835b0f9a188434a800f009a328464f850102250d5607b86ca8697326c03183110222188430c8695001e1f3428e852106520e845bb8b7516de19ec28084bf14c50c4628e8523040a0c4410c821303c63092188c2050a3a148c640821103b3078c61a41118542003c06888111936018c3e68fc3022207641fe841d20e62f020ecc00f01a200d464d851d1ede428465241119936018c3e681110542003c068803510223f0c15d90a118e90446150800f01a200d431086190d2a204464d80630a3a14840888113177a10741948f6f06fe328483f86d503b1044e33d8a63193614742908311097e0ca2088c2a1001e029c31086190d2a204464d80630f9a3f0c08882bb022619ec5319215062312f453141138226328215dc51d0a420d6c92e8f6e8543003c64d80630f9a2fa2089c219001e034401a8c9b0a3a148c026907f0d8e1b54373811307fa43440f28c30822700d436386e70a3a148c29090b30652021c1bf80ab001a044c0f191ee84df0f5c7dd41d9815642a40478b9f03b22fe2103c59b0b4a147c291821f03fa07fc75f829f01de3dca0f6cb69044a2dba0edc42d086642245ed411b808a147408d855f0ac61ebc034411b808a147428f890b0f6215a403440e58a3a147c2b28561121502f602881da815f0d541e38f1108a9018e0078c9b008618b428e851f0a421864031836721360c941fe842502360dfc44c80af16a605ac05988730b123d4c2c38eb900a2013c02280530cf217bc55f86df017a32ac6188ca1173e312c1a4803907620f2205ec77f17ee062c5ed40af80c618b42908c9b0a3a426c44c8619084a046408d8367064a003c2d1859307521b8c37f8b3f017a02bc6318c651846051427e81ed244203941038c3a83db226464d83670b26147429083250b460ea437f8c230a3e07b47a782a107a623f440281d70f8903961b386ff18c6148428e909b07fa147c9108129187623145e8804b0f22039462c41ed99360d9c2c9851d0a420c942d183a90dfe003c59f909b02320dfc02185231fd200cc04591f0815f02f4007806319360d9c2c9851d0a420c942d183a90dfe2cfc316909b11321864212811906fe046c021852303da02bc02881290066022c05586d50db22b7c38f87170de60a844088899197609bc11d8c3685430d9c28e851f1e9e1bc490b426f84de0a3c28e851f0b0619e40d981b705962442057cc9b0086018c1b3851d0a420c9431686192136109408d88990b26168c1d481ed017a003c37f8b3f0dc60dfc1fe851f118a2afc3c880af197507b637f851d0a3e0814902820f0412161c6128adb184102be49580af047630cc5e58c2b09fa0392057c92b0f1602bc1a58adf19461bcc27e81b6817b003c0318c9b06ce164c28e8521064a168c1d48b7716f213f405e40e58696279a05ecc9b06ce1bfc5b6889916d2083c371800f028a) (ReplayFast.packedGroup 6 0x2cfc05d813d23f60dfc8f183fd01f107be0078c9b000a47dc208808d16a6001c59f80bb027a47ec1bf91e307fa494407ccb7b2116024656f86e723ae02aa046c0071936001420891f723f6168c2c983a9045e0a8c0468091195e319c07c821519010246046800703de024410c821718a907be64d851f06ae0d340f74091845e326c00280bb23c60ff4839800e811b164c151822f1936001420891f723f6168c1d482c5011a024407cc329009a0d2407c408d800e001464d859b0b4a147c29182051a9a02340ff912f03f903e600780bb027a326c00291e307fa0d5407a8bfd01f22f82048c2c501220d24026800502b2164c00382a3045e326c20891f723f6168c1d4800f017604f41bf91e307fa0d9402180b31d7e04441aa80f5064a2fb407c8bd081230b14048800502b2166c2c98007054618241178c9b082247dc8fd85a30752003c05d813d06fe478c1fe83650086147c19480b31d7e1e9c607832508b61e4462c4329993600141b2800f194a0cfc19b4325806e0d5c2f883cd0e8a1ba482e42c5812200140ac859b0b26001c1518609193610448fb91fb0b460ea48f183650086147c62f8caf042e02cc75f8c4900960b141a68c9f0f22116c3d342c5801e326c002841123ee08bc2c991fb0b460ea405d813d23c60ff41aa80f517ee03e45ed40919966147c64d800523c6117c3c88593082211bc0ac859b000e0a8c30491f723f6168c1d48365008602445a880b31d7e48aa151c00519360a8c3469216854708bc64d800523c60d9428e851f064a160c2c3845f040a089c3c882a3001e02ec09e8c9b000a478c1fe81b720e61bcc1a486e705890a8e11780bb0a2e2d7463d8c2f00120a8a192c00724310b1605d8c9b000a478c1fe8c2b21a231d2151c22f001e09b605d813d036d08be003800f01b2035c62f409381ae06da003cc9b000a10448fb91fb06ca010c2d1859301260ea407786ff000e2f041888bb7045e08641068bb3211a2eba117c00f000e326c00291f7045e2ecc0a1809316c2034401a83650b2610448fd85a307521bfc5e082a3009a4662117c00f0126326c00291f7000e2d84068803506ca164c20891fb0b460ea437f8bc101de0dfc02191c31dfe2e04028804500aa42a45d48bb70daa04dc7fa40078546326c00283650b2610448fb91fb0b46024c1d486ff23c6003c28f800701a2032c5bd8b5f1d9602a48e18b7316d6405c5b7854516d20a1c4ef83d308de09b2003c007058a003a003cc9b0126147c1a58329000e3b2c5b9400786960ca4192800f027a326c00283650b2610448fb91fb0b46024c1d486ff06fe478c1fe8043057602ac0458007001a1b2c0cb822f00a20cfc76e810517e908be28f8ecb045d0d2e64d800506ca164c20891f723f6168c04983a90dfe0dfc8f183fd001e2dec15d90a917fa43645d14337832e2f82194c04d001e04f401b85931936001420891f723f6168c04983a901de0dfc8f183fd06ca010c1a6832501ea1b1c36586e7001a02ac5b1901700a22da477f90d116dd0c962c98c9b000a10448fb91fb0b46024c1d480ef06ca010c10c8213041a0c945b7908d16d50c9664d800506ca164c20891f723f6168c04983a90dfe0dfc854901715d602a45c542c5827a1b4c151c0931936001420891f723f60dfc8f183fd001e02ec0ed8b7901a20c4465182c505462fea188cf1719350b160078c9b000a104404981db16f203441b2859323ee47ec2d183a90dfe32fc05d813d006e0dfc8f183fd069a0b145d090a90daa2b7c374907f249e3fac10c8c4d17be303463f42c59936001420883650b2647dc8fd85a301260ea437f81db197e2de405d91e307fa003c021804f0152416c626855117bd0aee06882a3a0ea0a864f0909283b713cc00740bb993600148fb8bc28127326c002841123ee003c5a980bb01262efc27f8bba812702ec0b88c9b000a1044007809303b613fc5d0818d17f5076e0078c9b16a602ec0028411022713cc6564093801e04f405d817101ce326c5a9800523c60ff4208836523ee010c316862f009e024c0548edd01e6043c0a7833f011224d48fc82050456044c3658349069a32ba089c00f027a326c00291e307fa013c02180931dba03cc08a86ed0e46470c291851d1f9e2d4c06c8113185e0a1c63d40bb82e2326c5a98005082247dc8fd837f23c60ff400780bb01b232b45dd8bf720ea1bbc3938489095902ee0b88c9b000a47dc00780bb17563f4c36e40bb81ce02ec0b880e70a4614747e78c9b16a600141b2800f0086076c77f82a1054606345e385230a3a3f3c64d800523ee039c02183651dfe05c455e8b5317ee147c0a7833f011208ac10e8beb17ea2ff41d889ce8547003c09e8c9b000a478c1fe8365172a2e1c5ce8b8b1706084419f8b97009a0d241aa42a1801e047c15041db801e01440ed82a1a48649120edc00f170606345e3411b86923baa089cc9b16a6003c02f80d90dbe31ec05482c518920a4464582571c15018e08b86e7211500160318c9b24be0012088c51d0a4635347e78aea800b0014089820d0222003c08d80050226084c0888205181a076a0f6c2251845076e831829f001e206c61381951795046e0ed8d4d179a062c5f58193032a2e3408d8c3e83b730341128aea8227001408882250225046e07092528227003c5759063053e0a8c647819517c1))) (q (q (ReplayFast.packedGroup 6 0x1fea223c35b069608e426987bb114a12a42a8852a886b00f40218d051cfa0e2c74443e783ae14aa1adc89309d60d2a19fc34b14c6134c450423986b60cdc1a5869f00ea00f4020804300f60cfc531890f10f619342a084350b5e2b8c1f382390f950cfe1ad8337069601d401e804100f60cfc47d886b0c9a10d4481844712020f9c31b84970f86174476a8267109e0ef4449433f8696194c1ad833700ea00f4020804300f60cfc3268541086a111c2d783e7092e115443f87b910f218dc7a485d11daa1e7c1338753109e13d433e44558d3e00f4020804308aa12d449382398ba20f0c6808e2d1cee32c42f98385047218fa25ac653007e010c31b8f330f3e1d4c33e8645089a109c1f783ed0992233a22ac7cf0f923ccc2e883c320810d6e2ad80430082439c47d833f8696134c44b433786960cdc19f855b00823a5c22a850700823a5c03a803d008601ec1f2835b096a0eb222ac34b0ab6006400b801b003a11542b284df113e141e2e3884688ab15a41a544338ac224221adc8ef0aca23a219fc075007a010c03d88a109be23c425a835a866f0d2c03c807b067e179c19b88a109be23c42198f53198d0cde0208e970a0e0cdc31b865308aa19f422685628ad3137c44b44558c6e1e3c35e86ad092e115489886191d7a0aea2b1c03f0086108c25a82ba8aa3075c3fd45079206134c452433f80f601d401e804309820cfa22cc637050e3caa223c077007e010c03d844688ab01dc01f804300f6108c2148b852061111e2119031085110d602080430c9a17142a04433896a44c475e43c9879230e220ec519162d0f3601f8043114d0f261e683c91d490f3625e84b7107a132c42043cb834634421e4c03f00860ec630a862308510e866e78fb51b450d6e1ba906707590d2e79b8858868719bc7e4433f87ca0eb219bc5b90b821f1a198c81911420b043fd43299052204c1608928864b12f45c743118622222c26788928623134c27288d285770aec47284d3111d0b163fd84df10010aee26484df11250a8e78484e5112d09b646784e5111d084e109808904ab31141768858845f0b4c181421d807e010c22d84228437138c26e88e084270bb410d88a905da084c10dc21b09d213ac446421b80aa014433b844b07e6138c27588908427015402884e109ce23dc47186771db107be182806920f21cac1fe8fe5066107b607183e082f70d6c8d1412384aa0874070827a822f409c7ec907081f73b44206841b0c65018630d8615095e46dc359405f85d21ada02ec005061e2022009c0130306004c02e817102fa001c91e8be680bb004c10d803d0a46148431d4013800e0014187862d0c3205ec06981ed042607bc07d801318b2301c5e88c630866474c0c08005061e168c2c983ab045e3192009c21303da07bc07d8007000a0c3c28e851f011a045c009828f247e0c045e48c15183648c46088433164a405c54e4013822e05ec0648007002602a41808b888027045c109808d03da07bc07d800700ba018402f800504da0c0460a8c05246230441828433066a048c39d80130e0109b608b800706022f2208bc21303da001c1368fd1247e188404686190d2a07bc07d90171176147428f8a0d141e282c08b86d084db3f4491f873104da2f8c14a8c5084db3f4491f82f90cc107be310862d03de111a0f6c17b01aa32cc0f6817b01a603240638005061e168c1b4826d02ae0a8c5c8804f0ec6419c1f282c50576005c06042c582ae130424242bb8b36164c3aa860685470bfc136c007183907b60bd80d3019203540038005061e168c2c9851f03da09b4151850901f6140c5e48b89180e304460b808d015210d41c7923107562a5a151c0d5196509b665986210c5a02ec22541ed8c4218b4222817b01a603240038005061e18b430c81ed04260aec16282a31792141c217826d17bd0b16002851f182a2e7c6318507011a02a42178cb71f820e3c54b42bb800a0c3c2d185930756141c60e42a389da034c064800700ba0184002851d0a3e0a8c5c48c07182202340548305086648c419a8a97164a1ccc189874908a90a8e002830f0c5a1864283842f084208bc661421382f6032406a8bdb04262e72136c421045f0e3c2008a868427031c0d18f4117ed07be1ae88c483db147c290834283b70d7c19e417b96c6031c0d181ad16ca3d045af400781a2032c0bd8f5516be001c5b190d913dd001e068817b000e3d540468b7b01962d7c0548b6b01762dcc2a281ed009e416c0ed41ed800a147428f80411212149c5b441db81a205ec5b2817b01a2001c0658b5f1eaa076c0c78b7083b7095c794417b819605ea08bc005061e32542a28c408177147c29090ba811b0dac37f400f860a0cc2003cb3f1fa64802002c08d19360014208800f23c60ff48fb91fb06fe02ec0038b7905762fec021811717be014482d819b1741045e0cb800e81f3085c10c821303da3152003cc9b16a6001c00780050822023427c8cac811b076c003c00f017604f401b80071936001420891f723f60dfc8f183fd011a2d4c59f80f90622045c37986f501222db492a8b72822f003c64d808d16a6001c59f826c81f3003c64d808d16a6001c59f80bb027a07bc07c908b001e326c00291f70822001c59f80bb027a47ec1bf91e307fa1b9c048811716de0a1c44c8b6881f3003c64d800523ee10440468b53000e) (ReplayFast.packedGroup 6 0x3c24441869d04620cdc10e88cd0bb6192c81f892485770c443fc8331008600fc834864b00d60c941e682bb00f207a400d81fb16fe171c021853906760cfc3f087e7098a1f9219fc82d04623b24422821d0bb6173219dc7bf0f8613143e0433186221fe43db883500f207a400d81fb16fe01ac2e380430a72010419887f31052244c491887f03ae07ac1898e1c866301ac2e380430a72211419b882c86230c444228c450b8a452442c86151dc90c461888c5322ce205a194cc4503d21fd48b387d4862301e403b828f05ba1fe442882c100822e643db42e38d3a08c42ed821c858b10cc2b2855f12350aee46f8903098a23ca151c65321f909b625483c31d0d08762df851903ae09b429682a31f3e1e84382821d0ed90a8e1c1838f243e163a136c5bf0eae1d7c3a886c30e0e1e7c12083871f3d08761c282408437178c67d42139d22297a0ffc7d903d307a415181ff0f8107a619481ff03d20d2c10986510cba197c32d821b11ca2084467831111d9086e1a5865b0cbe197432884df10320d2c26f8329112607a416982e711160cec44d4213843609b442688550b820b140ff821d0c820d2c03b807500f201ec2e890fd04260aec171882085770d2c0ff82bb0696215410e84df09420fac74a807900ee01d403d864104261e7c10d869f103209fc8d88788858b07fc162834a86230b9c169833a84370cc41a583110bde07fc0f4807500f6086c1f084651ebd0c460ff834b062223bc26f889c862301e403b807500f6084c42a821d03d20d2c021853906220fac25084df0f7620641a5865f10aa1a7c3fc827f1f3e1e7c20e8896862307fc41e426d84da07a20ffc34b185207fc0f4834b0622087434f8243007e00f4020804309da07042598e2f22b633046818e1901a204f40db86f700121c5473382d305f642744218e5b1d1a085c13541ff90aa08741fe8be50086125c01e83ad043a0c4420381ff0bde01d400b807b07ca070470680c123590cee2328a530d250a362e882e30f5107fe0ff81e90696010c4268539051a135c19d8855043a1f0c401886b11f60c4c12a433b90aa087425584a710d508be13a82e7045d07fe42681e900ea005c00d801d00f201ec2f3827500d6165c2cc80c11e4a0164130833b05ce33ec0ff4337862612ac12a42678c92099a188c31110aa08741fe81e9007e0cc425987b70ff2075c422864904ce2f946c843318696135c1ad432989ae0d2a188c311008200fc03c807700ea01ec10980190252359c0b381971add0c46020803f00f201dc03a807b042600640948d67034635b2136c5c700d5099e02080430b92150212acf9f0d4e14b210ec255066e087442a833704ce0d2c0f4864b008600fc83487bf09b61f04194831084cf0cdc19882670696010c0f4803f20d21abc03b807500f201ec136834b008607a401f90690a7244dc10d4267866e0cc413387f881eb012407a42678696170402181e9007e41a4357807700ea010403c807b1d2a190c3d090f50eb20b7c1dd826721ce09b2133c34b0ba2156c2fa8267067d0eee0f4801b008616648858844867f07a41a586af00ee01d400d804300f201ec19f910b04d90cfe0f4834b0d5e01dc03a801b00f201ec2c8825f03fe15cc1364337866207a41a5807700ea0104021807900f6207445c85390c921eac46488c30a7e150475785b30ba2156c2c885990f7a1ff474a86430f4243d43ac82df1de50cc61988337067e2f4c464433f83d20d2c01f804320d2192c5c78329092e3e0447984db11bd0cde1e4833706950cc61a5833107920cde45884d3110d0cc60f483250f323a441a5881d0cbe0cc417187a486630d2c2ee888686230c441a5421d83d2010c01f90690696087440f429b8c963e8a10ec4e5103107a610e883500ee01d403c807b042607a440b428d807a010c11cc375097241920f4c85103d221541a5869f0ca61edc28c87f91d2a0b0413f914a83d30d2c42a88510c6e194c10e869f00ee010c03c825504721e7c3a982dd03d222e4412880705820a3434041e984721e64748879f0ea61c6c1988255069621544288637043a0104021833f0a7e14f430a861b0b2217140f4829b066e1fda14dc2390f3e1d4c12a834b10aa214431b865305360eec340429b90aa095403c807705ba08e43cf834b10a218dc329869f0086205c146c719058209fc1ff828d080a31ca0f4c653103a22fc3fe8555058209fc0f486810536113408f8431088a22aa19fc2390f3e1d4c42a88510c6e0d2c329855b0cfe095419f83bb8582205a19fc23910a20d2c3cc8e91066209543fb880b0ae20cde40682e303c10cc642a87b70b82214431b8f7710aa1edc2e088510c6e1aa41a5885104aa194c10e869f0f3e0cc419b884486630d2c12a84eb06610cde28d80410086156c2b0853d0b8a209c46191ab10190cc63cf87530f421d9c1a5885510a21ac431b86530cfe175c1488818847321543db85c11d1e214210ec239097a08e410e834b1062139441c4329807e010c1f784af08510a8e34d834a84db0a8c46a421b8d5e086c1364239866e08e4416428b858209fc145423984720cfc223835b066e01d403d83df0abe156c1a58077008201e422a83310f9e248c45281d71fe60eec16e83291c4d0cc62af855b06963ccc3d0879f0eb61c6426987bb113614b47f98819066209fc2a7445589a6)) (q (ReplayFast.packedGroup 6 0xc0a33ac0270509198e0298221011115062a18fd70646150216cc1e7206a0b6434b41cd839a0792103cb270626081a1dec9a9077a2652330c3bd12c5197e040808704f5197633491c6878301047d78a608083010450c83c1142119666ed8de50be237aa32bc1a9035e367a32ac4f909ee3a12170ca67130e0b844fc46519fbe079c138825e8a8307342a0464785e21a4a322c4d509a22b2231fc4d70c8d0cee552833a8a8700bc018828487d7021c041847c8677150c19d8b36838b096478685ac838707140e183eb0a7a11dc28485068c7712f428a43eb838a070c1f5853d07b24152315c3db07b2094c34b86030605183e06280c3005201fc0fd45f58c66108418780048bb302147c445d7a27a24822dad19108490c261b38309064d163e07b901e870316d43ac83810ed9162606a90928b0f42541c590088393014c0e483fa8aef147432486328ae3054c20c90968ad3192434841f583ea15dc33a456384d2443a1b8c6a106e1154e01681de837306f40dc853c8aa303a41f0454fa34a143229ac103221914b629a8df0840f40dc296406781a6082454a8066802f005c103454b802e478205ec0170179152600b894c8557005c155453f802e253a29ec0170ea914ae00b90a28a33005c41b4507802e183a25ac0171f55116600b910888ab005c75343fb802e0fea223c017118110d600b892e8867005c86d4431802e3bfa20ec01720ad0ffe00b8ea087d7005c8294273802e09ca1f4c0171e290b5600b82d4879b005c3ce43c9802e1e021ddc0171df10ede00b8edc870f005c75f437d802e3ae2019c0170065022600b8088827704ec4f341ef868e07ba051c0a306f90e16316918f00090e0e31686230c52186c7f0437385da2c1a1b7c01706d23bd21adcf1f035606646d4434b8cd2470208dc04d023502460688090867f18c4707433b89da195a02fc66f00bd0cc62919168865b18dc2a4400f868e003a192c5d113310c6620d90f6858b171c1b942bb8b3e45da15cc03b20f103ae00b836d045603aa08dc0d9023506c615c8e07036234c215cc19d0336354a14fcdcb1ac2064c70c4299831a3462144c289093a12644654289915e129c47a426784ce241c26a88a884cf135c2758894838f0aa43194117838e045a129c0171d45027678680c301820f941ef809d0bce4302126c0172121092618283470631091e1a7803b01b2050c36342458cd61a5210ec3ed0cd2208a0ffc08100fe162a0fec2b31f520ada0f4c6370c822bc205fc6370c861e6a03dc34f06ae39ca03cc037006a334203bc7530e36196416090fb0532156c8904075849a092c720406b9a8a34f41248d4e8087085409f835480830f0c736403f802e022477f822b0d2100f600b80ef1d423bfc348401d8b8a15e486e401b856e094c15c4019802e0144315401798a60aec0f4803f0082091c00c8ef700d6006c01e80170fe61fac2d9801d0fde19546c984591c61006e02080430a7e440429e401780d6006c03c81e918a6006477b81fd00ea005a035cc5300323bdc035801b008601e403d85870b160c442c8910a80eb39c41278e46807b314c00c8ef7048e01ac162801d123e1574487401d80323e7462940178032005c03a81e9017e354400d807903d2314c00c8ef703fa005c03a80bf057600fc0208d3f1a6a342c12482871a8e0bec6a5401983fe01e403b8c5305d2006416e8289002e01d40f480bf057620c47b68850803301d403d806b00320f946298665007a010c00e90210d650076122882c80330a2462982e900ee006409482471ee2087400e8325053d007603d801d067a091403581e900f21f743ed87eb0fc2099c19781210fd2161c6e0429f80f6007419e85cd002e01d40f480bf053e229446f80b9065e048468b429f83d6198c2ea82bb04fe1a743218831106a20e41f4854a8513314c1748816848f01ac4264245848a01ac44e807500f60dfc1f08c5300f23dc444d8247051222842c5856108690a26629801b0086199488585910d65091e122889b00d6227403a807b06fe0f8403c8587112e157421a424580ea01ec035837f07c207a401e804100f209143f683bd04f6213c3d94245848a170c118836f18a60aec0358247077a249c34e8e950f4217647b8891a848f01d403581e900f209ec03d837f07c2005c05f82bb007a0a24123823b053e3332144c5c3046201d403581e900f209ec2f0836f00f60dfc1f082bb007e01046308d7b1c46317414487711b4a1df43d085f90d52249a122c06b0f9209143e7429f83d200fc01e801b0082335c6778cf3050e09341258cf0848f01ac03a807b06fe0f8400b81e9017e010405c8d32848b16d415d869d0c861aa41de85b50bc20dbc03a807b00d60dfc1f08c53002e07a405f82bb003601e43d087990e821d642fc85f30ab6091c1db8b9b065a441c2a9824503fa34ea123c3bd0b6a07a401f801b008201e412682470496441c6238c89177230b40fd829f050e31e2194ce7b0a4e38ba188c6650d750aee15d81e90fa6311440a8075002e006c03c80bf0ff63dc402f81fd101602e43fb81eb1a810aee035880d03d21f4c6228815003601e403d866d0cca19c40fe880b101e162c78d87f6843b199403d801d1ee20cf403b801900be1194828406b988a01dc03a804300f201ec3fc83110a7201ac2e382bb051e459c194892d0fa2) (ReplayFast.packedGroup 6 0x4442406c07b1531202e3ba8f30865325a4194895290130a546e148078952126c4d3480593562694251899086530ca474648039aaa064c6df480180821cea067c0d501b6033c665473b8e7638523fec2f70d211fee34385348ff3380c6d482951bed1fde193802f2219040e324810321ee1a423fac36d0f7e162c11390aa826b04d409f8db687f312e474d83ad228a0fe41b28f3c8fd31fa472e47f385ea06221f4c6190c5e18b41f447efa47a483a3f6d21117111c1e06b87068fd737346d985f11b8d1fa671c85451ca91f9e2f88e708e5316448c946c98e521b223c0c2d305d21e023b3c6590fb61d9c2f88dcd033e358a3f2c6a106da1eae26187aa8fc3068473547dd8fba220424d88f48fbb21bc48284a311cd1f6e6ae8de5033e371a12bc2570f25039e073803e8fb31f2c32c818b059a1d942f88dcc8fa31f446e98da90342381a3eac675018a093a3e9ccf51a0a17c4680478185da1e023e8c7d11bc206546cf47d1831e3da23e7c07300de120a3c5c78b1af91cde39b87ca8bb3176424147cd83123f4c127478b9b2617c46c647378cb21e2c39b818f0be239aa3ddca8909c229fa3d5c7df0aa73a1c72d85f11d19150672d8d7d080e394a207ce990a82103a14cc7ab044e154a127c2c9049e348c0c98d9e849f06340c58d1a823f038401f40758f76047c14c8c5a80d701d4035824f1c9d1f2e75b8dfc8e6f1cdc6ef818b1b75025604a80b4873f478c1cf47c9a3c61f1a1bbc3ad00560ddc85a47c78b26168c1d147c58b26168c1d5424f849e38d2087c62f0c5a043a0a4c0fd02911f0e039806f08f91c3e024870e8f7b021c3de47c180e601bc2404081810201f424047bf86da162c3dec08309011eee08f8d9a8f73440c15346f7829e1bda3dbcf31074d0b760ac82dc8bd7053c2f547b3810e401233ec143057108ae115867c8f63369c70281a11ba11cde0c781951b3901d603a806a8d970fbc8818f3b232917ae351812b1f2219c481145658aca1584553435f8e6e1b2a1a0c35f0681072e0e581e4813f147c03f82210182030c2f5809e863f193418f4753a0fa1d4a3d7c9c9138a12744e347ab839a41ec2bb4771827a050c3b847a9827a050c6bf47a58daa42a23cec5b3208240aa3cdc4c107560e8c05983e486ab04f41aa4795809a012c0238d388f1f0db47744789806e00ec01a8cd48e831d043c4470f809a1c3a3bfc2150efd1b2e3658d65027235c23c5c78b031e062c6d8478b9bb206546cb400b871e002a3a0c0d70e811e263a080db01a633a201cc037007200d466942a780564472142c1cf054e0a123c3d03322bd1d5e913921312a501ee1a4807a8743382c1d043858c320e1214bc293052e38ea11ac75704691e0633881fc821f043c1db43a187420b223bec5211645197e32f869d0905036601d80d90ef91db6024876c8e53035c39446c98d921ca239bc13d0e6d1dfe149858e8e2f083c10a8dee8d93036c38b400b80161dfc008c03b0d921b541c7878700223d723bfc6d5203507360e681e50a4618ca3bec34f15311dc66bc85f11b050c6e01c852706a60c6a3b6c04d009636b2048c38d01211d963b28dda8ecf35246ed819f1b651d966fe818b1b650d6e1ad8d531c0e064c6de471f8e3e298a3afc0290eaf00b40b047559d4a1e4a365c13f027a04d46d046c38d961b0a3a9d05f02c11d466378c6b0c6519f6027867c8797417c05a43a187420f2c0cc81951a1d1d2e0de83e48b6b10a42da90c901111d263a48e89069a39fa3a4c35706923a0a064c0c901aa350a3a0c74101a20364679474199ca03546fd40cb819634940648ce48e7735740c98dc68e6f050c09b8d6881bb013c06e80888e633a9470547299f8e3f146a1471f8ac22d22065c0d10196332a0ddc1bb037e02221b3cd491bfa064c6d9430786ce0c1c0bd857306791c6e2ca85a707511c5610a8232859b379438a8e14846704fc80e82cc813f08cc04f8260877b17bc4c783bd13211c5e0668d2c8e2b062c6e3470f808e345a383c0cd01a63322380c02701690c3618684288277012409d46ff9b9a064c6b14063827a018a37bc1050259091e373824680b3211c13a80588de30d7c21c814f09051b8e39f84c28dc3055c84b46df89962b4a36ec34f0e950abe07e82af1f2e0aa407d41c7838e04a2157c2af21d11b663ef8cc48433086436c8217041238f236cc2191c66083472542198416086410a8e368da738fc1048e4c8d97083410c8df28d8737d41058e00879736646e781931a3d0e861d081a5031e068468843a1874206340c58d14838f10dc0e3425984b23dfa164c2c9034e0f2a164cd1d035a365200acce319a2336c6738ce1026a0a541058287059100364688405001a00542c346bf827e1b2a207c633081e447a1d9c3b30d7e340c1c48cfc8d7f0e2c1c68e7a876739dc680838f1d0d0ebe1d983af1ab10cb610882151c4907ae0f5832c8c5718ac1ec83db0792094c13b83028d5f190c65446a782aa03b412645a18b5616848dc4549809e1522199c3050e521cb418b833280030e241a780d5078e1d143a1872d15be00043c346a182ae11f234ec08322e51a6e0168027046919d60148674823f047c62d818b0326348234acde509f2374a340c23b022d19862808de487870f0c330467f8a02363233ec0e1011119ee7018e650a02398a06fc0df01c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc00041338002105420c808f21123cdc09983ad21023ca40b941338002422404785ef02d64204099817382da093a0b5cf370002422420a808f1ee217bc0b581730a22099406185f082d7000420d8419011e3dc42f7817f02d6164417a86b882ff3cdc7db80012112058c3b3417386da401c0ff853a82d70db474f858282670da40f6408f811e0bcc7ce408f8002060c047410382d6093a047c001030a00040b680011e7e166c2cf85910cca1a8c099808f07521ca41b487fb02061fda047c0c91e7e166c00086a30cca04cc2cf849121123aa43fd808f0a223ca412741339e7e032400090890b363aa43328f710d46106c2068633049e030c062807f0f0219d2064c179000309ec000403584ae093a000c0c9006a095c07a80008213066c0cb8d1a806b032400080351fa605cc127403582fe0da40008109019200d47b885ef06823f4c1f08f310e1e0d9c3fa839909da1bfc3838803081e085c01d81330e0d05fe000810901923dc42f78511200e17c479b8e0a8267035c36d8a98821300043328731019203d60b8824e8193000406482f90d6e3e7430a862302fe07043eb844881933dc479b80c92102000470585ef02ca0704803876681930bd47ce407b875e472201ac26501d21442000c6a30bde01ec0008035029e3e445a28671020e1acc2cd85eb019212041b286e08193166c20584130e5100d603d8001102e000479b807b0192112407a82bb1ee20d0438791850266462427687bd0bde1fd401a869d0196120c174820104321bfc6898707153215ac1a6810881eb055c84088150901032679b80c9040603d415dcf290a2103d6064820300f63cdc13280f48407080c06488108407032400085ef00f63dc43fa8f2f1e763cdc15d851108da11c41ad83d505d206243af875305e2079410142bb819200042f7807b1ee21fd41328f310be1032600083fd1e6e17bc03d8f710fea0dfc8408ffd075a0d047db86b906ca0be47fd87d30f16154c27680c90e920aec1d783c70e8a1d0c3748adf1fd642b468d4035806e00d466c4001800209ee8e68f9081eb3d640c440019e6e01ec2f7800101ea176425e87bd010209ea2ecc5ef06433cdc32f40f581ea17bc00085d91e6e01ec288865e81eb0bfc000400383821122000cf711e6e01ec2f78003089202043df80c3000203d419085f081eb46148a1851080033cdc03d80030102030c22484ed0bde3dc43df87bd0f820d040ab90810a0a02241b28000800701ec7b885ef01ea000c1b6900703fe12f429dc3e10a21000e07a807b0bde000c19081750fb1000e07a83fd1e6e3dc41a0807b0bde06247a680cb0e1e17c41b4853b07c213b403f848305d20bc4100835f04321bfc68987070d7e06dc00186f5153241fc2b58109821227ea241d08505ba0c0a07ac3fd1ee20d0479b807b0bde055c84081c11f6e120c3d990070e1e0d943c5876302d2473432c820105ba03dc10c80f48ec70ec417a86b68e0f36a40d68d308d7f06dc37986e7022a066c68645d986d229ba12bc2571e6a1e4a2b4c51108da29ba29dc3690bb100062a9878b0fa60aec1d983af00022a1454185611cf903d63e9878b0e9203d406980d51cad03d607a86bf1b6d032606980c886430da428185d88577371c0d68d5c82132024721407b857617bc79f807b06423aa40848f4d01861c1c0c44109857601ec2f78f3f06421b847ce82f10b3e16443328109072e202c0c484790f720f3c2b486490a7615f42668454821317bc79f82bb00f60c8437081090aee3ff22b4d1111fde15a2383c4bf0ee91b862cf85910e520e9c281880a8aef05d412740cb8e0e032a084c6650d46053c095802f0212041c2bb43218b3e164419087750dc21eda190c5050a123ff203dcf9d05e60c840ba807a8e7b140c1ee432180f6276c7548f4d06420a7c03d8ea91f3a3d341908f7106820aec4ed82f10f724494689835f0f1217bc40d84ed08ee14441f080c70ec606dc3798adf0e1e0d9c401821515321cf41a3838f215235623b1d1171a1234ac1c78407150e139c53f473d90060d1c67f46db827a04dc6b5440f86a60d3473a432185760c841b681c10d410c863b1807b05763cfc2cf8f9d0cca0bdc348861b038205a424687aa80f73e74179807a819f04f40a18d8480f701ec15d80cf1e7e167c30d84950d0e3e7404782e91f22062428187d8811f17bc1ee87aa80f73cfc2cf80cf0c360aec324832b092a1a1c7ce82f91d523edc3b18f7106821f943e9865909da1414047855300f6069c6ae40cf9f3a0bcc06781890e7a140c7b8847908ee0aec79f859b0b223e7475486650d4617bc17482f1204a1a4420783210db51cf67ce82f1019e0aec3ba8ea90cca1a441b6847d029e1b6e061824e819f0aec7ce81c10fa901ee3e980cf071a02ac36d873d00f60ebc1e347d58cca1a841b687fc8813065c6cf432181e21bec062802922150aee2f78f710cca3e7479f846f08e61024325859f0b2213043cd82bb06420bc437d869088131f5420489db1d523d34237881b8bde0f7440047d582ce10263518f3f0b361994325881b081218cc75485eb103a47343ea481d8302206e3f98f9c90330da41d64531875a17242989145218d205e25f84c1089120561b283ac8dff1bfc70d481386da3daa408c2f306b5203e3a490730f1517c63e586ff06ce17c439d45778aee) (q (ReplayFast.packedGroup 6 0xba42ab81ed07b9080670c819b1ac107b679781ed1c3615cc74641cf82020ff40e782f505fa08042a9817902ce19643f582a10fc108060e781e58bde10320e7c629020200542f783dd0bde07bc7978399053e1bfc38381cf1ee215ca0e7c4f30e3d05760ae895104d220120aec807093612a429d410182ba04040be81710be104060ae8553002a07940a7848506ca04040e787ca82030eb42798a6304fa04020f2c15d002a185c3e58157039f059c763856e82bb005409ac5ef210d04061d98a8a81ab3fe47d6401588d219a422f846b04c6005406a86870d1a0c0c09a805102fa05e40b381bd1d8e0224102822702021f7c66291c5051e0ca2080c6630d1a3ff480a810104be0a3c19483210a9904d600a80d50d1a0c0c343826308d611a40be8167037a0acc09a8e6f1b9606846f4413588d219a422f846b02023b1c3ef41018d0e3ff41d6871b0d76099c044857d06121df488840d5802a098c22f846901aa0c0c0be8167037a196476387ab034e06a41bb80c11aa5035608080d506961a9409a4101802a11ac22f866902f2047418181010d161d7409a40d584c60054334846901aa0bf43458135229e1d7413381cf0e6d04d634582fd04c6117c33484690f5617c40b8841481ab098c235845f0cd211a4181869102fa059c0de861b0c92123c32c878b0aa61eac144896906fe0eb40448f6f2222081401881e50fa600dc3f58135109e1d2402480d5152a162200ac26308be19a4234867905e20bd4101868704321a941f991630eba1a0c29a85eb02e20574142827b050a0bd413187410d0e0bc422f86690cf220047a6824305ce0a643be912507660d246fe885b040200521a4c041068109ee3a0835f0d4a156c16f85ef06ea3ff41d683a50a62432c2ac876d22223e6401c86fb0a8608147a0828f05ce344c1b3873b1d9e0f141df834904f6151c56b45eb9d3644a4127421984061a1c17a826308be19a4234821902e210543ef8cc50d0604348e5829e843311a4334845f04c60bd41018687043217ac1fa86828bd70bd43e64219830614d420a86d884070bd4178826308d6117c33484690aa61a443e5861b0c9217c40b681710f16080c3a080370bd618a476984390f0e0ab417384f3033608647a68795101a3572314c7cb0c2f065c3f545eb8bd61eaa2f8c7cb032219622f5c171054e44ca2b1cfd301820624013910c838f408c0e343f185561f7a0e7c15d039d0d5e2db8562863f0fc418f403d86d200f2198c5cf1065073e1f986a5091a0fec881859f0662073c1ab833e882b1c6c1bb853522360622131c45f08d217bc13183dd200210522d4ccdf047637522d3c1a91cc2361c2c78e2a8a9b39440d48dda87eb307c0c88c00875f38640c88de88653399c6c88de90b1e38ba18ecd611c3206346f4426b832206745f942638bde07bc131401584d600548b5871084c717bc1ee840d08d240041cc866908d6117c13186a31d52275435b872905d20ca41d78535063a0a7a194d1c51db619240179110863b0624190906d06cd098e2f783dd073211a4800840d08be0ca430b859d0b5218a424185a70bd60c84130831d05e2098a18ec66908be11a4181869105ce15340c48ed108960c741fa454d854e41b42a645a78b4e3062190c96904d20c822f5cc0903362e4a194c5ef0732103419482f103610ca62f78399081a0c0c194816d055e093a194c3290bde103418186830732042608487068653117c2f78469200210341818189054e3fe433486910c9217ac21c81e720da444415682e721c20ca441f87b5064209a43f445eb8cd21a4432485ef081a11a4800839901963fe422f83f50f12079c14f835f1a261bfc3838057065a200c1a984f3153117663f38e6a8b631f7c661434b8d1611ac1a5829d2389169e7588aca8b332b2c26b86de8ae713cc56543bd92b61ebc13483bd0f3a264a2b7d0eb090a0da41b283ad0f5515362a6844a8ad717bc1cc45699c221cd470645659e5a0f72190c321133a267c24e899a83df2cc41ee40cd83de36447338e5b1ac23a040668e7a8abb17bc80041ef809a011c6ab40cd827e03340f7453b84d225ca241c5950b4e0eaa20ad1e30f890fd68888f6f07ea112a144c289116a241425088e6881b0da43a544098c2a45521e3c63713a10ebe334861b1d26112a18ec573063a0cf21ccc0e31e610d5e2aa833c8683065c6e3429385260a446d743218642126425389a68643269425089aa85f3192c34840439c2235dc7018e151ba60d2402142bb9b22399c72d8dcb1cde37a43bf8e2e85431e2c32c87d3026a3f741c680d505410ace15986630fc509ee4bc8269135909961ab856e84af193481442038ee21ea2100c7171bda08446fc41ed83da15742e641ed94d215842e640038aca000a0bfcb2b02fe137c26d8ac482ff2b3c2728b1a82e710643a3818882d716442cc825e826704f46c041038b6216dc4a940c9819206440cb8d9a819337440d18da6806b00d46e981a31b51023e0718f58806b0644204400393d22aaa000c001011e040c2248153019246140b79089006a000a081c001211204cc0b58fd3020505ae0b581338002105420c85ef0006032409985690e520bcc35c41338bde023c1908003811e00040a98133089243942f78f710f7e000c8c2816f21121f62001c08f000604ce000813321123f4c081813302d7) (ReplayFast.packedGroup 6 0x29da091c12307ba05cc0e3861f08be19a423483df00fe057426b81e5946e28644dd8951066e29720e7c5c1144a04042cb9187169e1a3418182df1dbe17320e3c123209205cc09183dd0c3e117c334846900fe03a40ae81e7038e259c2698976838f299422f81c709a62ae20e3c45f06561a7c5188a1f138229ac2ee81d7062614a4710823719d905ce09183dd0c3e117c334846907be01fc0ae817308be28fc0cfca211386256419b8a6c82e727cc5aa897b16262ad403f815d15ce081c5ac415d803a192429c8f751ef9048e8a88598823f15e4866853c81bf48ac48540d784463dd2034c04f023d0056034801505e60bfc17d80d701be3bb47a187931df609c40ae81010245057622e846120bd048e261856282030fcc8af4069802a0bcc06b817305f6037c17f80690bde048c0ae836d06ca11740808eed1fa6158c014802707f206143cb80351db60a3c565819f0d2a13e47018d770d86163c6f8419f9c2a06446f241738cde1d520aec0d7002a013c17f8f430f2605cc139411790ae13c42798e14820305c40ba83ac81f30bfc40840d7802a035617982ff03610246334846b007901a62f78a3b0029010e0d38d28802b0054021818100d205d45ff8c1d03162f8a034c04301222e9c00a81810bde001401d8411085a2c2c0c283dd06fe31ac6638c1d1786329c06b80f9081e04f40344091802a05d42f780150086147c20f836d1f76198c28e859b19ee3fdc0c281871906314461b8bff178647a408b4043802a0604021407980f202440d081a51a35024669181ab1b3d01e66a98dbd033e3782021c01502ea00540c3803508760054021841300f21bc423083ed07ea0242024ca6304fa2a2a021c04300f20db4875814f1f060404024832300560304127404980860db400a807913e217bc080912b01aa43ac0ac8303029e3e0c1bf8049049e0e5456a82590186096c1cf410181aa010c03c90eb0bde053c8958f83002a040426183f3049e3bec8af41018b920e9c77d824e81ab01e409a40cf8e660cd2066c5ef1ff1027e06280f080f3010c00a80790cd21a1c0ba868d08d60fd40e3830280f300540ba803480930d7c03c8e151bfa35dc7018ceb1ba636a42c4821500921b5436e86e91c1a41c4296409385de0c0a048d023038e18cc19f829d0605010e021801501220da42f7873d210e0e6c1c983970f35024600a8175030217c2021c015030211a400a85ef008610e404887cb07ba17bc3e5839d06fe0e5c0498e0919d6386c7088e0d1a620ed419987a4812715ac3e54069809a1b1c03486cf0e56027a048c5ef01220f742f78469002a02441ce804308720614216837f072e033406780d50126066c1cc8d4881ab066c1cc8d628127103c04940cf827a033c5e2834a8127085c06b804d0f1241fc36286c70dea1b5439986cf013e33f404980ab09aa3aaa066c19b0732356204fc305062e0cd2048c01502ea17c2021c01502ea17bc02187cb07320b22021c5ef0be2010c0c581930732348a021c5ef1b3e06341cc8d1a802b17bc00a851f0a3a010c5d387390b06117c002830f0f8e015e1f88cc280870054002830f0bde0da4131804302fa1f1486240438bde330c60e870309e61e9a00ac04302ce17bc00a80910086015c1b6815702fa0bf417a855b1d8e05e40de8663019a03542c68583224640d42e581e50a9a073c04f810081ab0db43318ec7090a0fb42f7864d063e10a437e80d503ca014421d815d040a02220f2ce5b1a0636446f48e2f1cce1a04722415da37a15340e7902302520a3c28c808b03da256c0ae8243078607920f6c5a70b510796680884f2075040612e832502ba0ef206ac6571b7a068c6f040cd86da198c763848507da0eb480a8ffd04ae1bf412f89d50b06030c339820308721f6c15d84f11595015e0bc836d02ae12141f690c504ae0352021c0cd02e204040668091002a17bc76381e507fa11840c1803508761bc40f68fcb0d92015c79083f5075e06c40e382f10c9a010c409857283db1bc421d846106da02cc79686630b063fc42ac83030b3a445420b81c683cb43ac0b9c14f00690406066809106da1572066c091002a17bc216817303da0fb423081ef02da1ee40f2810100a210ec3788ed3019a1a948af815f07f6167c28c90ed0c9a160a066ced3020a0ff41b691cf02c203c403d905f040a08b4113830300720aa41108417076603342b484f3150108863198041196904062f78015012205cc0f681ef02da0794020810083cb11841b68f2d03ca163403f82199e8204220f7c46107da062420d803507ea10ec7cb81c71fc60c0a0f6c5ef002a02440b9836d1f0643ac895808302a6053c2c581890ce607bc7a0880082e70354843846103da03540b983dd0c9a0fb474b84830f1e089c7ba8fa084073ff4796858d0b0608842ac41ef8e363ff429841ed82da15920f2c3ad083210ec23083ed075a1c6c12b8417038e3fc4181410186823852048c09102fa0244080845d02e215742f8409181220bd40b381e50cb215340d485d8839f30040d48c928123073c08083ed012205b47cb841b091e07b41818fe304d6307a0f6cf97055e0ba46628573183d024600a81cf0de204041fe81ed0aa61f4c3e587410f1613cc09e8a63101e06dc2b686f301223a220f6c1cf020211840c48ed3020a0054378843b0bde07bc8e581b1055a))) (q (q (ReplayFast.packedGroup 6 0x8940ac8005061e18842d1862d0a3a147c290861908ca11dc35991d5092a476c1a08187174e0fa4034922b00f648a456e4047808e02a449a40198416082462a400d8c321884349800d02a21054188862705c209bc0068ed122ea001418785a30b260b241d58ef102a2006431086190d1e09343ef80e300e90c46006816d001a0064002830f0b46189c2c982c9074e0b841378ef11da21f7c60b8bfb03162f7a170c18500190b260c1800c81b732fc27e8cb8801b0b8406d800d0032096431086190d1e02342c982c9000a0c3c2d1851d02e20eac04882ab0fbe32dc5df8405113248244b540db81b60964170c2252496003420886210a3a147c30c818705e20bec34786851e9e17bc628804b18d60f5c0698005007648b41c58c910d9908b6913923115fd034e0038c0701a62d9a06dc0190b36492c16982f124460c4417083f8801b0b2400c8005061e104c06d87c709f608b40b8800d03de2a2c1bec401080e2ef2116c0db1de2001418787c70592006433c87df0729036e0ba82fb00ba486420986790c42186434787f1045a107c7dd924b06fa089405783dd081901760038c1301b6301a00cd1fd003201740a88414881f001428e8865115a0c4c46c40198c421864349840f082e0544310851d0a3e18643478685045a3d3c1ed84350032013c3f744178c421864349805d8c5a00141878699081e188428e851f0c321a3c342822d1e9e0f6c05d90bd003210bc02e438b8716001220ac0ff0c4e04740b7826e881b104433c800500763bac54c874f182a10343a643dd800a0f5c63192251761083e1ee9205041e30921efc3df0ede3052023c04d008e2e5a209c005069e0d4465543e98c42189c02980a9181a0fa2208d019155d003633c8005196e32b45df800d16f1103e28a81850a2a13b40c3800519760d4433c8005197632cc5e1800d16f91036002830f0ffd0fe633c8005191a2ed45818bf087eb089c62743df828e051460543dda40a315202ec6190c421a4c129805d11590f5e107820918410f16531827d0dad0f0e2a288da877f298c47e855f11fd0ef691491e912a50ebe03980711ea504e61d78c0b02722f221d7c13702862f521d6c5e507510a5e1ba8296861304a412742bd8bfa291a14cc5c50b8e14bc3d6860c83330c24369418f853206640c78d22856f0af415b42e385c6379a1d4c60d201e182a1c5c34706a23282101c38b04050e9600a800086571854195439f9d820cf2083c12b025e00b4083903c873b1fb460342518bbe09421ccc23b19f10a5e111916d230d0a4e14b82931b6904ce1cc814302650e666ff813f1ae90e560028bbf17f62c0c65b4391827e050c6b9437788d611a4044437187da46348a3434b87de10921a4c15908f909060eb85bd04810d061a084df09b62b0a1a0cacd09ca2c6219fc51b0bb60dc2199c3d30b8e0ea211fc5b704d208c411f432b8c46109a13fc65322ad01de13f807686531e342e642bda05e0af2137c62104dd0c965e986a90b82254a18fc637208a3eca18dc5970b3e181218bc61b0c461a42186d1d50f220c32184c20b042a38e2164c6190c5a480c002426f8c3218bc31685f4846b021413740a1814208d2157c2af05910b8e3308dd2855f195415742c98caa385a15dc42306c63e3a159c2b311960acc25288808567129c2548862855f13d470a42a1a23200a43cb42999ba634c40d28e06850b041c154813084f7273427289d684e7190c1464271880e363a137c07d07c909ae311842084cf19ac0fe409581d20252091c5c10245098e16882cf011109666618cbb09fa307212bc25710a508de11b825884bf192c7bc425d810a46a212cce1909ee3a2a122cfe30489095e27784f309e2384a08fc57f023d08de27784f31c2d088e2cb859f0c15088611084a709522a42110cab1094a2c3a10bc00506360ae46154207800a0c3c61b8c5123ce48a48354203850e08ec49941ef800a0e3c1c48b74813b038c04e41ed8f6207b40ca818b1bb907b66cd818f1b7107961b490c2839b0db41b4860c833f0d9440c4173800a0d4c1a38ca4812322d447e831310dd00fe5a58313154500ae015862d0cd246f40158091055605cc234845f216611ac334803f0b61024601585a30202024201fc5a30b2618640cf9059007d067e2cd85930c0e182c137902c812305cc234845f005642cc2cd85a30b26186423584c30dc60f5c048819e82e700ac334801502e6147431686270c3225d40e68c3682e700540b9802b09ae476a015c46908d600ac0f284cd077507960f2801514c107960f2802b05e6453a0f2c1e5005611a423581e785fe0bcc1dd8051009e0d6a0f2c01509ae29da0e7c65b0b99067e29e8606805719a40158ee5033d071e50989b5129628e42e682e31301067e00a817382ba458c0ba916082bb28b42708a54824716e44a9409fa26e2952015c46b08be11a4091815d0c1a21242ad802b02e6027c0cf81e514c9067e306868d06060b7c234845f08d600ac2ba855b1092067c0e38a13136a1abc2e641c788be2124306855b0aea11a4235802b0d1a0c0c16f819f0c82129c5ec87991d221ac426484d3039e25920cfca3d143e29ac2dd8a30813f28fc0cf809f16a905ce13381b8813f2ad41c88b588057212430685c70c163b9c2cf873f023e0c9c0de80b30056027a0aec01502ba135c530415d802a) (ReplayFast.packedGroup 6 0x3428e8447118e157c45e40178152189c049826f001a0ebc02a805300a20014310859b01a60444033801701ca10047e085d680cf05cc0098005007632e45f08067194902a6576800d075e015402980510126147c65f8c4d1946228c1e1407b801a147428f887d10ee157c43a406980aa014400683af0c4e024c1378aed081e1b44029851f10fa21dc07784511f81006e60e80a901e603ac07380690b26166c303807b06d20eec310862f0a3e148c0a9814f202e006c91f80ae80d3024c2d185930a3e148405d839f01760f54002830f01261f141bf85a30c5a12341b4851d0a3e01a41fe838508e210f422a8205027208941c3922b17fe48a409940698c42024c0068005061e18b403484071786054c872844b217202f205dc369000a02ec1c7855116f902ee00680030e0502a660e80f3001a147c28e858301d6486c05d8f03040a166c8b2925101ce18b404984ed000a148430c80a907fa465c09c838f03062df209cc007000a329c33e8c828153001c006924d126a3c0c1138205010649442d1862d012612342cd86210d66387c002803b0a2e43942258ed101522a640db8347185631d40048bb68007003428f851d00062aa49238aac8267122459c40f381261442077c00d0a3a147c54640eb8126143a034c00d00d1039e0498cc281bf014c28e85231f9e00f2069caed001a0ebc02a80510a3a147c46e890d123a491c36840938302024a057c005007630746638c51040e001c05483530df2493a052c00d2415024e0ba8c1d03222ffa03dc0ef06d210c200cc0191876085461e40698e06005e006851d0a3e286c006851d0a3e28aa006c07b00d2005c006802b0126142401f87c2812701a4015807b002e0154028800d000a0c3c2cd87c702fa05e41c2840f1e7e24648ed81ef09d62182048caed00aa0144002851d081e024415988a280cf100409d4017801a01a40ab802b002e14241b4847d00f600fe0bc8384802f188430c8017007e1a4200bc069001a0014187868d01d6005c03d87c702f205f4155838500ce07bc3dd8407178501ee0c0800c80d300fc8fe4067800a0c3c3e38c6518fe30cc6568b7904062efa023c37d000900fe17e800c807b0014187851d0a3e48a406f40178c42166c28e85930a3e186430583f50d210036002830f007a011c0338017001a188430c803f00d20da404680ef01260f92034c0170c421864782800d005600fc01e8017008e060c0a9836d045611f466181ef02da152c778886f0fba1274434403f801a011c0a986210c32005c23b8069007e05b42d285a3014a02f43f74047802e00f400686210c320e1402387c9011a3c12023c03d070a003401580470f86015a023c6210c32011c03d80939e161a4203dc151002d011e00b82fb22e100fe23b84790c421864073801f2231005e01e8005061e011c033803d002e011c0c1800d005600fc1b4815308fa01d61b48005061e168c83381e500da152a033c1830f89011e006803d007e0da400b802b070a1f0c23e814f008e001418787c502e242e40874047801a00ac00b803d070a1f0c1f8803d198500fe2c9859b008e182401e8005061e1f1c00b86210a3a18643488ba71986089401f8385030607bc03a8aa8807f088401f8af8808f00f4002830f0f8e005c28f800d0056166c28e859306da182c20f8c4f08fa089c1c28cc3030607bc0238c1d09fe32ca023d1e912b9005e3108619002e011c3488183044a01ea023c00d08de005c0b684ed0a3e148401591d5000a00ec3468899041e060c0698ed1027224ac8f69221008e301c6088be716ce484c602834700cd011e495800500762a641a38bd703162fd200bc00d08ee11e423784ed007a147c290802b23aa001418786210a3a186409980470d2208940b980af002e35346618bc3080e08b4002803b000e04f454c40478b3600340998f3f007a168c316848d1c3e11dc23784ed005616943468899008e03cc2c083c91fd23b5c04940f39132083c276851f0a424754002830f0b36168c2d2851d0b26148c39c8fbb226a24d41f083cf217200cc7e980f304c208245d6843f073a101c4be4209800e02a4002803b153206dc1a386f3176e1b9c20390f8826700f428840478a2e305c63f8bbf186604cc0038009036d00f60c2803c80571194015403d8b363cfc006803d0a0600ac28185a30c5a457c19d403f800a147401f403d808e188430c803d0d2102a609e81431765011e00680a902ea011a054c59b0a3a164c28f9017044e182c6274047807a0034054851f0a42082401591d5008e001460e8cb3186e2f0c5ff8c830422091c838420981520546006836d0c42186423c8069183a066c5d240a9807a00341b6859b0b26182c107841f015200ac23e83fd0cf21884316862f0c321d445e18c8323ce1c52054c03d2492003428f852108ca475449a8187015100f60ba803c80f70014187851d077901d60028af3186d00f6006868d044a0564310851f0a42186403a850306d2005c015834915d647541fe80af02e6061c0a8803d00a2004c03d8c1c82a32bac002830f0a3a034c3ab807b97860d545ff4075801a1a34112851f0a4201d401591d5015e061c03d83e915d602a6002803b183a32cc5e18bff16fa04f436e407b801a1a342cd85930c0a001428e851f174e30dc663852716ae492c9154075801a1a342cd85930c0a)) (q (ReplayFast.packedGroup 6 0xeec28380f305de0432079c55b0a063b9c2d784b3089a125c08780f30223138c52b40f381e6296a087c637017a194c82340f389c2138c572407b81e601ea040c2751dce0b9c0fc816a80f7033c01f84bd01023e4403d410da13a0c0a04ec09d0069039e0e683ac807f039c0558465007e03ce8e684b301bd02ee26e80f2807f12cc07380ab08ca00fc00080bb01f72c64079c4e7159900fe25980e7015611bc23280f3163e125c271803f0c820a342748a0881e7039c05584b308ca03cc8018b2881e7039c055846509660d02077ce07032e36f2075c61d0569039e06780e588ca12cc87980df963e00862718020819f02ac06c9039019e12cc81c80de81b743cc06cc0db01b202b206dc4b314b6036625984e309d6289200bc01714410046178801081a7187c334915301a6053434b8773209e000a055c0ab239a036c05584bf01b212cc06fca2509ce290206dc0ab239a02ac25f80cf01b319bc7b88513234a034e1fb835d21763bbc8a940cf89ba138451140bb89c228b2055c4b3017602ac8c08b46815702ec25980ab22f6033a055c0cf017612cc25e8497015607a427580d305be06a40ce81af0362374c8e78da881a745e43cc8e9103c22b3a055c5b3146a19048bc87a10eb2034c057855b01564672069c28d09d62812067c4b3017b296c05dc4e3015902be1698696815b138451940ab87723d7a054c3ed228d0296475877a813b3d64084409386060b7c3554091842a1c4c165402189d60082036cf2904b601b2046c1051da63d44596408b811e042203dc2190069000e001901280eb000c15e406f8006423a036c003038901a6001809c80cf000c07d406580061d7202ec003218d016e0018b1480af000c08640558006408a029c0030d05013e001840a8093000c3c2404780061daa022c0030b59010e0018632807f2bbc4e98273140d00f61828334807704c4097802700fa0302010c4e91575007e23d835a8037167c1bd84330aa9006600182448027004c00c80431b9d00660c8819b1a3d005e5368917147d004e16f818e8023070c315400d828e0e42003c1cb0ca10016108858e800700340498003002201cc0378007000a00fc2424005802202a4313809304de001c0018005061e024414487c502ca3bc2008c093000600440ab8007001a001418785a3002603b41b48485070a05dc833401381260aac07380070006001418787c7007e1f7a008c0e701260aac313826f000e000c002830f0fbe05f43e240078382000e0068005061e147428f8523000601c40298055075e001c9188c1b1216078c54e400780060144009800d075e01bc02a8053008a01c403980170a3a147c2918011077e001c27e801906fe04440ef801b090a0ff40da8216803700341d7805500a6001428e851f18623f04293890a8033001c0018017002201b40398093000a0c3c2d1807b0032419c0f74019800601bc036807100e60f2a003c003002e00340548007085a1f3a008c00d00060ebc028804f17c2064c5d14007801a0ebc02a817300a2004c02980450126001401d8bdf189a328c65f8137041a0c142a280cf0d89000e00b8093001a0014187801900061f1c1b490b9076e001c0a990a6800f024c0018005061e42e400c87c706d21f1400b800d070a12140a78171021d000e0088003002e039c0108019012601d41c2400381ce001c2ad859b0b2600440f7860500050046049801701ce00840c18384800f039c00c8017012600142918521003e0ff41c2801106d2006c60d8007023200cc045872516f60e3c05586d515be1cb4379803d09e6001c0db403d800a019409b831517c20c145858ca48037005c00880a522d9004600c8093003e0e140a983fd01ce005c00680050a3a147c2918521007a306c609921b014a0db400d8663069e0e2402e9077040a089c6028c0b1806012c08c80330116060c5b39213002202b4161895e807b024c1c283fd000a0c3c28f85230a4200f464b8caf023200cc045818316f6161c18281db194900f60498385001a147428f921b06da006c83b8205044e060c0f7803d09fe044a01ec00d000a1474531886d153e25744e392070586075c06c8c2e803f039c00c8017001a3e0c7c9801b1836007c8248cae803f0034002838909fe012200dc00d2419006600b8093001a001418786270a3a147c1378019078a006c3e2801f007a129c24c8047087a3bc4006851d0a3e2d0c3da855f167500f600f8017001a147c313809304de147400c83c5007a0aac3da855f15c22c1201ec093001a2c4457d82ab15e1008604983f0803f024c00b800d0a3e189c137851d00320f1460b84f7196d006600c8627012609bc00b8005007614742c9851f197e306c65c800701b60d44200814515ea22cc1558ae915fa1f7c2518969003e016c15c842d0eee329200fc51d0a4608140ea81d88033189c049826f002e0034002830f0a3a147c290858300360dfc3e383d1011a4874926833d04b20f7c00c8a6304fa2bdc55b8ca7060a0ae4197800711ae305200dc627012609bc02b8017801a1884316801b00a601541d780f3002e46f43e083fd003e0dfc60e81110272089401e401f81e6006c00683af0b26166c036805500e60f8406f8606802f00341d7805500a213b404980050c4e1474576826f0152005c1e98069081e1b4400f84ab0626245200fc021003e) (ReplayFast.packedGroup 6 0x9e408381370c0615d41338125029e043c157917c820f0b4c335827704ea09e43f1869702a2053c015852b0436041a07ec0fd027e1a5a0dac293036903ae30a80ea836f0ba42c241b59c820a4c6dc82951cbd06ce334802b0d25015e02b8160834b02ac287419995be1da2026c1910a12055c026419186d21424350418f9f3a05ee247833a82ef199c2ba82f882e73374667819319d5010e2578ec72206010a0b7c4870b3102fe0e080be82d707c40e84165a1123e44098812f07061094211802f010a3e320aac97f02aa13ac4c6416385a619ac30f864b105601bc81f8c9d03f905564bf815509c226120aac1551306139c4bf415592fe13548d7898682a31854857414d9aba3edc3b08f4d0599052e0a1860d0a2a09e413b80f6828f04541d4413984f204da030c4af009e018428781630695011e02381388223011c0884081808e020205ec0470179051602383768287011c0e14141808e06e209fc04706dd04f6023853e826f011c29e4133808e12d2095c04708b1047e02383fa822b011c21a410f808e107207ec04707fd03de02383cc81d3011c1e44033808e00ca044c0470111034e023825281a337246d485011b8d02ce8208e8e810f17940224047808e20ea039c4b3009d0156118833e808f133408740199e7619bc1f986a508be192c023865d043a015400c8307096e097a034c5d3233d010e285850f02c6010a033c8031a55018e27584e1168d016e70381911bc1014607480b4809f1244247859f0c461aca025c13308763e4201ec45f000100de0828f84801f185413540099f0600ac3ba4005801237f40028db3001e376c0d080b2801f00246fe800f21623522007c0091bfa00146d981ab016500160b380671cae05e46be8005028204fc72c8e4d06d200da002c1791afa376c07b80671cae052c02880051c9a1a9c72e803706d2003a01bcddb05ee019c72b80ed00a2098c025400f9cb20d646be808706c60d7472991b51caa045437286eb0e661cbc12485251e8e003c21684570abe00f2007d04b025500160bc8d7d1bb603dc0338e57057e018c3768723000a0d141b4836b06c639648da8e5d1e32438c22b828f085a3ee2002cddb00c61b9439980671cae03b40a58051006e31bc044804f1ca6001402d842d0872395400783b500d23522002c04f1ca6052c02880671cae03b40448ddb00c61bb439182bf02f235f407b8e59236a0d44002828f1f7210b422b8f190cc6034471c404f829601440338e5701da02246ed80630dda1c8c0bc8d7d009e3964039812f051e001600290e31c4a089c72e4073809e376c03186ef0e4e05e4039818107da0ff472c8e5b1ffe3e2c24484ef08821934256837f02f5034614880b385ea3942039c14b00ce395c15f8e59006e01cc08984ef1cb60e5c7bd8323005e3b12039c6690d263a4c3b9404f829601440338e5701da022401b8c6f00b6013421d8c6f009e25b42a6405b9ff60fac325805a80c705e46be80f700ce395c0a58037022a0ff40c08e5b0a823efc1b180631cb1019e0bc8d7d029600dc0b38ddb01ee0bf4726813f02fa060467a8e5b071a162436a86e9022a3efc1fe85411cb20d94031c6a1009b00ac242404b829604a40138e51037a06940608d4880870fb415d4037838237f4004c009032e36ca004c009033606440ce8d491bb639440b681051fda35f472c84f7008600dc0b8817519ea396c068840300c500de6be80371c9a041472c84f703660a1c712817102ea33d48e58e5b0a1e072406884031c72066451b804b15323ce4211834b068a14dc8194009833a3944039814f18de066c0c88d491bb604147698f611fce0aa415680671fa633d40688d7d0332393401b8e55009a010c6368c69016606dc54c8009069a0d1c7128e5d2196394a059c1911bb6066c6a484f91cae0b9c0474073833a394469381911bb5010e6378145028604dc09e8e591c9a36cc6be8f9701fa4224152829d063210dc02140718cfe363a012c6030a2900462328669004a219c30d89610d2e01c4008860c80e301c423280250d2e08a433488670c36258416d80cf086a051a038c465004a1a5c1808465004a1a5c0aa860d1d3a0f641ed8387021e2dfc16a80d2804b15fc01285810376119408c402588ca043a011cf5b00e2008c1e985c708f211bc01284b10166047a012c02508ca037a012c6650bca009435a407187a601c425d846f0a1501c60118579097e0b12012c2f322c9008e0a681c3029a0f4c18d84bf0666171c1d18073004a008c86e8327053611bc0bb8ffe8047008c03881de829b0f4c18d84bf0b8e0e8c28a846f029a01c401280232222077c00e414da3060f4c25f851508f211dc1dd41478d2e0c0428a413b8b3e3cfa09cc47108da0eea099c0551db50466067850e8227298c13e8a36822306e43fe406f997a01ba049c5c101261e8c11e410f80a20b5a00cd13f00323d42079ca370942293a05fc0ab0a19024e2e086a8810301ec0798081012609dc13c80bd017e0f64794843504c604940ad816f049d02fe03d80930a2602f623184670775024e0798081007e125c25e84b3021e0f6c1ec8263017e02f40888653161a024a087c513007e140c259844d092e18342ad80bd0222194c18f40819dfa09d416782d1086a3b9c040860d2022144a086c7d11ece004a079c07b019e119c2318503007e)))) (q (q (ReplayFast.packedGroup 6 0x6740d48dd280f7087c16e40738ec23d343e84047808e26dc27389b2808f011c08984d51365011e4df8047138626d4011903913723cdc7b885cd138226c40aa89bd094207aa023c04709d226da023c4e31372008c26b8112806f3ca47db8514801b01cc0858941006e250c0038087128a003449d84ab222624da006c07b128e042c4a08037128617940e0808700e6125c4a28047126e0594251893f009e3cdc045800c808f0704580804722c900de01b894700f701ec043c10b1282008c0884073810e24fc49c807309be251a043c073128e042c4a0802300f713a449e4073821625044a281c1006e250c81c807b021e24fc0398f3701ba021a01bc10b1282070401b8111927e043e27089388217135449c40558b86173402a80d8820f070408c410584621c141c0823e81fb3d0414f405380a6456c1388e78814b174405285f281db0dec2d5861d0046119c08a81f5209e1024093816b0065019676380ed00c903d67d890890311018e0318ad109c62b9a079c7651e9a0d9a017c1c1034900260978131010600bc01681fb001100de01b80ae81e3188c80540ed8c620a040858132804712cc76380dd09663b1c0e08023151d03a60d7819d1b5100de2598a75006e17bc79380e9037e1424761844281d33c947868109006f17bc2598f271d8e00dc836854f1da5037601b906d0231019633b806481b33cdc0aa40d388b60002059c5b30165033e0d181a71a31005600a8448818f03b48b640b5852e1252057c0010231029e0c98d36802f005c34b409d8bde08d204cc9af01722b9a04bcd21035a366a048c64d1d69022625584a31469021e7a6829e8017101c1a9800a80e334240cd81971a0d01763518086803b0074181405380a6456a02cc4e91429005e0a1801707b60f640694007892e050c003850e80a7100c6c44007800e1442026d12506460d8c2854007802211bc0c8800713b6008e86c8108800f004423780e5032201340c48011004611bc0c88fcb049e001c7c8404d88de3b4423c83db0022064412780c1004e047200bc0cf0a29003603d85108013156484c8554800f43cc00b8007002226dc27489c2800f005c003800d001243cc4f2802b04f5005e006802b05a619ac00b855b05f2001c004804d001a007430681cd21e6064423e83eb14ce014c27489a080a741bc029404d802e156c00e82d3062e461c879801122be037a00bc00d003a43cc026801100ba005c02c405d8aea07d4074860c809b001c004809914ca005e00e800d039a001c00490ef05a619ac00b81410c1a0be40264017805643cc8be90f3004611bc01f8017038e13a44178a45066e2852006d0f305a61a5c0a0800d002200e402cca7d09d2293201cc03f0a1d003616986970282001c2c0855b1f4a42fc85b800921de28dc0aa800d012e171c044400d94ba254451b8a65122e0f9c50c900b01e5001e2f3822f05ce43bc00e82d3209a0504003860d015e01640f985488013029c05a84ed0c3e43bc00e85ef05a619ac14786790012192c7d28fa708ea0be47ab8163193a0444037813700ba40d406385ff001a037401a83fd000a05b40ba835f0072468418682c701220cb41198d8b0e42216c08d884e801b03d40784009803a055405380b509da43bc2f782d3051e19e4004869705b216040a0800d0bfe0222006c00504ae19ec0ba8185030e003416382e30e821c7404886e710b644ec0384009803a073401580090d4211f40a7809c814f029c87984d714f9029e0aa84ed21de43cc169866b0246190c05a80a70c963e9423a82f902c63274088855b05be01742e380d914da256451084a907cd03662ef81cf21f9029e0aa80b50c8643bc06c80a7064a17343cc865b0425029e32190ef024613b48798a3f094e1ab43d0870514da25640b782550462090452d830f014e08e206cd0f309ae28fc5368959066e288205ac4ed0133007416985750bc642dc0bb860d237e00ac8ae4097938e277448b89e281130b4c02986970afe42fc87980890ee60c2c8af8598811343cc03ad17d0c7e1912029c01d05a60c0c335861f04860734015805300ba01f404e405d805600740e6861f0cd60b4c181805300ba382c07a405d805600740e6808905a619ac23e82f90c9643bc30f807502da3d340ba80f10d9617ec02e4075805619ac00e81cd0c3e0b4c181803500a7053c0298f22803b00741798bce803b0bfc13c8275020e007417780c302ea004a024c63d05150096141802d020a0ada00ec04905f6043c0838279027200740a780750e0204b200ec01d02720bfc179817103d9007613c827502720bec17f82f302e2036413b8049004a007403a814f074101d62e3827703ce03f41b291150d11007630f80b50542025c04c801d00ea0c5c24987df0c9611d42da41398092043c08380d905fe062437b82f304f209d47ac835a81b30bcc02482ff04f209dc08382fb004a043c13a814902a615c40f3813901fa14ac23983170636086c0b6818320ca124c75687df036a0ecc5008a03099e2852024c2ff04f209dc08382fb004a09d434b8601026e17f408782f3217e187c06c815b009203de23d801281b30bcc0b6818e804b03dc06c80250d2d043e17d827704f2051434b90b70afe043c0ba87730f720cf2087c2f304ee09e40a286970c0217f430f827505fe0124009410785e60b4c17f827704ea) (q (ReplayFast.packedGroup 6 0x39a001c11d024e04647c8813100de003c35182a7003a3cdc0ba817105e21444050835f1e9a03cc051805d000601c414f81731a26032c10a81570dfe002c033400f80be070402f8f37003a3dc40928127023a03e4018800f0232050c7c887bd090205440a985031e5201c40279103009a0a7c0b88067080e284c1c7817280bf03e404580b5018e0ba407c89d501f2022c05a80c721e2017c1278383025e125412e8597010d017e07c808b016a031c00781250226017c1758f29055d031e7c3858500271f4401d8012816b022c088801d0c4606f405a408b8292003c02f81250226034c06382eb02d2022c15740c7801e0494089805f022200743118237091a0dd40a280c70279034e08e82e908f5017e00780f913aa0494224400f8222052479d866d0cca19c4312861507de03e400e82eb001e45bc25791bb0382017c538850f0b42440c06d80e101a611c406e8115232e089c07f81d10265003e0a482eb003a044479d866d0cde19943388625096e047c79c85ab027a051406981d1213e0974309800e82c71fe442d800c82c301fc061406d8d4601b404340b38b9e1584059415f8c6e18f44e0403d8cca00f44c440bf88ca057a052c0a50b6616dc2758966811b17bc046405f817e017a06ec0dd00bd007600e805e81a7034c02f40378bde00da040c08100bd021e043805e82bf17bc0d240ed81da017a003c00700bd017602e805e816b02d402f4017802e017a072c0e500bd033e067805e817b02f402f4147828e017a008c01100bd057677e805e82b73b8c02f40e781ce017a0abc29900bd000e001805e82a30ea402f414b8bde44b20a4c47f00bd0516111805e8287073402f41418bde29ba09fc5ef067104f68c3805e827717bc0ff41399d3a017a09bc13d00bd04c68bf805e824f459c02f4115822a017a092d0f300bd048e806805e823b40e402f411b908e017a088cee500bd043e2f7858a820b15ec02f41018bfe017a07dc5fb00bd03e62f2805e81eb171c02f40f18b8a017a077c5ef0b0503ae1ed805e81c3182c02f40db8c0e017a06ac60d00bd016617b80590d25010e22d8042817f11b405f40cf81b6052a05ec01d2305027e25b9162811b0234015834280bf017c265809e80bf027c02f84dd1491017e04f805f09c629da02fca6100be008c0ae406185e6018200ec01d05e609d413c82ff0186004a00ec01d02ea033c05e827513b6434c07c40cf803a0bfc28740bf87b218ea053c0a71b5502ee05d8d3080c301bc00e405b80561a5a019c6230c2a47fc195401d8066007417982ff019e3ec402d403380fa0bcc17f805b1e8206c200ec2ff05e6016c00e82f305fe00cc8e781b080670bcc17f80ce803b0bcc17f80cf003a0bcc01982ff022601840d8403381aa02fc33b8125024e0bcc08082ff06f60de42458033046e045c1f1813e81ab0fcc17982ff01a902fe1f982f305fe02fc06ac49506f63bb400940bf803a035417f817520da08da00ec3f305f60bcc17f801d0cd200ac0d984410d2e0d8415880be81ab044c06a806181c23d048cd40598382055c077805908fa059c8cd833a80b3059c0e0805908920db407782fd03020c5c0bd405986ca0da407781c100c206040be81670766067c07580591565018623981c100c103be07782f503823e747fd40ef81de0d9417a817903020ec435b40ef85ea07047ce844881d7000419d84b70002420c19d40e98b56456206ed1390af6051a046d1cd22c23dc4046403181e21aca00dc5ab005a00c488285330035035e2cf85ab0cee112c2228463061607dc5ad40cf81d203ba05fc61b017e0bfc17982af1f3a2b2c0af8eed036100be81c845b005d02ee6af85011ab902c68e880c0812f00a40ef4093819e025a00fc01f12a901a61798004803f007c0aa8a7b14f20b944df869f0462175413485b71d2a190c87f87a121fa024c382870d0eb2184432d81d3047e09441ab85f9020a02ea00fc0b100d2007c53184d5132d02ee854819904c901a613480b1003e298c2db89bf14f240ac3d0875900d228ba058c2f3000a02ae134815480df3cd400f402589c228ba00fd14f003e17942c281110ec23d347db87d0803f009400f914f00de043c07d406fa29e02ac2828073036100968a7801f090e009405d8ac2804b453c00f848701b9007e8a780011dee1a8c01b80ab021e007c338858503821454009835b004a2d047d89089010a020c8d282a70ebe05841b980b1085603ac037872901ea3b8406b858b2149007e8a78001006e007a088d14f003f070400f410f8d6e1ae431191b6815700dc8a780ab210a05a403c4037806e3edc05540f5838202ac181803706b62d04009406f80de03d45a086491095022e0458034803f007c009407980263ee403c40d39c523ab48c34019942200642758a208033006450a84e7142101867fd82ff0399006600c8a1709c2284200cd039143a00647928a1909aa284200cc01900c2034c09d811281a7167c26a84d113aa288a030c0190b3e3cfc2f783752365006600c80d300c10066087837509aa0064508410f8b3e289c4ea810e803317bc1ba83c109aa00642688a22803328c4254859f1f0e006416f8a2f036e26cc799833113ea1e7c03b85cc821f139c26a8a4280cb0194011410b897a0622040c1c10101037627384e11631021e2f28f0080a7014c51b405b80b6) (ReplayFast.packedGroup 6 0x540158038804300cc01a400389ae000c00d80150006070405f80208067070400a803f0382018c28740158066005401dc4eb09c6006c5124033802a00be00d8033002500560178015007600f425c80031e7604d411b403d807a005201dc015007600bc01ec16721e100ee0018015007a00ec157403d822e000a00ac00300323f6c00a826d09ae013200ac181000600f47ed802f096e0054157403d897200ba01dc4c10029002e044800b147900060008050806f00040404035800201d2019c001015900be0008598805b00040bf40278002037a011c00112b1007e00089fe8027000452d400f800229f2006c00114d9002600184d7000228cc26a8002800b00142bb829e800b059c0c080928007010c000c0050002000c0078a4f09ba002400280010006290a004c66f00020442002c0050002003c03240058002003c26a8a25000a0004004800d00da03d400c8f330f3e1e8426a82df024e00644a489f500aa01dc4d94005800204940078004801b000409284d1001a0474525400d80120bc479b8001024e003c2658a2502aa27dc7b689b8801300040a440058996295a000c06100f20004002806f05d20bac7a680c5006e009c76d8034800b018400083a5000a003400f811300123bdc009866f01523a9435d80c31d96164409d8f4480270e94006801f001201e4351806100020014089864d00261f4401182ed00e5004e04d817502da004a011c00900f2016200fc6651f3a1924323400d801a00144a8400d800a0e940308001016e00340898a63004600cc187801e8047002435b401f803e0f1c532401f8f421d6c31c8a5c80273ffc1a58056801b0e947ce82f10d2e156c75480870c9201040818635007a28dc16f81550baa09a4539870b0d821af43c186ad0bee1284016802280130014175806901562542002c061000201e40028009001a027486c80e301621f42006c00500120e94030800100f2095c039817505da004a004c061000201e417482eb1e9a00ec01a400580c200047e983a500f2001417882e905d63d343078f2901860314171807f00fa009c04b812902c6062c0684005966613542658a24800301e40d882f10012000402d82eb00f2001400f802f074a3d2c0cd8f648003002417582e905e201e40008697000a007c02285610b9a00341e3898b04d2255a006c2eb05d20b7c3cf815504d2003403b8930808b1bfc23d8f1c801301e40048005008a02bc017c2eb003e0ba4017815504d2011c006404580120ba41d280450226013c0298f971ee20dc432680ee80a701e4084404f80f20424174812f050a0e0c0a58091010a020c0874045874a002400282eb05d201e47b88e29009e095c05d81751bae092c0aa40098ab60bac17482f100f200f404386490d0e0024083808d00e201140ba8257013a3b4c0348321053d0116175855b05e2021c32486870012041c046807100f20abc17482f1010e1a1c08382eb007a192403c86a3013a3f6c066805f00ba014c2f483930736011434d830880e3289c27089710047055459785ed13b1002601181710011008e011800985e2021c324866500f2093c17582e9025e04fc2f4800880a71fcc768824e80470bc404386870c920b6401e855b05d60ba416f807908f605d4011801b005a0a7c02980711296129c268896e80a7040c4a881550baa09a42fb877b0e123e54513402385e2021c343864905b205b403c82e908f634bc0ba803d05d60a9c3af909b1ec602bc029914d004613f40b140878cca06cc000869280f3059c17a8f37239a453c7db8078808f0a3c0af80471ee20ca2031c0630002037a038c173000a08ec053885a80c7000400d807480b300ec07b404d80b201348d34059809a2d54026801b00c5014600d8a9a809b0134038808b00e2021c0168051009a000452680d91e6e0ba47ce8a791fb628c422980b91cd201646ad87611b8901460388051009a022e59084e715b101460388087005a01340008a4d13fa04840288a7908a63f6c6e2847b1f7200ec6f18e13031a356a02cc195034206ac7098de32162356a028c66500e2021c016804d00023aa47ce8fdb1d0a053405b805900a21de44d1844f133d016625b864b00b2095a043c071009a021c59a85671639021e038804d010e13642628ad8810f2c842638ac680e301340008106809b013400d80679462138452c404d809a023404f811309aa28c2032c4d509962b42026ca3109c2013202fc36b0ab901761b58f9a808731dc533404192ee26ac4f185ed169900b6016900b005a0ee425c90f10c4605c47fe86b2805b01040074029803a0c0a011c29f1f620c7200dc1c1005212cc03291031e4a04ac79385110a1e010c23284670c9e006c07681dd026d006e01484b30a1e119c792812b004619dc03284651e4e010c32783f301ae006c28883691e1a0ee48d78141219e04ec0d882df055a03a400f85cd0ac202cc6b180a5013100a6259802d025600a406080e30a2100b6084812b005a2d14259850e80a32ae42278ac6809f03341b5810e809b135459a4025804a295a018c02700a1000e0e0800280170ff4044849f14b1000e08e800f024e04647c88003001603fc8e581088017049c08c800302a604747c88f71024a03e4127801d1e6e050c0b081468007000c08e812702323e441278f71024a01bc00e8f371c16042c3f987bd0a06))) (q (q (ReplayFast.packedGroup 4 0x56c086808f003e116c005806b02a9000617880030012003400e80d50382046428180bd000202547e58183002a116c2388031049d00560048003001a02f40e080011f96007406a80950232140c00d801900160c72000c001004e0552000c00903820464012845b0036005401680090006006c16f800d017a006431e80010b7e128c51285e10546004a000c00903820464012845b0001005600481c10232009422d801b0056019c00180090c7a0704006801d01aa046428182df017a00642df86ad0f3e1e6438c8e9100460052015c009003600b2012c0030012009c0e0800d003a035408c850300360b7c05e80190016019c32185bf0d5a1e7c3cc87191d22055400a8025004709fc160804900460e6472440278012000c0e0800d003a035408c8503003602f400c811b0b2a03c4013864f0016012c00290d90191009e00481c10232006c22d8026801b002400d80670012009c0e0802b003200348c580888063276c09680310fe500ae0048003038204c2006c0090036000c015810500ce003401184eb129100362ad83e714a2003426f8a28805700240018021001229d400180090382007407580fb020204540158123029e03f4064402b820e0022010c4b3006e019a00fd04306b500564fd827f003d000e00a8003001d005601080090382) (ReplayFast.packedGroup 2 0x1c00080090382001c0028200800f000c00e40018012000c000800d05a20b3c08a80d4800b000c000800d02ba3ca406a4001800600240068001000e005c067800b20da4364002400b8006002400881c101ca001c7c880c88003000c004801d03820004014800d01aa02f400c813900360464281815900f6)) (q (ReplayFast.packedGroup 1 0xa000c0010006002400d84e31395000e017800880030024001800d0002001c00780bd0032128c002400780760022002c01b0025000600480030042) (ReplayFast.packedGroup 0 0x109d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25117 : (runProg 6 (evenMask 217) (s25117,get4 s25117 0) p25117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25117 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4282 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,Z5447,Z968,Z968⟩,⟨Z2147,(R (R Z6292 u64 64) u128 128),Z2147,Z2147⟩,⟨Z2898,Z7442,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z170 68),(R Z4508 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),(R Z5656 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2292,Z6526,Z2292,Z2292⟩,⟨(R Z3075 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4658,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1649 96),Z5775,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,(R (R Z6873 u64 64) u128 128),Z2472,Z2472⟩,Z3505⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z5225 u29 29) u93 93),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1928,Z6030,Z1928,Z1928⟩,⟨Z2710,Z7124,Z2710,Z2710⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4338,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z5531 u29 29) u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R u121 Z2936 121),Z7504,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4542 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1373,Z5688,Z1373,Z1373⟩,⟨Z2354,Z6634,Z2354,Z2354⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z512 15),Z4700,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1755,(R Z5800 u126 126),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6928,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3585⟩,⟨⟨(R u15 Z717 15),Z5278,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨(R u117 Z2745 117),Z7191,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4394 u29 29) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5551 u29 29) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2236 u111 111),Z6418,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2952 57),Z7601,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4572,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1398,(R Z5720 u103 103),Z1398,Z1398⟩,⟨(R u78 Z2392 78),(R (R Z6697 u64 64) u128 128),(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3339⟩,⟨⟨(R u4 Z561 4),(R Z5095 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1816 u103 103),Z5832,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2611,(R (R Z6970 u64 64) u128 128),Z2611,Z2611⟩,Z3684⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z2038,Z6162,Z2038,Z2038⟩,⟨(R u53 Z2762 53),Z7276,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4472 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z5568 u29 29) u93 93),Z1178,Z1178⟩,⟨Z2272,Z6471,Z2272,Z2272⟩,⟨(R u57 Z3013 57),(R (R Z7704 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4618,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1571,(R Z5742 u103 103),Z1571,Z1571⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6779,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3385⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5136 u86 86) u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u68 Z1854 68),Z5958,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R (R Z7033 u64 64) u128 128),Z2671,Z2671⟩,Z3784⟩,⟨⟨(R Z913 u86 86),(R Z5399 u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2079 u103 103),Z6226,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2822 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4291 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5473,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2163,Z6304,Z2163,Z2163⟩,⟨Z2908,Z7461,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z174 68),(R Z4515 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1308,Z5664,Z1308,Z1308⟩,⟨(R u47 Z2299 47),Z6577,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3093,(R (R Z7842 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z428 65),Z4674,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),Z5780,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6886,Z2498,Z2498⟩,Z3536⟩,⟨⟨(R u78 Z700 78),(R (R Z5230 u29 29) u93 93),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1935,Z6042,Z1935,Z1935⟩,⟨Z2716,(R (R Z7151 u64 64) u128 128),Z2716,Z2716⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4362 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5536 u29 29) u93 93) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨(R u121 Z2940 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4552 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1379,Z5694,Z1379,Z1379⟩,⟨Z2362,(R (R Z6652 u64 64) u128 128),Z2362,Z2362⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z540 u79 79),(R Z4722 u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1763,Z5813,Z1763,Z1763⟩,⟨Z2581,Z6937,Z2581,Z2581⟩,Z3620⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5294,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1974,Z6102,Z1974,Z1974⟩,⟨(R u117 Z2750 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4402 u29 29) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,(R (R Z5555 u29 29) u93 93),Z1134,Z1134⟩,⟨(R Z2240 u111 111),Z6426,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2974 121),Z7639,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4582 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,(R Z5724 u103 103),Z1418,Z1418⟩,⟨(R u47 Z2404 47),Z6716,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3353⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1825 4),Z5838,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R (R Z6981 u64 64) u128 128),Z2635,Z2635⟩,Z3725⟩,⟨⟨(R u65 Z840 65),(R (R Z5361 u90 90) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2053,Z6174,Z2053,Z2053⟩,⟨(R u117 Z2785 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4484,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1186,(R (R Z5574 u29 29) u93 93),Z1186,Z1186⟩,⟨Z2276,(R (R Z6489 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u121 Z3028 121),Z7782,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4626,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1586 96),Z5761,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6787,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3415⟩,⟨⟨(R u78 Z682 78),(R Z5149 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,Z7042,Z2681,Z2681⟩,Z3794⟩,⟨⟨Z917,(R Z5404 u90 90),Z917,Z917⟩,⟨(R u57 Z2086 57),Z6238,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4303 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5521 u29 29) u93 93) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2173,Z6322,Z2173,Z2173⟩,⟨(R u57 Z2920 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4524 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1346,Z5668,Z1346,Z1346⟩,⟨(R Z2345 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨Z1726,(R Z5786 u126 126),Z1726,Z1726⟩,⟨(R (R Z2504 u111 111) u128 128),Z6902,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3546⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z5251,(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1945,Z6054,Z1945,Z1945⟩,⟨(R u117 Z2737 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4378 u29 29) u93 93) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z2196 47),Z6382,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2944 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4562,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1387,(R Z5703 u126 126),Z1387,Z1387⟩,⟨Z2376,(R (R Z6669 u64 64) u128 128),Z2376,Z2376⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z545 u79 79),(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1787,Z5818,Z1787,Z1787⟩,⟨Z2600,(R (R Z6945 u64 64) u128 128),Z2600,Z2600⟩,Z3641⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z7229,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4410 u29 29) u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1153,(R (R Z5560 u29 29) u93 93),Z1153,Z1153⟩,⟨Z2245,(R (R Z6446 u64 64) u128 128),Z2245,Z2245⟩,⟨Z2999,(R (R Z7659 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z345 4),Z4592,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1426 96),(R (R Z5730 u103 103) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6733,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5108 u29 29) u86 86) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1833 4),Z5843,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z7007,Z2659,Z2659⟩,Z3749⟩,⟨⟨Z859,(R (R (R Z5371 u90 90) u103 103) u126 126),Z859,Z859⟩,⟨Z2068,Z6186,Z2068,Z2068⟩,⟨(R u53 Z2808 53),Z7303,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4489,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),(R (R Z5578 u29 29) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2281,Z6498,Z2281,Z2281⟩,⟨(R u121 Z3038 121),(R (R Z7796 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z384,Z4638,Z384,Z384⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5765,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u47 Z2456 47),Z6812,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3430⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z5165 u86 86),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u53 Z1879 53),Z5994,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,Z7071,Z2693,Z2693⟩,Z3803⟩,⟨⟨Z945,(R Z5412 u90 90),Z945,Z945⟩,⟨(R u121 Z2117 121),Z6258,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R (R Z7410 u64 64) u128 128),Z2878,Z2878⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4326 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5525 u29 29) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2177,Z6336,Z2177,Z2177⟩,⟨(R u121 Z2932 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4532 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1363,Z5680,Z1363,Z1363⟩,⟨Z2349,Z6622,Z2349,Z2349⟩,(R Z3104 u128 128)⟩,⟨⟨(R u78 Z473 78),Z4692,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1736,Z5792,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6913,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩,⟨⟨(R u15 Z713 15),(R Z5267 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1963,Z6076,Z1963,Z1963⟩,⟨(R u117 Z2741 117),Z7179,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4386 u29 29) u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R (R Z5545 u29 29) u93 93),Z1082,Z1082⟩,⟨Z2224,(R (R Z6400 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4566,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1391,(R (R Z5715 u103 103) u126 126),Z1391,Z1391⟩,⟨(R u78 Z2383 78),Z6682,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z5091 u86 86) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨Z2607,Z6964,Z2607,Z2607⟩,Z3647⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z2030,Z6145,Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z7261,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4418 u29 29) u93 93),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1169,(R (R (R Z5564 u29 29) u93 93) u126 126),Z1169,Z1169⟩,⟨Z2268,Z6466,Z2268,Z2268⟩,⟨(R u57 Z3003 57),(R (R Z7681 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4600,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1438 96),(R (R Z5736 u103 103) u126 126),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2412 47),(R (R Z6747 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3378⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5114 u29 29) u86 86) u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1838 4),(R Z5862 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R (R Z7021 u64 64) u128 128),Z2665,Z2665⟩,Z3778⟩,⟨⟨Z885,(R Z5390 u90 90),Z885,Z885⟩,⟨Z2073,Z6208,Z2073,Z2073⟩,⟨(R u53 Z2818 53),Z7334,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4198 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4498,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z5584 u29 29) u93 93) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2287,Z6509,Z2287,Z2287⟩,⟨Z3052,(R (R Z7811 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z395 1),Z4649,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1640 96),Z5770,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 Z2463 47),Z6835,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3489⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5177 u86 86),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u117 Z1914 117),Z6014,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2703,Z7107,Z2703,Z2703⟩,Z3823⟩,⟨⟨Z961,(R (R Z5424 u29 29) u93 93),Z961,Z961⟩,⟨(R u121 Z2126 121),Z6274,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),Z7423,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4286 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5453,Z969,Z969⟩,⟨Z2149,Z6294,Z2149,Z2149⟩,⟨Z2904,(R (R Z7443 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z171 68),Z4510,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),(R Z5658 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2293,(R (R Z6530 u64 64) u128 128),Z2293,Z2293⟩,⟨Z3086,(R (R Z7832 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z422 65),(R Z4666 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5776,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2491,(R (R Z6880 u64 64) u128 128),Z2491,Z2491⟩,Z3530⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5226 u29 29) u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1929,Z6034,Z1929,Z1929⟩,⟨Z2713,Z7126,Z2713,Z2713⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4340,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5533 u29 29) u93 93) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2184,Z6354,Z2184,Z2184⟩,⟨(R u121 Z2937 121),Z7506,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4543 u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1375,Z5689,Z1375,Z1375⟩,⟨Z2356,Z6638,Z2356,Z2356⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z517,(R Z4702 u126 126),Z517,Z517⟩,⟨Z1760,Z5801,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6931 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3586⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5283 u126 126),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z7193,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4396 u29 29) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R Z5552 u29 29) u93 93),Z1129,Z1129⟩,⟨(R Z2237 u111 111),Z6422,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2953 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4574,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1410,(R Z5721 u103 103),Z1410,Z1410⟩,⟨(R Z2395 u126 126),(R (R Z6698 u64 64) u128 128),(R Z2395 u126 126),(R Z2395 u126 126)⟩,Z3341⟩,⟨⟨(R u4 Z563 4),(R Z5098 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1817 u103 103),(R Z5835 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3690⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2044,(R (R Z6166 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u53 Z2763 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4476,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R (R Z5569 u29 29) u93 93),Z1179,Z1179⟩,⟨Z2273,Z6474,Z2273,Z2273⟩,⟨(R u57 Z3014 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4620,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u15 Z1572 15),(R Z5747 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6780,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3388⟩,⟨⟨(R u78 Z679 78),(R (R Z5141 u86 86) u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1857 68),Z5962,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R (R Z7036 u64 64) u128 128),Z2675,Z2675⟩,Z3786⟩,⟨⟨(R Z914 u90 90),(R (R Z5401 u90 90) u126 126),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2080 u103 103),(R (R Z6230 u64 64) u128 128),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2833 117),Z7383,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4294 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z5478,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2164,Z6306,Z2164,Z2164⟩,⟨(R Z2909 u128 128),Z7466,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z175,(R Z4518 u103 103),Z175,Z175⟩,⟨(R Z1310 u30 30),Z5665,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2330,Z6578,Z2330,Z2330⟩,⟨Z3094,(R (R Z7845 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z430 65),Z4676,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1698 65),(R Z5781 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6899,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3538⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5233 u29 29) u93 93) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2717,(R (R Z7157 u64 64) u128 128),Z2717,Z2717⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4368,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5537 u29 29) u93 93) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2188,Z6374,Z2188,Z2188⟩,⟨(R u121 Z2941 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4554,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1381,Z5695,Z1381,Z1381⟩,⟨Z2365,Z6654,Z2365,Z2365⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z541 u79 79),Z4727,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1764,Z5815,Z1764,Z1764⟩,⟨Z2582,Z6938,Z2582,Z2582⟩,Z3633⟩,⟨⟨(R u15 Z722 15),(R Z5296 u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1975,Z6106,Z1975,Z1975⟩,⟨(R u117 Z2751 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4404 u29 29) u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z5556 u29 29) u93 93),Z1135,Z1135⟩,⟨(R Z2241 u111 111),Z6430,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2975 121),Z7641,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4584 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),(R Z5725 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6719,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3355⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5105 u29 29) u86 86) u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1827 4),Z5839,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6990,Z2639,Z2639⟩,Z3726⟩,⟨⟨(R u65 Z843 65),(R (R Z5365 u90 90) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2055,Z6178,Z2055,Z2055⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z7289 u64 64) u128 128),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4486,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5575 u29 29) u93 93) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2278,(R (R Z6490 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u121 Z3029 121),(R (R Z7786 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4628,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1588 96),Z5762,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z6792 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3417⟩,⟨⟨(R u78 Z683 78),(R Z5150 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1863 68),Z5978,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R (R Z7052 u64 64) u128 128),Z2683,Z2683⟩,Z3797⟩,⟨⟨Z935,(R Z5405 u90 90),Z935,Z935⟩,⟨(R u57 Z2089 57),Z6242,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4306 u90 90) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5522 u29 29) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2174,Z6326,Z2174,Z2174⟩,⟨(R u57 Z2929 57),Z7474,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4526 u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,Z5669,Z1347,Z1347⟩,⟨Z2346,(R (R Z6600 u64 64) u128 128),Z2346,Z2346⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z461 u14 14),(R Z4686 u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1729,(R Z5788 u126 126),Z1729,Z1729⟩,⟨(R (R Z2505 u111 111) u128 128),Z6906,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3547⟩,⟨⟨(R u15 Z710 15),(R Z5256 u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1952,Z6056,Z1952,Z1952⟩,⟨(R u117 Z2738 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4380 u29 29) u93 93) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5541 u29 29) u93 93) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2198,Z6386,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z7567,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4563,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1388,Z5704,Z1388,Z1388⟩,⟨(R u78 Z2378 78),(R (R Z6670 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z546,(R (R Z5076 u86 86) u90 90),Z546,Z546⟩,⟨Z1788,Z5819,Z1788,Z1788⟩,⟨Z2601,Z6953,Z2601,Z2601⟩,Z3642⟩,⟨⟨Z758,(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103),Z758,Z758⟩,⟨(R u47 Z1986 47),Z6126,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2755 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4412 u29 29) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R (R Z5561 u29 29) u93 93),Z1160,Z1160⟩,⟨Z2248,(R (R Z6448 u64 64) u128 128),Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4594,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1427 96),(R Z5731 u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u47 Z2409 47),Z6734,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5109 u29 29) u86 86) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1834 4),(R Z5845 u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R (R Z7008 u64 64) u128 128),Z2660,Z2660⟩,Z3756⟩,⟨⟨Z875,(R Z5374 u90 90),Z875,Z875⟩,⟨Z2070,Z6188,Z2070,Z2070⟩,⟨(R u53 Z2809 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4490,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z5579 u29 29) u93 93) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2282,Z6501,Z2282,Z2282⟩,⟨(R u121 Z3039 121),Z7801,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R Z4642 u126 126),Z387,Z387⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5766 u126 126),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u47 Z2458 47),Z6823,(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3470⟩,⟨⟨(R u78 Z687 78),(R (R Z5170 u86 86) u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u117 Z1903 117),Z6002,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2694,Z7077,Z2694,Z2694⟩,Z3806⟩,⟨⟨Z948,(R (R Z5417 u90 90) u126 126),Z948,Z948⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2880 u64 64),Z7412,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4246 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4328 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z5527 u29 29) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2178,Z6342,Z2178,Z2178⟩,⟨(R u121 Z2933 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4534 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1365,Z5681,Z1365,Z1365⟩,⟨Z2350,(R (R Z6626 u64 64) u128 128),Z2350,Z2350⟩,Z3105⟩,⟨⟨(R u78 Z479 78),Z4694,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1738,Z5793,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3575⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5269,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1964,Z6077,Z1964,Z1964⟩,⟨(R u117 Z2742 117),Z7184,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4388 u29 29) u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z5546 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2225,Z6402,Z2225,Z2225⟩,⟨(R u57 Z2949 57),Z7584,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z304,Z4567,Z304,Z304⟩,⟨Z1392,(R Z5717 u103 103),Z1392,Z1392⟩,⟨Z2385,(R (R Z6686 u64 64) u128 128),Z2385,Z2385⟩,(R Z3263 u111 111)⟩,⟨⟨(R u4 Z555 4),(R Z5092 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1813 u103 103),(R Z5826 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2608,Z6965,Z2608,Z2608⟩,Z3649⟩,⟨⟨(R u78 Z797 78),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z2032,Z6146,Z2032,Z2032⟩,⟨(R u53 Z2759 53),Z7263,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4146 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4420 u29 29) u93 93),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1175,(R (R Z5565 u29 29) u93 93),Z1175,Z1175⟩,⟨Z2269,Z6468,Z2269,Z2269⟩,⟨(R u57 Z3010 57),(R (R Z7684 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4604,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1439 96),(R Z5737 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2413 47),Z6749,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3380⟩,⟨⟨Z595,(R Z5130 u86 86),Z595,Z595⟩,⟨(R u68 Z1848 68),Z5870,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7022,Z2666,Z2666⟩,Z3780⟩,⟨⟨Z888,(R (R Z5395 u90 90) u126 126),Z888,Z888⟩,⟨Z2076,Z6210,Z2076,Z2076⟩,⟨(R u53 Z2819 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4502,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u86 86),(R (R Z5585 u29 29) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2289,Z6510,Z2289,Z2289⟩,⟨Z3072,(R (R Z7814 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z396 1),Z4650,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5771,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2465,Z6850,Z2465,Z2465⟩,Z3493⟩,⟨⟨(R u78 Z691 78),(R (R Z5192 u86 86) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u117 Z1917 117),Z6022,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z7112,Z2705,Z2705⟩,Z3826⟩,⟨⟨Z964,(R (R Z5428 u29 29) u93 93),Z964,Z964⟩,⟨(R u121 Z2128 121),Z6278,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2891,Z7428,Z2891,Z2891⟩,(R (R Z4270 u90 90) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4288 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R Z5456 u103 103),Z970,Z970⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R Z2906 u128 128),Z7457,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4513 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5660 u103 103),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2294,(R (R Z6532 u64 64) u128 128),Z2294,Z2294⟩,⟨Z3088,(R (R Z7836 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z424 65),(R Z4668 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z5777 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,(R (R Z6883 u64 64) u128 128),Z2493,Z2493⟩,Z3531⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z5227 u29 29) u93 93),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨Z2714,(R (R Z7127 u64 64) u128 128),Z2714,Z2714⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5534 u29 29) u93 93) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,⟨(R u121 Z2938 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z225,(R (R Z4546 u103 103) u126 126),Z225,Z225⟩,⟨Z1377,(R Z5691 u126 126),Z1377,Z1377⟩,⟨Z2359,Z6646,Z2359,Z2359⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z529,Z4706,Z529,Z529⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,Z3587⟩,⟨⟨(R u15 Z719 15),Z5285,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1972,(R (R Z6098 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z7194,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3880⟩⟩,⟨⟨⟨Z88,(R (R Z4398 u29 29) u93 93),Z88,Z88⟩,⟨Z1130,(R (R Z5553 u29 29) u93 93),Z1130,Z1130⟩,⟨(R Z2238 u111 111),Z6424,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7629 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4579,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1415 u32 32),(R Z5722 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2402 47),(R (R Z6700 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3351⟩,⟨⟨(R u4 Z564 4),(R (R Z5100 u86 86) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1818,Z5836,Z1818,Z1818⟩,⟨Z2623,Z6978,Z2623,Z2623⟩,Z3691⟩,⟨⟨(R u96 Z804 96),(R Z5355 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2047,(R (R Z6168 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u117 Z2780 117),Z7278,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4480,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R (R Z5570 u29 29) u93 93) u126 126),Z1180,Z1180⟩,⟨Z2274,Z6478,Z2274,Z2274⟩,⟨(R u121 Z3026 121),(R (R Z7726 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4622,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u15 Z1573 15),(R Z5751 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u47 Z2418 47),Z6781,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3412⟩,⟨⟨(R u78 Z680 78),(R (R Z5143 u86 86) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1859 68),Z5966,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,Z7038,Z2677,Z2677⟩,Z3787⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5402 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2081 u103 103),(R (R Z6232 u64 64) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2834 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4298 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z5496,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2166,Z6314,Z2166,Z2166⟩,⟨(R Z2910 u128 128),(R (R Z7467 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4520 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1311 u30 30),Z5666,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2342 u111 111),Z6582,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3098,(R (R Z7851 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z431 65),Z4680,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),Z5783,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u111 111),(R (R Z6900 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3540⟩,⟨⟨(R u15 Z707 15),(R (R Z5234 u29 29) u93 93),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1939,Z6050,Z1939,Z1939⟩,⟨Z2718,(R (R Z7162 u64 64) u128 128),Z2718,Z2718⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4374 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5538 u29 29) u93 93) u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2189,Z6377,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z253 u14 14),Z4556,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1384,Z5698,Z1384,Z1384⟩,⟨(R Z2370 u14 14),Z6658,(R Z2370 u14 14),(R Z2370 u14 14)⟩,(R Z3183 u30 30)⟩,⟨⟨Z543,(R Z4730 u126 126),Z543,Z543⟩,⟨Z1765,(R Z5816 u126 126),Z1765,Z1765⟩,⟨Z2585,Z6940,Z2585,Z2585⟩,Z3635⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5297,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1976,Z6110,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3935⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4406 u29 29) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R (R (R Z5557 u29 29) u93 93) u126 126),Z1137,Z1137⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R u121 Z2980 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4586,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),(R Z5728 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2406 47),Z6725,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3357⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5106 u29 29) u86 86) u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1828 4),(R Z5841 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R (R Z6991 u64 64) u128 128),Z2649,Z2649⟩,Z3727⟩,⟨⟨(R u65 Z845 65),(R (R Z5366 u90 90) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2056,Z6182,Z2056,Z2056⟩,⟨Z2806,(R (R Z7292 u64 64) u128 128),Z2806,Z2806⟩,(R Z4179 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4487,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1207 u32 32),(R (R Z5576 u29 29) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2279,(R (R Z6491 u64 64) u128 128),Z2279,Z2279⟩,⟨(R u121 Z3036 121),(R (R Z7790 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4630,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1597,Z5763,Z1597,Z1597⟩,⟨Z2454,Z6798,Z2454,Z2454⟩,Z3418⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5155 u86 86) u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u68 Z1864 68),Z5982,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,Z7054,Z2684,Z2684⟩,Z3800⟩,⟨⟨Z941,(R Z5408 u90 90),Z941,Z941⟩,⟨(R u121 Z2112 121),Z6246,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2847 117),Z7399,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4310 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z5523 u29 29) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2175,Z6330,Z2175,Z2175⟩,⟨(R u121 Z2930 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4528 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R Z5670 u126 126),Z1349,Z1349⟩,⟨(R Z2347 u111 111),Z6602,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3102⟩,⟨⟨(R Z462 u14 14),(R Z4688 u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1734,Z5789,Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z6908,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3548⟩,⟨⟨(R u15 Z711 15),(R Z5261 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1955,Z6058,Z1955,Z1955⟩,⟨(R u117 Z2739 117),Z7173,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4382 u29 29) u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5543 u29 29) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u47 Z2207 47),Z6394,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2946,Z7574,Z2946,Z2946⟩⟩,⟨⟨(R Z277 u86 86),Z4564,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1389,(R Z5707 u126 126),Z1389,Z1389⟩,⟨Z2379,(R (R Z6672 u64 64) u128 128),Z2379,Z2379⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z5079 u86 86) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1789,(R Z5821 u126 126),Z1789,Z1789⟩,⟨Z2602,Z6957,Z2602,Z2602⟩,Z3644⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u47 Z1995 47),Z6134,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2756 53),Z7244,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4127 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4414 u29 29) u93 93) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R (R Z5562 u29 29) u93 93),Z1161,Z1161⟩,⟨Z2264,Z6450,Z2264,Z2264⟩,⟨(R u57 Z3001 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4598,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1429,(R Z5732 u103 103),Z1429,Z1429⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6740,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3375⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5112 u29 29) u86 86) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1836 4),(R Z5852 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R (R Z7015 u64 64) u128 128),Z2661,Z2661⟩,Z3763⟩,⟨⟨Z877,(R Z5379 u90 90),Z877,Z877⟩,⟨Z2071,Z6190,Z2071,Z2071⟩,⟨(R u53 Z2810 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4194⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4492,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),(R (R Z5580 u29 29) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2284,Z6506,Z2284,Z2284⟩,⟨(R u121 Z3040 121),(R (R Z7802 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4644 u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5768,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u47 Z2459 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3471⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z5174 u86 86),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u117 Z1905 117),Z6006,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2697,Z7078,Z2697,Z2697⟩,Z3808⟩,⟨⟨Z952,(R (R (R Z5420 u29 29) u93 93) u103 103),Z952,Z952⟩,⟨(R u121 Z2123 121),Z6266,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2881 u64 64),Z7421,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5528 u29 29) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2180,(R (R Z6346 u64 64) u128 128),Z2180,Z2180⟩,⟨(R u121 Z2934 121),Z7493,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4538 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1370,(R Z5685 u126 126),Z1370,Z1370⟩,⟨Z2351,(R (R Z6628 u64 64) u128 128),Z2351,Z2351⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z490 u90 90),Z4696,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1744,(R Z5794 u126 126),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6917,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3582⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z5270,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1965,Z6078,Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z7186,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4390 u29 29) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5549 u29 29) u93 93) u126 126),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2230,Z6406,Z2230,Z2230⟩,⟨(R u57 Z2950 57),Z7586,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z310,Z4568,Z310,Z310⟩,⟨Z1393,(R Z5718 u103 103),Z1393,Z1393⟩,⟨(R u78 Z2387 78),(R (R Z6688 u64 64) u128 128),(R u78 Z2387 78),(R u78 Z2387 78)⟩,Z3331⟩,⟨⟨(R u4 Z557 4),(R Z5093 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1814 u103 103),Z5827,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2609,Z6967,Z2609,Z2609⟩,Z3651⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2033,Z6150,Z2033,Z2033⟩,⟨(R u53 Z2760 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4150 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4469 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,(R (R Z5566 u29 29) u93 93),Z1176,Z1176⟩,⟨Z2270,Z6469,Z2270,Z2270⟩,⟨(R u57 Z3011 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4608,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1444 u90 90),(R Z5738 u103 103),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z6763 u64 64) u128 128),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3382⟩,⟨⟨(R u78 Z632 78),(R Z5131 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1851 68),Z5931,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R (R Z7026 u64 64) u128 128),Z2667,Z2667⟩,Z3782⟩,⟨⟨Z894,(R Z5397 u90 90),Z894,Z894⟩,⟨(R Z2077 u103 103),Z6214,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2820 53),Z7366,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4504,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R (R Z5586 u29 29) u93 93) u126 126),Z1235,Z1235⟩,⟨Z2290,Z6514,Z2290,Z2290⟩,⟨(R Z3073 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4652,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5772 u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2467,(R (R Z6862 u64 64) u128 128),Z2467,Z2467⟩,Z3495⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z5198 u90 90),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R Z1919 u103 103),(R (R Z6026 u64 64) u128 128),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2707,(R (R Z7117 u64 64) u128 128),Z2707,Z2707⟩,Z3827⟩,⟨⟨Z966,(R (R (R Z5429 u29 29) u93 93) u126 126),Z966,Z966⟩,⟨Z2136,Z6286,Z2136,Z2136⟩,⟨Z2892,(R (R Z7433 u64 64) u128 128),Z2892,Z2892⟩,(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4290 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z5465,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2154,Z6302,Z2154,Z2154⟩,⟨(R Z2907 u128 128),(R (R Z7460 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4514 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,Z5663,Z1302,Z1302⟩,⟨Z2295,Z6574,Z2295,Z2295⟩,⟨Z3092,(R (R Z7839 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z427 65),Z4672,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),Z5779,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z6884,Z2495,Z2495⟩,Z3534⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z5228 u29 29) u93 93),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1933,Z6038,Z1933,Z1933⟩,⟨Z2715,(R (R Z7144 u64 64) u128 128),Z2715,Z2715⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4354,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5535 u29 29) u93 93) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2186,Z6366,Z2186,Z2186⟩,⟨(R u121 Z2939 121),Z7516,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z228,(R (R Z4548 u103 103) u126 126),Z228,Z228⟩,⟨Z1378,Z5693,Z1378,Z1378⟩,⟨Z2360,(R (R Z6650 u64 64) u128 128),Z2360,Z2360⟩,(R Z3179 u64 64)⟩,⟨⟨Z535,(R Z4714 u126 126),Z535,Z535⟩,⟨Z1762,Z5811,Z1762,Z1762⟩,⟨Z2576,Z6935,Z2576,Z2576⟩,Z3613⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5290 u126 126),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1973,(R (R Z6100 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2749 117),Z7198,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4400 u29 29) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1132,(R (R Z5554 u29 29) u93 93),Z1132,Z1132⟩,⟨Z2239,Z6425,Z2239,Z2239⟩,⟨(R u57 Z2955 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z334,Z4580,Z334,Z334⟩,⟨(R Z1417 u32 32),(R (R Z5723 u103 103) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u47 Z2403 47),(R (R Z6710 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3352⟩,⟨⟨(R u4 Z566 4),(R Z5101 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1822 4),(R Z5837 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6980,Z2634,Z2634⟩,Z3696⟩,⟨⟨(R u1 Z814 1),(R Z5356 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2052,Z6170,Z2052,Z2052⟩,⟨(R u117 Z2782 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4482,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R (R Z5571 u29 29) u93 93),Z1182,Z1182⟩,⟨Z2275,Z6486,Z2275,Z2275⟩,⟨(R u121 Z3027 121),(R (R Z7729 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4624,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1584 96),(R (R Z5752 u103 103) u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6782,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3413⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R (R Z5146 u86 86) u103 103) u126 126),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u68 Z1860 68),Z5970,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,Z7039,Z2680,Z2680⟩,Z3789⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5403 u90 90),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2082,Z6234,Z2082,Z2082⟩,⟨(R u117 Z2836 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4302 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z5500,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2167,Z6318,Z2167,Z2167⟩,⟨(R Z2911 u128 128),Z7472,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4522 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1341,Z5667,Z1341,Z1341⟩,⟨(R Z2344 u111 111),Z6594,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨Z436,Z4682,Z436,Z436⟩,⟨Z1712,(R Z5784 u126 126),Z1712,Z1712⟩,⟨(R (R Z2503 u111 111) u128 128),Z6901,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3543⟩,⟨⟨(R u15 Z708 15),(R Z5247 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1942,Z6052,Z1942,Z1942⟩,⟨(R u53 Z2736 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4376 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R (R (R Z5539 u29 29) u93 93) u103 103),Z1018,Z1018⟩,⟨(R u47 Z2194 47),Z6378,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2943 121),(R (R Z7563 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4560,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1386,Z5699,Z1386,Z1386⟩,⟨Z2375,Z6666,Z2375,Z2375⟩,Z3211⟩,⟨⟨(R Z544 u79 79),(R Z4732 u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1782,Z5817,Z1782,Z1782⟩,⟨Z2598,Z6942,Z2598,Z2598⟩,Z3637⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5312 u126 126),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u47 Z1982 47),Z6118,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2753,Z7223,Z2753,Z2753⟩,Z3950⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4408 u29 29) u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z5559 u29 29) u93 93),Z1146,Z1146⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨(R (R Z2998 u90 90) u126 126),Z7656,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u4 Z341 4),Z4590,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1425 96),(R Z5729 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u47 Z2407 47),(R (R Z6730 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5107 u29 29) u86 86) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1831 4),Z5842,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z7005,Z2658,Z2658⟩,Z3729⟩,⟨⟨(R u65 Z851 65),(R (R Z5368 u90 90) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2067,Z6184,Z2067,Z2067⟩,⟨(R u53 Z2807 53),Z7298,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4182 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4488,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),(R (R Z5577 u29 29) u93 93),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2280,(R (R Z6492 u64 64) u128 128),Z2280,Z2280⟩,⟨(R u121 Z3037 121),(R (R Z7793 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4634,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5764,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u47 Z2455 47),Z6800,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3420⟩,⟨⟨(R u78 Z685 78),(R (R Z5163 u86 86) u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1874 53),Z5986,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2690,Z7068,Z2690,Z2690⟩,Z3801⟩,⟨⟨Z942,(R Z5409 u90 90),Z942,Z942⟩,⟨(R u121 Z2115 121),Z6250,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2859,Z7400,Z2859,Z2859⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4314 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5524 u29 29) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2176,Z6334,Z2176,Z2176⟩,⟨(R u121 Z2931 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4530 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,Z5675,Z1358,Z1358⟩,⟨Z2348,Z6606,Z2348,Z2348⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z466 u14 14),Z4690,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1735,Z5790,Z1735,Z1735⟩,⟨Z2507,Z6910,Z2507,Z2507⟩,Z3550⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5265 u103 103),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1961,Z6074,Z1961,Z1961⟩,⟨(R u117 Z2740 117),Z7176,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4384 u29 29) u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R (R Z5544 u29 29) u93 93),Z1079,Z1079⟩,⟨Z2219,(R (R Z6398 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7576,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z281,Z4565,Z281,Z281⟩,⟨Z1390,(R Z5710 u103 103),Z1390,Z1390⟩,⟨(R u78 Z2381 78),Z6674,(R u78 Z2381 78),(R u78 Z2381 78)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z5090 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1790,Z5822,Z1790,Z1790⟩,⟨Z2606,(R (R Z6958 u64 64) u128 128),Z2606,Z2606⟩,Z3645⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5331 u29 29) u90 90) u93 93),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2000,Z6142,Z2000,Z2000⟩,⟨(R u53 Z2757 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R (R Z4134 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4416 u29 29) u93 93) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1163,(R (R Z5563 u29 29) u93 93),Z1163,Z1163⟩,⟨Z2266,Z6458,Z2266,Z2266⟩,⟨(R u57 Z3002 57),(R (R Z7677 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4599,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1430,(R Z5733 u103 103),Z1430,Z1430⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6742,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3376⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1837 4),Z5853,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z7018,Z2663,Z2663⟩,Z3775⟩,⟨⟨Z882,(R Z5383 u90 90),Z882,Z882⟩,⟨Z2072,Z6206,Z2072,Z2072⟩,⟨(R u53 Z2817 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4196⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4496,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),(R (R Z5583 u29 29) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2285,Z6508,Z2285,Z2285⟩,⟨(R u121 Z3041 121),(R (R Z7807 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4648,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1638 96),Z5769,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 Z2461 47),Z6833,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3472⟩,⟨⟨(R u78 Z689 78),(R (R Z5176 u86 86) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1907 117),Z6010,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,(R (R Z7081 u64 64) u128 128),Z2699,Z2699⟩,Z3809⟩,⟨⟨Z958,(R (R Z5423 u29 29) u93 93),Z958,Z958⟩,⟨(R u121 Z2125 121),Z6270,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,(R (R Z7422 u64 64) u128 128),Z2882,Z2882⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5530 u29 29) u93 93) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2182,(R (R Z6348 u64 64) u128 128),Z2182,Z2182⟩,⟨(R u121 Z2935 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4540 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1372,Z5687,Z1372,Z1372⟩,⟨Z2353,Z6630,Z2353,Z2353⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨Z1746,Z5795,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6923,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3583⟩,⟨⟨(R u15 Z716 15),(R Z5275 u126 126),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨(R u117 Z2744 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4392 u29 29) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z5550 u29 29) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2235,Z6414,Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4570,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1394,(R Z5719 u103 103),Z1394,Z1394⟩,⟨(R u78 Z2389 78),Z6694,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3337⟩,⟨⟨(R u4 Z560 4),(R Z5094 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1815,(R Z5830 u126 126),Z1815,Z1815⟩,⟨Z2610,Z6969,Z2610,Z2610⟩,Z3677⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5337 u29 29) u90 90) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2036,Z6154,Z2036,Z2036⟩,⟨(R u53 Z2761 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4471 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R (R Z5567 u29 29) u93 93),Z1177,Z1177⟩,⟨Z2271,Z6470,Z2271,Z2271⟩,⟨(R u57 Z3012 57),Z7701,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4614 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1553,(R (R Z5741 u103 103) u126 126),Z1553,Z1553⟩,⟨(R u47 Z2415 47),(R (R Z6778 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3384⟩,⟨⟨(R u78 Z634 78),(R Z5135 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1853 68),Z5954,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R (R Z7030 u64 64) u128 128),Z2668,Z2668⟩,Z3783⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5398 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z2078 u103 103),Z6218,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2821 53),Z7368,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4506 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R Z5653 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2291,Z6518,Z2291,Z2291⟩,⟨(R Z3074 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4656,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5774,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2469,(R (R Z6868 u64 64) u128 128),Z2469,Z2469⟩,Z3501⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5224 u29 29) u93 93) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1924,(R (R Z6028 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2709,Z7122,Z2709,Z2709⟩,Z3829⟩,⟨⟨Z967,(R (R Z5430 u29 29) u93 93),Z967,Z967⟩,⟨Z2140,(R (R Z6290 u64 64) u128 128),Z2140,Z2140⟩,⟨Z2897,Z7440,Z2897,Z2897⟩,(R Z4275 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25117 ok25117)
