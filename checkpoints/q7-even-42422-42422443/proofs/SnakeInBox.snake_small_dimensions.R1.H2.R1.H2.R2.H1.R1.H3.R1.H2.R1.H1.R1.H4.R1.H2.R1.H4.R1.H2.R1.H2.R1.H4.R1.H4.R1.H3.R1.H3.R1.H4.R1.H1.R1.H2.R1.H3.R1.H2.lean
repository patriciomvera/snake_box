import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s19618 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105974) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 125357211287616) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1022435875957178438) (lf 14698520779) (lf 14698520779)) (lf 2056403)) (node (node (lf 13624270987) (lf 17046757502) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 1022399588180606988) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 7969840206738331500580) (lf 51132995510293) (lf 51132995510293)) (lf 8389566525)) (node (node (lf 84023517438318590189256710) (lf 105564659515436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 1044959918052671508) (lf 33539064504365) (lf 33539064504365)) (lf 69825364451359) (lf 3424565)) (node (node (lf 52229017165847) (lf 119858847760436) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115489988768) (lf 1022425978204897318) (lf 106115489988768) (lf 106115489988768)) (lf 1941731) (lf 3391859))) (node (node (node (lf 1597603) (lf 1035930177937129530) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 138552156323916) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1044959922616074328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16712114405)) (node (node (lf 81605370651179753903570950) (lf 94568603549726) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 1130524462145044492) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 8191246184813662093372) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443678942)) (node (node (lf 3825475609) (lf 138550008840236) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 1022435872735952918) (lf 16980091067) (lf 16980091067)) (lf 1144036915530023070) (lf 3260743)) (node (node (lf 122606218043535) (lf 1144027563506122806) (lf 122606218043535) (lf 122606218043535)) (node (lf 125907840311491) (lf 1022431476434206768) (lf 125907840311491) (lf 125907840311491)) (lf 7315693613) (lf 10604306462))) (node (node (node (lf 1237127) (lf 1144019867394883648) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1026940568519524436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 6936696425724523053070) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130791)) (node (node (lf 3288604689) (lf 8043645194133278556190) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 1022424877082640398) (lf 1515577) (lf 1515577)) (lf 136903762043081) (lf 3162383)) (node (node (lf 1794207) (lf 13825065006) (lf 1794207) (lf 1794207)) (node (lf 4362461215) (lf 1022424878290599968) (lf 4362461215) (lf 4362461215)) (lf 107598678076771388835266596) (lf 3424599)) (node (node (lf 12013838499) (lf 864793388674187322) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1130517868027969592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927727) (lf 9060139054))) (node (node (node (lf 1253521) (lf 1106004) (lf 1253521) (lf 1253521)) (node (lf 11215908654132681310224) (lf 9372081016405773746266) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1513254010118275088) (lf 7969822184643240591382) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1121531563521933528)) (node (node (lf 10134659219) (lf 1144008871808188460) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280857) (lf 1022407285298987028) (lf 136901614280857) (lf 136901614280857)) (lf 1810525) (lf 3211553)) (node (node (lf 1810581) (lf 102266661453876) (lf 1810581) (lf 1810581)) (node (lf 532529) (lf 1130506871569350692) (lf 532529) (lf 532529)) (lf 108807751456828358694338600) (lf 3424613)) (node (node (lf 88859811120682653817520134) (lf 138550948364346) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 1022439173821022268) (lf 14027399367) (lf 14027399367)) (lf 130857723297968) (lf 98964972421172)))) (node (node (node (node (lf 286739) (lf 126452897726518) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 9298185939426093072448) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1022439174492110918) (lf 13893197963) (lf 13893197963)) (lf 1728691)) (node (node (lf 9887652990688889487364) (lf 1135032459483644004) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834773) (lf 1022408384273760268) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721043) (lf 8117450189224807006246) (lf 52232775721043) (lf 52232775721043)) (lf 114852565098911132447113276)) (node (node (lf 7895918115861830975622) (lf 112161729380396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 1130493676490096662) (lf 68723839311925) (lf 68723839311925)) (lf 122610245099727) (lf 3227961)) (node (node (lf 2080563215) (lf 138550545711156) (lf 2080563215) (lf 2080563215)) (node (lf 13356277955) (lf 1022435873809694758) (lf 13356277955) (lf 13356277955)) (lf 1958115) (lf 3539315))) (node (node (node (lf 303109) (lf 1144016568994218042) (lf 303109) (lf 303109)) (node (lf 837764100167843978) (lf 9372081008709192351820) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8117504253868195217548) (lf 1044959922884509788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 7600770206283894702214) (lf 1144001175226794014) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002839869819446395028) (lf 1022398488803180558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 8191291225207982391364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8389599297)) (node (node (lf 10805780631) (lf 12080021550) (lf 10805780631) (lf 10805780631)) (node (lf 139101174472877) (lf 1130525562327777302) (lf 139101174472877) (lf 139101174472877)) (lf 827491) (lf 3457357)) (node (node (lf 1297054836638023696) (lf 1035945568885194806) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1026930679425286276) (lf 1130524464560963632) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941733) (lf 810742499986800684))) (node (node (node (lf 335889) (lf 112159246417996) (lf 335889) (lf 335889)) (node (lf 8707709974640019669132) (lf 17046683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 8191201123528620867598) (lf 122609439695047) (lf 122609439695047)) (lf 16577781975)) (node (node (lf 10805715087) (lf 112160789856286) (lf 10805715087) (lf 10805715087)) (node (lf 66524816023605) (lf 1022431474152505358) (lf 66524816023605) (lf 66524816023605)) (lf 136354006220952) (lf 3178773)) (node (node (lf 1794187) (lf 14630469678) (lf 1794187) (lf 1794187)) (node (lf 3959873567) (lf 1022431475360464928) (lf 3959873567) (lf 3959873567)) (lf 57731273252903) (lf 3211609)) (node (node (lf 55528894341157) (lf 9371810782835944980538) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 1022438074040942648) (lf 1646665) (lf 1646665)) (lf 1958119) (lf 112159112134702))) (node (node (node (lf 1646745) (lf 139646903238740) (lf 1646745) (lf 1646745)) (node (lf 11879686289) (lf 139653278580836) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 8117504223624242528278) (lf 14027432137) (lf 14027432137)) (lf 1121531562716496056)) (node (node (lf 1466515) (lf 810742496564248620) (lf 1466515) (lf 1466515)) (node (lf 1116998273120764072) (lf 1022420479438716948) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 68725718556749) (lf 3195173)) (node (node (lf 10805747853) (lf 105565196386356) (lf 10805747853) (lf 10805747853)) (node (lf 35738221944865) (lf 1130512369127571492) (lf 35738221944865) (lf 35738221944865)) (lf 136904835916005) (lf 3359079)) (node (node (lf 1035920284480454790) (lf 9372080998813587701818) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1130512371275055172) (lf 14564270277) (lf 14564270277)) (lf 129757943038128) (lf 12080685108)))) (node (node (node (node (lf 1204357) (lf 918836587491065914) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 963882476215369804) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1130522267685158992) (lf 1679437) (lf 1679437)) (lf 8121131061)) (node (node (lf 13758472331) (lf 1144040758115811430) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 1022424876948422668) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8191201142220318539824) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820)) (node (node (lf 1253401) (lf 963864884029325356) (lf 1253401) (lf 1253401)) (node (lf 106115557187757) (lf 1130500273559961622) (lf 106115557187757) (lf 106115557187757)) (lf 140202699612319) (lf 3522875)) (node (node (lf 10805829783) (lf 9372080995515052818484) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1130525563401519142) (lf 14161600707) (lf 14161600707)) (lf 1859787) (lf 3187075))) (node (node (node (lf 1351813) (lf 963875882433953856) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 138552290541646) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898083468) (lf 7969840193544191967244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121147479)) (node (node (lf 1187857) (lf 837756396002263070) (lf 1187857) (lf 1187857)) (node (lf 3825655847) (lf 1130491476929937422) (lf 3825655847) (lf 3825655847)) (node (lf 9076798002144061472918) (lf 8191345279398627213400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 14563877013) (lf 138546787041326) (lf 14563877013) (lf 14563877013)) (node (lf 16980091053) (lf 1022408385615937568) (lf 16980091053) (lf 16980091053)) (lf 1859779) (lf 3211601)) (node (node (lf 1297071879269580816) (lf 16643981366) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 56630687948871) (lf 846777891659677752) (lf 56630687948871) (lf 56630687948871)) (lf 16980484325) (lf 94567060373548))) (node (node (node (lf 1187975) (lf 1144026464598868044) (lf 1187975) (lf 1187975)) (node (lf 3288719375) (lf 126458199326806) (lf 3288719375) (lf 3288719375)) (node (lf 8781587041621250719886) (lf 8191201126827155750932) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8120901689)) (node (node (lf 14026940557) (lf 117658348077086) (lf 14026940557) (lf 14026940557)) (node (lf 94300641436780481776877592) (lf 1022438071222370318) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 1794139) (lf 3326229)) (node (node (lf 14698373279) (lf 16912449582) (lf 14698373279) (lf 14698373279)) (node (lf 8523309087) (lf 1022438072430329888) (lf 8523309087) (lf 8523309087)) (lf 128108608413863) (lf 3391835)) (node (node (lf 6641602578041397330052) (lf 9371873833230728282170) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1022424880169648188) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 117656804573230))) (node (node (node (lf 1006739467) (lf 15301910628) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7969822190140798730272) (lf 6107603027) (lf 6107603027)) (lf 1040507)) (node (node (lf 10182981059645284720644) (lf 9297969755648862617644) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9150449853405299277976) (lf 1022425976996937748) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16980353229) (lf 3309863)) (node (node (lf 14832377997) (lf 112162266251316) (lf 14832377997) (lf 14832377997)) (node (lf 4362543137) (lf 1022438072698765348) (lf 4362543137) (lf 4362543137)) (lf 136904835899561) (lf 3309929)) (node (node (lf 2751782949) (lf 9150503900445091135552) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1130522266879852612) (lf 15638143177) (lf 15638143177)) (lf 2007267) (lf 1135006071204577332)))) (node (node (node (node (lf 1335431) (lf 12483338298) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 1044959922079203408) (lf 51132727140421) (lf 51132727140421)) (lf 7852564565)) (node (node (lf 7527046280383705464964) (lf 1144052852877934716) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025196665124454420) (lf 1022431474018287628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 8191201146618365050936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1148555360443678942)) (node (node (lf 5972893719) (lf 119858310889516) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1022424877619511318) (lf 12685107381) (lf 12685107381)) (lf 140202699514015) (lf 3260741)) (node (node (lf 122606352326799) (lf 13690830902) (lf 122606352326799) (lf 122606352326799)) (node (lf 55531042086981) (lf 1130506872374657072) (lf 55531042086981) (lf 55531042086981)) (lf 1663147) (lf 3441021))) (node (node (node (lf 188423) (lf 1026926277083037760) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 1026938369496236116) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806791) (lf 5903633721598635327502) (lf 61028331806791) (lf 61028331806791)) (lf 7986798679)) (node (node (lf 5435957263) (lf 9297996769550045495326) (lf 5435957263) (lf 5435957263)) (node (lf 3691405335) (lf 1022413881966198798) (lf 3691405335) (lf 3691405335)) (lf 12691760790363645214744) (lf 3326217)) (node (node (lf 7969822190145161576596) (lf 1144016568389681198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362559519) (lf 1022418281220735008) (lf 4362559519) (lf 4362559519)) (lf 59930430971941) (lf 3424597)) (node (node (lf 12953329809) (lf 1117018059967332406) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768226848774) (lf 1130511270958104632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980484269) (lf 1026915282100977708))) (node (node (node (lf 1187973) (lf 119855693643860) (lf 1187973) (lf 1187973)) (node (lf 35737416605737) (lf 125358956118106) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 6936723451720333836310) (lf 1712209) (lf 1712209)) (lf 136905775325369)) (node (node (lf 1204243) (lf 136350046027806) (lf 1204243) (lf 1204243)) (node (lf 106115288703145) (lf 1044959917650018318) (lf 106115288703145) (lf 106115288703145)) (lf 12765696389844703002698) (lf 3277079)) (node (node (lf 1548449) (lf 98961684086836) (lf 1548449) (lf 1548449)) (node (lf 8523210783) (lf 1044959918857977888) (lf 8523210783) (lf 8523210783)) (lf 66527500755045) (lf 3539291)) (node (node (lf 8412526040113757855876) (lf 119859250413626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 1130517868296405052) (lf 5973352521) (lf 5973352521)) (lf 15906709713) (lf 126452897726510))) (node (node (node (lf 11476770955) (lf 16912539772) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 124809334710364) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 8191345248612301635616) (lf 14430134419) (lf 14430134419)) (lf 2089211)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1022435872601735188) (lf 1548349) (lf 1548349)) (lf 69825364451415) (lf 3211569)) (node (node (lf 990895282853150860) (lf 12080283700) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115557105825) (lf 1022418281623388198) (lf 106115557105825) (lf 106115557105825)) (lf 893003) (lf 3539307)) (node (node (lf 3288670245) (lf 12885590080) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 1130525565414785092) (lf 5167996939) (lf 5167996939)) (lf 2023651) (lf 113258757996598))))) (node (node (node (node (node (lf 155653) (lf 125353251864630) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 126456722931776) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1130522267014070342) (lf 13758980235) (lf 13758980235)) (lf 2056371)) (node (node (lf 1400971) (lf 1035953267547095140) (lf 1400971) (lf 1400971)) (node (lf 837768498751226002) (lf 1022405085738827788) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726248130400632900) (lf 8117450188125295378468) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389501021)) (node (node (lf 84023517546404981246148614) (lf 8412580083304722071596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 1022405086409916438) (lf 68723570860085) (lf 68723570860085)) (lf 69825364418639) (lf 3473717)) (node (node (lf 2214846479) (lf 9371927873127721943092) (lf 2214846479) (lf 2214846479)) (node (lf 106115221553312) (lf 1130512369261789222) (lf 106115221553312) (lf 106115221553312)) (lf 2056429) (lf 3424627))) (node (node (node (lf 7158066364012550996100) (lf 1135009369605242938) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 139651667968076) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 999920070199853148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712114357)) (node (node (lf 81605370723245044590043142) (lf 837756396002197534) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936804533563976614036) (lf 1022439170599796748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 8191291220809935880252) (lf 122610110881943) (lf 122610110881943)) (lf 8523849849)) (node (node (lf 5972959257) (lf 139649520484396) (lf 5972959257) (lf 5972959257)) (node (lf 12953559221) (lf 1022438071759241238) (lf 12953559221) (lf 12953559221)) (lf 1144036915261587614) (lf 3293511)) (node (node (lf 999887088878010510) (lf 688182) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 125907840344261) (lf 1022435874480783408) (lf 125907840344261) (lf 125907840344261)) (lf 8389501005) (lf 1035914784774340638))) (node (node (node (lf 1368199) (lf 1144019867529101376) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 15301640276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 8117288046444081840142) (lf 122609573945543) (lf 122609573945543)) (lf 16712130775)) (node (node (lf 5436088337) (lf 105563719991326) (lf 5436088337) (lf 5436088337)) (node (lf 35737953558581) (lf 1130511268139532302) (lf 35737953558581) (lf 35737953558581)) (lf 136903762043033) (lf 3211535)) (node (node (lf 1532051) (lf 1144027563506122798) (lf 1532051) (lf 1532051)) (node (lf 8523358255) (lf 1130511269347491872) (lf 8523358255) (lf 8523358255)) (lf 9003074085041039229124) (lf 3473751)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 972878681226281016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523735119) (lf 102263507337262))) (node (node (node (lf 1384593) (lf 125353251864660) (lf 1384593) (lf 1384593)) (node (lf 11215908654132547092496) (lf 126459138850916) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448525) (lf 8117396137233185439766) (lf 14027448525) (lf 14027448525)) (lf 1121531563521933496)) (node (node (lf 1220755) (lf 6862999537914772619308) (lf 1220755) (lf 1220755)) (node (lf 136902151184553) (lf 1022408384810631188) (lf 136902151184553) (lf 136902151184553)) (lf 51133398294605) (lf 3244321)) (node (node (lf 1548429) (lf 8412553066105004310580) (lf 1548429) (lf 1548429)) (node (lf 532513) (lf 1022424878559035428) (lf 532513) (lf 532513)) (lf 13282196222757367775272) (lf 3457381)) (node (node (lf 88859811120685952419553286) (lf 139650460008506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 1044959920737026108) (lf 14564270279) (lf 14564270279)) (lf 1071986469257216176) (lf 837768495797583924)))) (node (node (node (node (lf 548883) (lf 139646903238710) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 9371972915721065496640) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 1130525565549002822) (lf 14698504387) (lf 14698504387)) (lf 9224480056518695862450)) (node (node (lf 9887797105876965343236) (lf 1144039658604183652) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 1022413881831981068) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 8117540261217354580006) (lf 52232775721031) (lf 52232775721031)) (lf 1139548161054703836)) (node (node (lf 963853893275631750) (lf 9371864818334892130348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723839311917) (lf 1022408384944848918) (lf 68723839311917) (lf 68723839311917)) (lf 140202699612375) (lf 3277113)) (node (node (lf 52228882882575) (lf 139650057355316) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624713411) (lf 1130522264866586662) (lf 13624713411) (lf 13624713411)) (lf 2056431) (lf 3252619))) (node (node (node (lf 565253) (lf 927847085414924352) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 13825114190) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 1044959923018727518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543)) (node (node (lf 927820697673220230) (lf 6862999530218191224862) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 1022399588314824718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 8191345268403510935620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795)) (node (node (lf 12416393367) (lf 1144013269854748718) (lf 12416393367) (lf 12416393367)) (node (lf 16980123837) (lf 1044959918186889238) (lf 16980123837) (lf 16980123837)) (lf 843875) (lf 3490125)) (node (node (lf 1297071879269629976) (lf 14630469686) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1026932878448541828) (lf 1022439173015715888) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2072813) (lf 837764097751072812))) (node (node (node (lf 598033) (lf 13691297868) (lf 598033) (lf 598033)) (node (lf 8707709976289488437388) (lf 1135032458745249876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 8191345238716696985614) (lf 122609439662223) (lf 122609439662223)) (lf 2039929)) (node (node (lf 11879456911) (lf 9371864810638310735902) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 1130517865209397262) (lf 66524279119913) (lf 66524279119913)) (lf 1117012018962432152) (lf 3195157)) (node (node (lf 1794235) (lf 15301640238) (lf 1794235) (lf 1794235)) (node (lf 8523309111) (lf 1130517866417356832) (lf 8523309111) (lf 8523309111)) (lf 108203214782563847118798918) (lf 3227993)) (node (node (lf 88253503491431971867082756) (lf 112162668904506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 1130524465097834552) (lf 4899528773) (lf 4899528773)) (lf 2089199) (lf 113258757996590))) (node (node (node (lf 1646761) (lf 14362402902) (lf 1646761) (lf 1646761)) (node (lf 12953460905) (lf 138553901154406) (lf 12953460905) (lf 12953460905)) (node (lf 14027432081) (lf 8191345243114743496726) (lf 14027432081) (lf 14027432081)) (lf 1121530463204868280)) (node (node (lf 1220629) (lf 8043591158634331406380) (lf 1220629) (lf 1220629)) (node (lf 1116998273120764056) (lf 1130506870495608852) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 139103053766861) (lf 3260709)) (node (node (lf 12684894357) (lf 8412580087702768582708) (lf 12684894357) (lf 12684894357)) (node (lf 4362575921) (lf 1022431475628900388) (lf 4362575921) (lf 4362575921)) (lf 16712016103) (lf 3408231)) (node (node (lf 126455112851590) (lf 918839882737614912) (lf 126455112851590) (lf 126455112851590)) (node (lf 15638012101) (lf 1022431477776384068) (lf 15638012101) (lf 15638012101)) (lf 111830139851395718072385586) (lf 1026919680013271092)))) (node (node (node (node (lf 1335429) (lf 927843786880041018) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 13690896460) (lf 12416589993) (lf 12416589993)) (node (lf 51132458688581) (lf 1022438075651555408) (lf 51132458688581) (lf 51132458688581)) (lf 8389566565)) (node (node (lf 11611021453) (lf 1144040758250029158) (lf 11611021453) (lf 11611021453)) (node (lf 33538661720085) (lf 1130511268005314572) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 8191345257408394657840) (lf 52232641372183) (lf 52232641372183)) (lf 9335178535360133824700)) (node (node (lf 1677910037) (lf 11543412780) (lf 1677910037) (lf 1677910037)) (node (lf 12953559227) (lf 1130504671606538262) (lf 12953559227) (lf 12953559227)) (lf 140202699579599) (lf 3350935)) (node (node (lf 10805829775) (lf 12482723894) (lf 10805829775) (lf 10805829775)) (node (lf 8338874188302428700867) (lf 1044959919260631078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859755) (lf 3219847))) (node (node (node (lf 1613957) (lf 981890280943468608) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 139651802185806) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 8191237151226128269324) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 1140973581) (lf 10603642910) (lf 1140973581) (lf 1140973581)) (node (lf 3825655831) (lf 1022407284896333838) (lf 3825655831) (lf 3825655831)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 12416458905) (lf 139646432886830) (lf 12416458905) (lf 12416458905)) (node (lf 9298023808194401697964) (lf 1130494776672829472) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1859747) (lf 3244369)) (node (node (lf 12953329823) (lf 16912449590) (lf 12953329823) (lf 12953329823)) (node (lf 98530627489893313900199942) (lf 1022420481854636088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906676941) (lf 11543814188))) (node (node (node (lf 1253511) (lf 963883579015348302) (lf 1253511) (lf 1253511)) (node (lf 3154436111) (lf 138552827412566) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125297806) (lf 6936696430122569564182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66527500640313)) (node (node (lf 11879587985) (lf 119857371365406) (lf 11879587985) (lf 11879587985)) (node (lf 94300641405253634983526424) (lf 1130524462279262222) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 104576584825608357357961290) (lf 3162391)) (node (node (lf 981886983952547978) (lf 17046683694) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 3691372575) (lf 1130524463487221792) (lf 3691372575) (lf 3691372575)) (lf 9076870068535266394310) (lf 3440987)) (node (node (lf 8412490009117514285188) (lf 12482936890) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1130511271226540092) (lf 5436416069) (lf 5436416069)) (lf 17114718415) (lf 1089582))) (node (node (node (lf 2885787659) (lf 15301927012) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 139654889193596) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 8117396142730743578656) (lf 6107619411) (lf 6107619411)) (lf 1007707)) (node (node (lf 12147925139) (lf 9371756731943835041836) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 1130512368053829652) (lf 1531963) (lf 1531963)) (lf 138553297944780) (lf 3440941)) (node (node (lf 14832607393) (lf 9371864822732938641460) (lf 14832607393) (lf 14832607393)) (node (lf 4362477601) (lf 1130525563267301412) (lf 4362477601) (lf 4362477601)) (lf 16712016073) (lf 3359083)) (node (node (lf 3288670247) (lf 9371864829330008408128) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022438074846249028) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 1144013270325116980)))) (node (node (node (node (lf 1597575) (lf 12483354682) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 9371927886321861476428) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1022438076188426328) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533)) (node (node (lf 25840603766799) (lf 6641602572536254922782) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447603) (lf 1130517865075179532) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110882003) (lf 8117450199120411656248) (lf 122610110882003) (lf 122610110882003)) (lf 140204511772910)) (node (node (lf 2214797333) (lf 9371927868729675431980) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1022425977131155478) (lf 139100906021045) (lf 139100906021045)) (lf 1144036915530088654) (lf 3342661)) (node (node (lf 10671546511) (lf 1035940071326974006) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 1022424879364341808) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9224444023323630321834) (lf 3473789))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1035945568885194836) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 6936651389728249266190) (lf 44535523106831) (lf 44535523106831)) (lf 7986798647)) (node (node (lf 2214731789) (lf 9371783745845017919518) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1022418280012775438) (lf 30239992635415) (lf 30239992635415)) (lf 103972048106303450790821912) (lf 3195149)) (node (node (lf 1302675) (lf 12885426222) (lf 1302675) (lf 1302675)) (node (lf 8523358267) (lf 1130504672277626912) (lf 8523358267) (lf 8523358267)) (lf 57731139018789) (lf 3473749)) (node (node (lf 864779649745617040) (lf 1144039658134208566) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 118211393151171) (lf 1022425979412856888) (lf 118211393151171) (lf 118211393151171)) (lf 15906480301) (lf 1135001673158066220))) (node (node (node (lf 1253509) (lf 688133) (lf 1253509) (lf 1253509)) (node (lf 91880723694654925561987088) (lf 126458467762266) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396576851988690042896) (lf 8117315072439892623382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136905641238713)) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 1022399588717477908) (lf 106115288703129) (lf 106115288703129)) (lf 14967087323) (lf 3293463)) (node (node (lf 1810593) (lf 12080037940) (lf 1810593) (lf 1810593)) (node (lf 1581121) (lf 1022408385884373028) (lf 1581121) (lf 1581121)) (lf 57731273498697) (lf 3318163)) (node (node (lf 56628540203047) (lf 125356808634426) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 1022435875286089788) (lf 7047094345) (lf 7047094345)) (lf 15906513073) (lf 138547391594542))) (node (node (node (lf 13624254603) (lf 17046683653) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 1022395190134030348) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076869) (lf 6936723459416915230756) (lf 51133264076869) (lf 51133264076869)) (lf 2056411)) (node (node (lf 47830836387863) (lf 8412553061706957799468) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738222026805) (lf 1022438071625023508) (lf 35738222026805) (lf 35738222026805)) (lf 52232909938719) (lf 3260721)) (node (node (lf 1302559) (lf 1026919677798547508) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1022420480646676518) (lf 106115288670369) (lf 106115288670369)) (lf 614443) (lf 3285391)) (node (node (lf 3825541157) (lf 1116998268757901376) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1044959921273897028) (lf 6107553867) (lf 6107553867)) (lf 2023635) (lf 442373))))) (node (node (node (node (node (lf 155655) (lf 125353386082358) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 138551351017536) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022438074980466758) (lf 13893198019) (lf 13893198019)) (lf 1859795)) (node (node (lf 1155085) (lf 1035953267681312868) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1130491476795719692) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 6936804525309719674918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389500989)) (node (node (lf 118208171548823) (lf 8486367059599694495788) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860077) (lf 1130491477466808342) (lf 68723570860077) (lf 68723570860077)) (lf 69825364418591) (lf 3522869)) (node (node (lf 52229017165839) (lf 125356405981236) (lf 52229017165839) (lf 52229017165839)) (node (lf 869298094524989600) (lf 1022431475763118118) (lf 869298094524989600) (lf 869298094524989600)) (lf 1941707) (lf 3473779))) (node (node (node (lf 106501) (lf 1135009369739460666) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 9371981929517390020684) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1022439175968505948) (lf 121510062301381) (lf 121510062301381)) (lf 16980549861)) (node (node (lf 113810124972175) (lf 10603577374) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 1130525561656688652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 8191327249606954909756) (lf 119311441649815) (lf 119311441649815)) (lf 8523849793)) (node (node (lf 5973155865) (lf 9372080991117006307372) (lf 5973155865) (lf 5973155865)) (node (lf 139101174472885) (lf 1130524462816133142) (lf 139101174472885) (lf 139101174472885)) (lf 9371950412022486253726) (lf 3342663)) (node (node (lf 35736342749201) (lf 126450682986550) (lf 35736342749201) (lf 35736342749201)) (node (lf 918844288368394372) (lf 1130522265537675312) (lf 918844288368394372) (lf 918844288368394372)) (lf 8389500973) (lf 94566925844524))) (node (node (node (lf 1630343) (lf 927853682484691020) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 15435874388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 8191075022739054264334) (lf 114912858267791) (lf 114912858267791)) (lf 17114783975)) (node (node (lf 5436219409) (lf 9298023791147809767454) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 1022425976594284558) (lf 66524279136309) (lf 66524279136309)) (lf 136354006221000) (lf 3244303)) (node (node (lf 1794195) (lf 688174) (lf 1794195) (lf 1794195)) (node (lf 8523358239) (lf 1022425977802244128) (lf 8523358239) (lf 8523358239)) (lf 9003074085041039229092) (lf 3490135)) (node (node (lf 55528357437477) (lf 8412580091001303466042) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489772093574) (lf 1022435875017654328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735087) (lf 102263641554990))) (node (node (node (lf 1646737) (lf 126452763508820) (lf 1646737) (lf 1646737)) (node (lf 11879686313) (lf 136354743648356) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 8191201127926667378710) (lf 14027448521) (lf 14027448521)) (lf 1121531563521802424)) (node (node (lf 1237139) (lf 7084360466799689891884) (lf 1237139) (lf 1237139)) (node (lf 136902151184537) (lf 1022413882368851988) (lf 136902151184537) (lf 136902151184537)) (lf 68725718605909) (lf 3277089)) (node (node (lf 1810573) (lf 9297996781644673400884) (lf 1810573) (lf 1810573)) (node (lf 35738222010401) (lf 1130511269615927332) (lf 35738222010401) (lf 35738222010401)) (lf 13282196222757233557544) (lf 3506533)) (node (node (lf 92370185240710) (lf 9298185936127558189114) (lf 92370185240710) (lf 92370185240710)) (node (lf 15638012103) (lf 1130531062436134972) (lf 15638012103) (lf 15638012103)) (lf 130857723101360) (lf 864790093561856052)))) (node (node (node (node (lf 548899) (lf 139647037456438) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 9372081002112122585152) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1044959921408114758) (lf 14698504331) (lf 14698504331)) (lf 8121131109)) (node (node (lf 9887797121270128132100) (lf 1144039658738401380) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538930286629) (lf 1022418279878557708) (lf 33538930286629) (lf 33538930286629)) (node (lf 65427317923927) (lf 8191345251910836518950) (lf 65427317923927) (lf 65427317923927)) (lf 1139548161054703804)) (node (node (lf 963857191877664902) (lf 113261241024556) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810925) (lf 1130494776001740822) (lf 68723570810925) (lf 68723570810925)) (lf 122610245099679) (lf 3309881)) (node (node (lf 6375596055) (lf 9298185932829023305780) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1022438072832983078) (lf 14161584323) (lf 14161584323)) (lf 1958091) (lf 3375481))) (node (node (node (lf 1155205) (lf 105562042433600) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 117661569302606) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 7969732107153134878732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523817079)) (node (node (lf 927828394321764486) (lf 7084360459103108497438) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9002857885867424645268) (lf 1130485979371716622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 8191345269503022563398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3383707)) (node (node (lf 14563877015) (lf 102258474139694) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 1022407286104293408) (lf 12685058221) (lf 12685058221)) (lf 1876195) (lf 3457359)) (node (node (lf 1297071879269629968) (lf 15301640246) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026932878649892996) (lf 1130525564072607792) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941709) (lf 864785695515344940))) (node (node (node (lf 79791760605869320014184452) (lf 13691314252) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 8117288049742616723476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121032793)) (node (node (lf 14026940559) (lf 113260301500446) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119897) (lf 1022435872199081998) (lf 66524279119897) (lf 66524279119897)) (lf 1117012018962432152) (lf 3277077)) (node (node (lf 12550660243) (lf 15435874350) (lf 12550660243) (lf 12550660243)) (node (lf 3959808031) (lf 1022435873407041568) (lf 3959808031) (lf 3959808031)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 88255274414891845003001860) (lf 9371864826031473524794) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1130525564609478712) (lf 5436416071) (lf 5436416071)) (lf 1958095) (lf 8926167086))) (node (node (node (lf 7379454317793767374980) (lf 1144031962157006934) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12953460881) (lf 139653412798566) (lf 12953460881) (lf 12953460881)) (node (lf 941365585509941392) (lf 6936768493214165762080) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056315)) (node (node (lf 10182836929063844724740) (lf 98967589650476) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116994424494424216) (lf 1022424877485293588) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14832853197) (lf 3309861)) (node (node (lf 14832378005) (lf 9298023803242437673012) (lf 14832378005) (lf 14832378005)) (node (lf 4362575905) (lf 1130517866685792292) (lf 4362575905) (lf 4362575905)) (lf 16712016101) (lf 3457383)) (node (node (lf 126455045701766) (lf 8043699256020504772672) (lf 126455045701766) (lf 126455045701766)) (node (lf 14564335817) (lf 1130517868833275972) (lf 14564335817) (lf 14564335817)) (lf 2023669) (lf 1026919680147488820)))) (node (node (node (node (lf 1138823) (lf 102263507550266) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1144026463994544204) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1130524466708447312) (lf 42336231399437) (lf 42336231399437)) (lf 8389566549)) (node (node (lf 13758505101) (lf 1144052852743716988) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025198314593337380) (lf 1022425976460066828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 7231970454783723536440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 2214797335) (lf 1135001672419541036) (lf 2214797335) (lf 2214797335)) (node (lf 139101174472891) (lf 1022420479572934678) (lf 139101174472891) (lf 139101174472891)) (lf 122609976598687) (lf 3547567)) (node (node (lf 88521357582479) (lf 1144016568389681206) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1022418282294476848) (lf 1613893) (lf 1613893)) (lf 2056395) (lf 3375485))) (node (node (node (lf 1105927) (lf 12885991488) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8486529207877977800782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523139655) (lf 8191291194421656813580) (lf 44535523139655) (lf 44535523139655)) (lf 8523800679)) (node (node (lf 2214731791) (lf 1026907583170396190) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 1022408384407977998) (lf 31339772698647) (lf 31339772698647)) (lf 1777753) (lf 3260681)) (node (node (lf 14563942553) (lf 12482723886) (lf 14563942553) (lf 14563942553)) (node (lf 4362559543) (lf 1022413883174158368) (lf 4362559543) (lf 4362559543)) (lf 1876069) (lf 3260753)) (node (node (lf 106113677910169) (lf 17046683702) (lf 106113677910169) (lf 106113677910169)) (node (lf 98531217785703672605851654) (lf 1130506872911527992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676909) (lf 11543085063))) (node (node (node (lf 1384583) (lf 13825531982) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 8117288050842128351254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 113643491687329514818043960)) (node (node (lf 14027071633) (lf 125354929586206) (lf 14027071633) (lf 14027071633)) (node (lf 94300641436780481776779288) (lf 1022439170734014478) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 12765696389844770185298) (lf 3211543)) (node (node (lf 1319061) (lf 1144039658134208558) (lf 1319061) (lf 1319061)) (node (lf 8523276335) (lf 1022439171941974048) (lf 8523276335) (lf 8523276335)) (lf 9076870068535266394278) (lf 3473755)) (node (node (lf 8412526037914533249156) (lf 1135009369000935482) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1130512370738184252) (lf 5973286981) (lf 5973286981)) (lf 16040927441) (lf 1105966))) (node (node (node (lf 9597722763) (lf 15436144742) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 9150621013826612281444) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 8117414157129253093408) (lf 14698602707) (lf 14698602707)) (lf 1007675)) (node (node (lf 12147957909) (lf 11543167020) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281258) (lf 1022431474555158548) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1826911) (lf 3457325)) (node (node (lf 12684796045) (lf 113261777895476) (lf 12684796045) (lf 12684796045)) (node (lf 106115557171377) (lf 1044959919126413348) (lf 106115557171377) (lf 106115557171377)) (lf 16712016041) (lf 3441003)) (node (node (lf 3825541159) (lf 113262583201856) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1130524465903140932) (lf 5302231115) (lf 5302231115)) (lf 2007219) (lf 102263507337270)))) (node (node (node (node (lf 1597579) (lf 1026922978548154426) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 125358016593996) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 1130524467245318232) (lf 51132727140365) (lf 51132727140365)) (lf 7852433461)) (node (node (lf 43433863667727) (lf 6862963501421172195358) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 1022435872064864268) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748167) (lf 8191345261806441168952) (lf 119311441748167) (lf 119311441748167)) (lf 140204511772894)) (node (node (lf 3825410069) (lf 125355869110316) (lf 3825410069) (lf 3825410069)) (node (lf 12685107373) (lf 1022431474689376278) (lf 12685107373) (lf 12685107373)) (lf 1004422578034032798) (lf 3162439)) (node (node (lf 14966579351) (lf 1144026463994478646) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1022425978875985968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389501029) (lf 3506557))) (node (node (node (lf 581639) (lf 1035933476472012864) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 1144031961552699476) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 8117243010447808053262) (lf 52232238784527) (lf 52232238784527)) (lf 7986667575)) (node (node (lf 3288473613) (lf 7527136360068471586846) (lf 3288473613) (lf 3288473613)) (node (lf 3691307031) (lf 1130504671069667342) (lf 3691307031) (lf 3691307031)) (lf 12691900403601495359512) (lf 3293453)) (node (node (lf 1302667) (lf 1144019866924613678) (lf 1302667) (lf 1302667)) (node (lf 4362526767) (lf 1022420480244023328) (lf 4362526767) (lf 4362526767)) (lf 107598678076773038304280644) (lf 3359063)) (node (node (lf 2617548835) (lf 1117019159478976566) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 1130512370469748792) (lf 127008023109831) (lf 127008023109831)) (lf 8523735143) (lf 1144008872278605868))) (node (node (node (lf 1384581) (lf 1089620) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 138553095848026) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010252525584) (lf 6936768487716607623190) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 136905641107641)) (node (node (lf 3422724115) (lf 139648580960286) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184565) (lf 1022405086275698708) (lf 136902151184565) (lf 136902151184565)) (lf 14967070931) (lf 3326231)) (node (node (lf 1220749) (lf 1144013269854765108) (lf 1220749) (lf 1220749)) (node (lf 532541) (lf 1022418281489170468) (lf 532541) (lf 532541)) (lf 66527500738633) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 1130522266342981692) (lf 7047159881) (lf 7047159881)) (lf 15638077617) (lf 139646903238702))) (node (node (node (lf 1171595) (lf 17046741118) (lf 1171595) (lf 1171595)) (node (lf 12148170899) (lf 1130481581190922252) (lf 12148170899) (lf 12148170899)) (node (lf 51133264076821) (lf 6936768495413189017636) (lf 51133264076821) (lf 51133264076821)) (lf 2056379)) (node (node (lf 47832447049751) (lf 9297996777246626889772) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738222026797) (lf 1022439171136667668) (lf 35738222026797) (lf 35738222026797)) (lf 69825364451407) (lf 3309873)) (node (node (lf 18144022421519) (lf 117659824472116) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115490054320) (lf 1130506871703568422) (lf 106115490054320) (lf 106115490054320)) (lf 109412288176133264657432618) (lf 3482023)) (node (node (lf 7046766629) (lf 117660629778496) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1022431477910601798) (lf 13893214411) (lf 13893214411)) (lf 2023603) (lf 1089590))))) (node (node (node (node (node (lf 155659) (lf 126452763508790) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 139650862661696) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 1130524466037358662) (lf 14698537163) (lf 14698537163)) (lf 1859763)) (node (node (lf 42334217707533) (lf 1135032459349426276) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834789) (lf 1022407284762116108) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 8117396146029278461990) (lf 1761367) (lf 1761367)) (lf 8389369917)) (node (node (lf 711652314142883974) (lf 9298023798844391161900) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738221977645) (lf 1022407285433204758) (lf 35738221977645) (lf 35738221977645)) (lf 69825364353055) (lf 3211577)) (node (node (lf 6375612447) (lf 126455917625396) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1130517866820010022) (lf 4765294659) (lf 4765294659)) (lf 1941675) (lf 3506547))) (node (node (node (lf 172037) (lf 1144016568860000314) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 9372062994310682837068) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1130525567025397852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549813)) (node (node (lf 711647915559436422) (lf 1134993975837835294) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759956) (lf 1044959917515800588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8191345264005464424508) (lf 122609976533143) (lf 122609976533143)) (lf 8523817025)) (node (node (lf 10268893333) (lf 837768490630152238) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 1022439171270885398) (lf 12953559213) (lf 12953559213)) (lf 1859683) (lf 3375437)) (node (node (lf 10625612834976808763408) (lf 14362001462) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412634141899923931268) (lf 1022438073504071728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315497005) (lf 810742499852582956))) (node (node (node (lf 204817) (lf 112159112200268) (lf 204817) (lf 204817)) (node (lf 8707709976289488486540) (lf 16912449620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 6936768483318561112078) (lf 122609573945487) (lf 122609573945487)) (lf 17114783959)) (node (node (lf 9731956877) (lf 9371810767442782191646) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 1130512367651176462) (lf 66524816023607) (lf 66524816023607)) (lf 119311374549144) (lf 3293455)) (node (node (lf 1532043) (lf 14362001454) (lf 1532043) (lf 1532043)) (node (lf 3959873583) (lf 1130512368859136032) (lf 3959873583) (lf 3959873583)) (lf 9003074083391570215076) (lf 3178841)) (node (node (lf 55528894308389) (lf 9298023806540972556346) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 972878682836893752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 105562176487470))) (node (node (node (lf 1384601) (lf 136348368306260) (lf 1384601) (lf 1384601)) (node (lf 12953460909) (lf 138553766936676) (lf 12953460909) (lf 12953460909)) (node (lf 14027448465) (lf 8117450180428713984022) (lf 14027448465) (lf 14027448465)) (lf 9187586568371679461560)) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 864792845361676440) (lf 1022418280415428628) (lf 864792845361676440) (lf 864792845361676440)) (lf 68725718605901) (lf 3178789)) (node (node (lf 1810621) (lf 9371783757939645825076) (lf 1810621) (lf 1810621)) (node (lf 4362575929) (lf 1022425978070679588) (lf 4362575929) (lf 4362575929)) (lf 15638257893) (lf 3539301)) (node (node (lf 1035920284480454790) (lf 9371972912422530613306) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399365) (lf 1022425980218163268) (lf 14027399365) (lf 14027399365)) (lf 130857454665904) (lf 98964972666932)))) (node (node (node (node (lf 1138821) (lf 864793392096739386) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 9371873843126332932172) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 1022435876628267088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121131093)) (node (node (lf 9887797121270329483268) (lf 1135033558995271782) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286613) (lf 1022420478901846028) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 7969840213335401267248) (lf 52232775720983) (lf 52232775720983)) (lf 1139548161054572732)) (node (node (lf 963857191810515078) (lf 9371873825534146887724) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115557187765) (lf 1022413882503069718) (lf 106115557187765) (lf 106115557187765)) (lf 140202699612367) (lf 3359035)) (node (node (lf 6375596047) (lf 9371972909123995729972) (lf 6375596047) (lf 6375596047)) (node (lf 13624729795) (lf 1130524463889874982) (lf 13624729795) (lf 13624729795)) (lf 1958059) (lf 3449251))) (node (node (node (lf 1220741) (lf 105562176651328) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 119860592590926) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 7969786150348663422988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495)) (node (node (lf 927828394254614662) (lf 98966650126366) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825655859) (lf 1022405085873045518) (lf 3825655859) (lf 3825655859)) (node (lf 9076770979996205891734) (lf 8191345275000580702288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 12416393365) (lf 442414) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 1130493677161185312) (lf 16980091061) (lf 16980091061)) (lf 1892579) (lf 3178833)) (node (node (lf 10625612834976808763408) (lf 15435874358) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1630279) (lf 1044959919931719728) (lf 1630279) (lf 1630279)) (lf 1941677) (lf 94566926155820))) (node (node (node (lf 1106053) (lf 1144026464464650316) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 125358687682646) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 8117396136133673811988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121032761)) (node (node (lf 11879456909) (lf 10603888670) (lf 11879456909) (lf 11879456909)) (node (lf 94298575369917379513745432) (lf 1130522263255973902) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 136354006106264) (lf 3293461)) (node (node (lf 12550660235) (lf 16643981358) (lf 12550660235) (lf 12550660235)) (node (lf 8523309103) (lf 1130522264463933472) (lf 8523309103) (lf 8523309103)) (lf 108203214782563297027211302) (lf 3359067)) (node (node (lf 125906229502117) (lf 113262180548666) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 1044959920468590648) (lf 5973286983) (lf 5973286983)) (lf 17114718439) (lf 9060384814))) (node (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 864788446778294416) (lf 138555109113976) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5839167571) (lf 7231952427191074488352) (lf 5839167571) (lf 5839167571)) (lf 1024123)) (node (node (lf 10182981044251920580612) (lf 8412526040109193527340) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120665752) (lf 1130511268542185492) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16980353243) (lf 3211559)) (node (node (lf 12684894349) (lf 9371810779537410097204) (lf 12684894349) (lf 12684894349)) (node (lf 4362543153) (lf 1022435873675477028) (lf 4362543153) (lf 4362543153)) (lf 15638241481) (lf 3211625)) (node (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022435875822960708) (lf 15638077641) (lf 15638077641)) (lf 2056437) (lf 1035926879268028468)))) (node (node (node (node (lf 1204359) (lf 963872583899070522) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 9371909871923351961676) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688525) (lf 1130525566220091472) (lf 51132458688525) (lf 51132458688525)) (lf 8389566517)) (node (node (lf 13758734477) (lf 1144052852273938439) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 1130512367516958732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 8117414170323392626744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040479)) (node (node (lf 3825410071) (lf 117659287601196) (lf 3825410071) (lf 3825410071)) (node (lf 103916399665325) (lf 1130506870629826582) (lf 103916399665325) (lf 103916399665325)) (lf 140202699579551) (lf 3195205)) (node (node (lf 122606352326807) (lf 12885426230) (lf 122606352326807) (lf 122606352326807)) (node (lf 55531042054213) (lf 1130504673351368752) (lf 55531042054213) (lf 55531042054213)) (lf 2056363) (lf 3416479))) (node (node (node (lf 122887) (lf 12886007872) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 14362001492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 8191345237617185357836) (lf 52232238784583) (lf 52232238784583)) (lf 8523800663)) (node (node (lf 3288473615) (lf 102265185058846) (lf 3288473615) (lf 3288473615)) (node (lf 3691405351) (lf 1130494775464869902) (lf 3691405351) (lf 3691405351)) (lf 66526426882133) (lf 3293449)) (node (node (lf 14564139161) (lf 1135009369000722478) (lf 14564139161) (lf 14564139161)) (node (lf 4362559535) (lf 828750299010629664) (lf 4362559535) (lf 4362559535)) (lf 59930430971973) (lf 3375445)) (node (node (lf 12953329817) (lf 1035953265466703926) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 1022424879901212728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980484301) (lf 11543830572))) (node (node (node (lf 1646727) (lf 1144027564110495822) (lf 1646727) (lf 1646727)) (node (lf 35737416622125) (lf 8486529212276024311894) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092016033906830) (lf 8191075027137100775446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775456441)) (node (node (lf 14027202705) (lf 126454441230366) (lf 14027202705) (lf 14027202705)) (node (lf 94300641436780481642561560) (lf 1130525561790906382) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 12765696388745191374922) (lf 3227927)) (node (node (lf 1319053) (lf 1144052852273938478) (lf 1319053) (lf 1319053)) (node (lf 8523276319) (lf 1130525562998865952) (lf 8523276319) (lf 8523276319)) (lf 1908841) (lf 3490139)) (node (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1022431477239513148) (lf 7047028805) (lf 7047028805)) (lf 16040730801) (lf 125353386082350))) (node (node (node (lf 1155211) (lf 16912523388) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 124807724097604) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 8191201133424225517600) (lf 14430134467) (lf 14430134467)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 7084387488397454164012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126003273486450858) (lf 1130517865612050452) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 52232909938767) (lf 3522861)) (node (node (lf 14832607373) (lf 9371873829932193398836) (lf 14832607373) (lf 14832607373)) (node (lf 106115557171361) (lf 1022413883576811558) (lf 106115557171361) (lf 106115557171361)) (lf 9150634525732254580904) (lf 3457387)) (node (node (lf 7046766631) (lf 981890277923520576) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022439174357893188) (lf 6107537483) (lf 6107537483)) (lf 2056439) (lf 102263641554998)))) (node (node (node (node (lf 1597587) (lf 1026922978682372154) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 126457528238156) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 1022439175700070488) (lf 51132458639373) (lf 51132458639373)) (lf 16980582645)) (node (node (lf 81604190059559036492267526) (lf 7084324430306089467934) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916265447589) (lf 1022438071088152588) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 8117450201319434911804) (lf 122610110881991) (lf 122610110881991)) (lf 140204511707358)) (node (node (lf 5972893717) (lf 126455380754476) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 1130517865746268182) (lf 139100906021037) (lf 139100906021037)) (lf 1144036915530088606) (lf 3211591)) (node (node (lf 14966579343) (lf 13825065014) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943860034904068) (lf 1130512369932877872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7315693645) (lf 3383707))) (node (node (node (lf 1171591) (lf 1135012668274344000) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 14630469716) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 8191029986742780477454) (lf 52232104501263) (lf 52232104501263)) (lf 17114800375)) (node (node (lf 5435957261) (lf 864777995511398430) (lf 5435957261) (lf 5435957261)) (node (lf 65424633159703) (lf 1130506870092955662) (lf 65424633159703) (lf 65424633159703)) (lf 12691900403601361141784) (lf 3326221)) (node (node (lf 1532063) (lf 13690830894) (lf 1532063) (lf 1532063)) (node (lf 4362526751) (lf 1130506871300915232) (lf 4362526751) (lf 4362526751)) (lf 107598678076773038304280612) (lf 3408215)) (node (node (lf 11208532131) (lf 1144052852273938486) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022431476971077688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449927759) (lf 98964972404782))) (node (node (node (lf 1646725) (lf 688135) (lf 1646725) (lf 1646725)) (node (lf 11215908654132681342992) (lf 139652607492186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513254010252492816) (lf 6936804516513626652694) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 136904835801273)) (node (node (lf 5570207763) (lf 837764092583591980) (lf 5570207763) (lf 5570207763)) (node (lf 136901614280873) (lf 1130491477332590612) (lf 136901614280873) (lf 136901614280873)) (lf 9224371956933029675210) (lf 3178785)) (node (node (lf 1548437) (lf 7084387492795500675124) (lf 1548437) (lf 1548437)) (node (lf 532537) (lf 1022420480512458788) (lf 532537) (lf 532537)) (lf 66527500738601) (lf 3375461)) (node (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1022438074309378108) (lf 13490512069) (lf 13490512069)) (lf 130857723298000) (lf 139647037456430))) (node (node (node (lf 11476787339) (lf 17046683655) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 1022398488668962828) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 7969786163542802956324) (lf 48933972254741) (lf 48933972254741)) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 9371783753541599313964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 68723839311931) (lf 1130525562193559572) (lf 68723839311931) (lf 68723839311931)) (lf 52232909873183) (lf 3375413)) (node (node (lf 2214846487) (lf 9150548929844295155764) (lf 2214846487) (lf 2214846487)) (node (lf 106115490054304) (lf 1022424878693253158) (lf 106115490054304) (lf 106115490054304)) (lf 1958125) (lf 3359091)) (node (node (lf 3825606697) (lf 119859653066816) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 1130517868967493702) (lf 13758980291) (lf 13758980291)) (lf 2056419) (lf 442375))))))
set_option maxRecDepth 524288 in
private def p19618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17aa41fc78b0e9520ee3c886c0904b1d2c3c586e2903f2d5c1b98bac903b0cec1a189368f8719e43e18a72900b18e424a8ced0a951cc639887f58f261aea3f8cbcb06e22d4a3e3c0cb00d91f0e33e87bb93c20d3c4a847b9826a1ede069806c86cf073c3f685f70b1617bc2f085df0cc634ec10980d706ce21dc43c806c86cf17bc2fb86630cf20d9c3dd82dd06ea099c3db87b88f7720d4352887c8f7300c40198be516c214ec5e947b78cfa1edc3dc87c306aa1fd23dcc30506061e9a3dbc6790cfa1ef4182882686cf035c2f785f70cc6084c69d86790bfe162c33e806d19aa01142aa87bb06ce0dd413387c70f6e1ee23f2c80d10520d1c3ef47b78cfa206c18287b68f8f2084449834b10111eee33c87ad8d4a22021b3c21300da0a7e33c88430cfa203c1a787c6839f1fb42ff85f70b1619f42f7829f1a720d9c2b685e10bbe150c33185450426035c019806d19aa006402285550fe21eec402880f107a1ee418283030f5a073c3f248058b1617fc2fb8555008a19e433e88050f721a94449480586160c2417f87ab039e1f8a3ddc58b0bfe17dc2aa80450cfa223c412883f0f761ee23f8c21305ba099c0e847bb85fa0bec3dd81cf0fe11ee65f28b7d0a922f521b3c7ed0b160d9c3dc82130aea17823f6c5f70b1617bc2b985df0faf0fb433047b99a721ee444387b906ce34e414f85970b1619f42f285e10ad6197c53387d70fda0344123880505ba207447d8962903b0c0c4774805938a0c1448147ed8fda20e441d806c8fdb0b743f68cc1103a0c0c3f547ed903e0c0c3f647d78cf2282c4448cc916fa25ac442880503b61f5a4b5cbdd1982336c0198aeb17a611fc43148898cf2282c06a83808f73299c1ad89ba86cf34e414f86790bee17bc33185750ae60d9c5da87b906de0dc45cc8d31167d1ee669c85ef0bee198c2ba85730f72221e4b5888711121d64504496b8cf234d450547b9853e34e42f785f70cc615d42b9858b0bca34dc4438889141225ac0364367853e34e42f785f70cc615d42b98367131a1ee41818a6686cf19e41b5836d06ce2e5c59d8d3181a622343528887111201b24c6c58b0cfa271440f881d1a62263403647b98c06165c2c585ef11de0a9c01787b9111228240368759131b17944b5c0d507091ee60178597060a1ee441d890300da09a404947b9805e25ac3dc806d0eb206e41c2496b8b2e099c1c28169048d23be3f6898d0fd625ac182806d0eb223bc049c093048d34e669d856d1a7134ee2fb85ef0cc204dc3314d39853e19e42c58d390bca299c69d82e5141534ee33c85f70bde19940988d3b04ce282a69dc6030bde0a9c4c2805b00ce19f40ec8d3b060623ee18688fa9a77180c2f782a7176a2bac5b08291130934e6533867914d21a9469c82e5140134e62fb85ef0cc619942ee8135070a280269bc5ef0bee198c2b985750cf217745058d3301aa0e0a69ac26d1a6721c4439806c9a63207c40e8758853f0a7c698867914d134c633e89db1a4f0d2c4d64a0b9a4e29a24ddc6790cfa349c50589e7066a26ea697c4bf0d6b013435a874c9a5734ac3594d2d87b2048c25f84610e9634ae3c587329a5309a4036488d911622340364d278d4a280214fc5ff0bee162c33e85ef0ada0a7c2f086630a8a0dd411c83329a4b0e241e14d23826e01b214fc5ff0bee188c2b68663053e15123acc26d04d601b2203c67b0ba6101c35085fb09bd1c4638887150eb1173e33c86450b9e1a6a690c0d30375340e681869a8e831e3c3a04d1f81ae01b23b6c77d0ed934761de85529a2f19f468b4d1b819602a268cc3b10a95345e17b85f50d1934562d5868c9a27084c1784d1188c61142687c3fd084d32e633e868f0d2217d465c4d0d8dca342e35a804c9a131e2c384470d8eb61c32683c473092d15462a885769a0b16b42ef4d038bfa0bda3bbc7770af91a662e586989a03088c18e8097048d1d3e3cf874e99ff0c8433e85b709e21a4267ec5cb0d3d1326072810e898b131403484c88963029413744ab896217ec25544098b9a166a202c409080a008a2a7c52b0a9d33c61fe8cf08ee7191c34c41e78a5e14cc0f346ad8d5a1dcc2be47578d1215f43ca879f0ee51aae355875699f7025c1244cf98f2e1d42201c40307fe008a67bc5310a66008a67ac79b0e531df43944cf3829a053c0114cf18b76335a677c47109c6134a2dac52d0b6a335a676c76d0efa1d0a675c57d0eaa1df43bb4ce98e9e1e7c3ca4ce781c203da385c04303c90b5616a804d0e161ad63bd86b499cb0e241e042ad806208140df81d485470a8c2fa82ac99c7010c10381e499c31b2c66fc7930dc1337613c82f68943126c250860a99b700bc097806c99b308442bb438f871e11241e283c308860e24213444987be0f84213438f88920e3a66bc67d0446166a66ac043041201b2669c4010b35334602283e500d9333e17782e70c460aaa666c16902de0aaa374c7930dd133260218cc89997081402181bf03d133260f4801300d9331e021820703d51c763c8871c998b088c0b28248998719dc2d886250d19330617182e500d932fe1f7806c997b01842634cbb8c861304254470f8f3e1c3a175c5290c3616841754cb98b0e0bda65bc52d0a8532d616e82a68a1319ec23a8509080e137a175c1c90a810ba6175806705d132ce339847109ca134a1c7c38f078d) (ReplayFast.packedGroup 6 0x14940368cdb02f606840888adf160a036c24884bd02021d1c3a5c7910da51aee2fb85ef0cca118421b843b086619ec33c86bb0196146c56b46bb8bee17bc33286790cfa2ea2230c769007a192c6088b4b079e048c230806d19b604ac57b8b1f092212f43a387910da605fc505446182460f3c21985350cf619e405880cf01962a6c565802500e210fc60b852502f606a437086e30f261e2c35d874b011612fc2088399075a2fb221cc7ed06ce15d42c581eb0bca073c3e180190bee17bc294859d0a9610d433287690c02192c24384af025601b405880cf019610e46088b4b079e048c25e874b0f161b8c0f587ed06ce15d42c585e5039e1f0c00c876916960d8c0d844398a6a0f3421d8acf156229f409184bd0e961e2c39984610822106c1d68ac2886b15ac2ba867b0cf219b433e865f0f721f14261806d0162033c06587ab0f9e10ec21c8435086e2ac41b889c3171e24ec4ff8cb3043e33aa3e7c4330cf619e45a58a9b15960dc4090802500e210fc47d8c17182a1484279817b0822221a3e2c4330cf2282435289fd0762280a2a5c1cf06ce1f0c0f580190b1617942b585750aae14a43f6867b0cf21f1432f87b9177a2d1c1b88a03140e27fc5c785bf0c6a13f41fd8cb30a961db43aa47c583d62ffc0e783670f8600642c585e50aea14d43f686010bee17bc325866518060f643b48b470186048c3e28487095e12f4095874b00da1e2c0678733152e118420d8411075a2fa23e2c4330f6f19ec33c89628ed304cc3db429f872a19e42ca84e1083211ec21389eb0d4a285200cc58b0bca184c2ce856b0aae14a433c866d0c0217dc2ca8041007e0114228801905f20a7c32f8375095e1f143e785bf0fa20ec45ff8c030c7234643b4879f0ebe1e5429e8689072a138420c847b084e21223c0c7970f0217aa3e8c86d0d4a20c23e2c6790f8a215a14fc0430082200414f8b1305622c323e2c6a510550a7e2ca803f0b16011422886790cfa0a7c42b834b10250a7e14f8043007e1eac15a8b8708762ada3d5cbc108762af214fc04500862ef415a8b828033165401f858b008a114402180410aea14d43e2801917b22ed455f8b7d17aa2c5c15a843b0ff1006600c86030cfa17bc14f826703a60a943d5429f853e19e433e87e28f8b19e433e865f0f8a1f4414f87e390521a94407429f85fe0a7a3e8c601008201142fb84af0b2a00fc2c5845117b22f7455f8bd5162e10ec24888528f8b180402080450bee12bc16e82670fa21f144728bdd17aa124458b47c58cf219f441487f706aa1f120f5c1cf0f860d9c3f68ad303d51eae47287ab061a1f8a472c303060a1ea23e5c42511ee0c0c4724425860a0c344af41eb8bee17bc0f586650bba15ac2ba85350cf62ab421282e51982335401f801b07521f2c23187d509e62a9457f44258cf210943d6829e884b17dc2f786650a6a01b466d813302562b7c5a78ac707520eb42128b5308fa0e245828b4f0c0217dc2578b47092228da563cadf169e2d0c23f8679171d2ab62fb85ef03d619942b58bac904303040d84817805611fc3f880ef0e921f663c986ca8f9f224c352883c8f9719f416e82e51982334466a801701ee1f2c4108809068e1f623e5c601008217dc25787d1007e1f3c5d28acf1716300c12783b10f951f3e01f8817173e2b1c5f48af3170611fc12787ce902f00fc020849107622c445568b0d049e1f2a3e8c6790cfa21b440b834f0fa12eb633c86010bee19f45d480410086011443a84af0faa20040ed8b8b161a2e0c248886a975333045ccc363172f281c5c8c9c30696265a5c7ca490d4a27e2569c7ed039e0d9c3e181eb0bba14d433d86790cfa192c05880d508ce11ac1d684f3154a30745fa8ba916a60dcc569839914462cfe4e58b2586962662569c1230cf619e43f88a3f145629243a584fd0f162ca4371852102f606ba550ca5f09ce288a4b1c51b1376302a479c30311f1207e479830311fd1fc61ea84be8d8f1b8c0d841eb8bba15ac2ba85350cf6192c32f896300a202c406880d5019a119c235881f075a13cc5928b29154a1fc45d48bcb15a62d4c55081ff006e061403886c703d62bfa592c4a3164a127c5528c06964b2a9401e87f117ea2c945d48bcb00560f2c08b81ff05aa07ac59f4b29984e2a965b08be4903f02c4028867b0cf2146c1e289bb154a207c5e68bad18162d5c56b807103fe00f45c78b2902fa2e44363c261013e1bf43ad86c6971f01445c78b91849e07ac5c84b8f83fe02c4030805104c21bf43ad86c7013e05ec08649638cbe17742b5857512c52bfe5d48ad3049e2e3a4b1c67b12c613cc29a83ad15fe01b40968b99172e2f9633d8bd3947e13a450c4b9996c22e5e5fa81eb167e26641cc89a296c3139c2728a12967f2e3c59282b517952bfe33c867d15fd258e33c867d08c6258c57fc7d511022bae1a7881a9417036c08049638cf619e4325806d0222130c09a812d0262146c1e289bb103e0e0c4b14a09946629541d88a6c937719e44dd89c5938a28cc27b8a54938b13e427e8a2c937719ec33c898d94be28bc2818a4c92d7281c4ff84f913f9258e33d8bcd175a2d5c5948aff181607fc0608039004e23ec613842517f20f2c15982d491f727fc27289f891df297451084e3148d223e0968106911329cc52e84f914a5221e04581a719be1aea3c1c78f0f06)) (q (ReplayFast.packedGroup 6 0x1a820e9c03103a5137e33d84de8d1f19dc34740ab807e02aa057c03f015d0426020810882170104085410f8082043a086c041021902b601f80ac814f00fc05340a9807e02a204cc02d013103de01780f6820f010408345458a5a15122a9c52f0aa5074601881d083b300c40ec41d5806207520ebc03103ad0e9e01983a6874b00cc1d243ab80660eaa1d4c03307510eb601983ac85ef19f417b45478a5a151a349c6770d251a4633b86908d1b19dc346468b8cee1a2a383c66f0e0d00762d4801c83cf010c0f34763814e01fc040c0810b350e461e185310722182a3abc593044e0894305847988ee11e40114747823e205a399c17900ee0262397c5f10bf21982396c5a1039208d2384ca5d0a02236a383c6730ce22982335c6430b9a14bc2b58d1c8cd319a42f6866a87270f8c1f483928e0704b409586648deb1984331813705cd1bce2e683fd08a51aee2e684630bc915362e684670bc910de2e6857308ca177a0f2c52b0b8218ec0f2401390ee006435d80130d32153421b87d28a9b006443b86bb00261f4c00c869910320d3c4054437868e0d5441341e583b61532027c2670495004e009862304f210da009c04f00ba004c0f281cf006200b43798033003a1a643fe86f50e060c343df83550fe51bd6027805d0026079438186f506aa1f4a37ac0310fba1fcc445889103921bd2381c7a506aa1ef214cc6130b3a14a4337875f0dfe1e542a0829909021a2237ac1db062631ea0e7c52f039d1bce133822304891b4e38186cb8efa1bd2360c3fb19651aee43b866d00321a644058841067a1f7234cc63f03d5073e2b58641039d19b635288348bef15ac2e485e08bdf1df43964597893a182a21bc02f006210da292c1c90a49165613a82948b170a0c3054543805e00c42a145558ec61df4381454385ba0c8c15145258c3614a42d0825704360c1c29f8461846a1d843c786f288bb163c2f2443983e22e4a1b3c4630bbd07ae2e5869a839f17242aa40a38a2e1a6200ec52d0c4215b42a14019803221dc00e80190d4a19e443e401d803200b4018803306ce155c0e785970b2a00742ee8245014610bc27081eb10ed10de16e82a883d71ecc2ce802f0062180c2f7843705520b7441a40a38ad6212c43b859f0aae14a433d86790cda19f430980a303d510de30985290cda1fa418681c90d120a7c29f41af8efa1d8a00ec019005a00cc1b3856b0aae073c294867b0cf219b42ca858b0cfa1794215801d0b3a184c41a8267035e07ae40a87af108e21a44328859060a08742de83f709ce1d5a0d7c6790cfa028c4278811069e1f22051c6130b3a00bc0168031006614a433686030bde0e64274853d15262bbc5b287610f1e1e6434482f904660a4c15587a6803b2254411834f0fb500661b38575039e1fb42fb858b0bde192c3e181eb0bca006421c81af003a0d6c133826d0eb233040888665167604b40988b0515be149401380db08c22cba00ec1eb0fda0d9c2c585e5039e1f0c00c81af003a14d4051843702f617bc2fb857508722d2c2b586790d4a0d7c59d865f08ba01b40958b05198e2ccc15e89b488bb02c406780cb08ba2a14558872f00e200dc3c886c10141028e0d7801d0fda0d9c2c581eb0bca073c3e180190d761a942f785f70aea10e45a586790cfa0d7c59d865f169e0f643658ab10172117c39787910d82278c01b8339066e028a365c0cb00fa029a35dc679140e19f421ec9c306a2230a0d7c1af0879117622f845d07b20f341e9841118062fc41c483a68d671e2c359804c8c03117c695804c8a970d3c4e141af803a073c1b387c303d600642c585e50ad615d42ab85350fda17dc2f7864b06b6099c13687591982044433284b5098604b40988525035e2f0406181b10dca1dec39a845f08ba0f4c20883ad1771149629a86030bde076419182a6835f180c2f782a9035e2c7c57b8b6d01b6009c230c29103f60b5c38387930d9603b20d7c67b0cf2030c2308b090a4a117c39a877b0dca06bc0bd81810a3e2dca292c3cd07a62da46928b6488c314d4294867b0cf211841e683d30a4a0a444be898b1302261c23985bd09f22012292caef15e60e241d4446183f600a422f87330f161c2435982d7009a07243da429f8ec21e3c3cc401d803a0a7a21ac12b00d9007621981cf06ce1f0c0f580190b1617942b585350fda19ec33c85f70b2a17bc13687591982199426183c50a3626ec3db8c1708762b5c055801d00ea0ea421584f316510a7e21987ed06ce162c0f585e5039e1f0c00c856b0cf619f421a83c1003a007c14f81530ad633945f685ef0bee15d421c83c5078200740bd8b4b090e192c1b18461159602d42928c11093e12940d1452582460f540d788250979118606580aa853f1fb40e783670f8607ac2c585e5003210d42ba84330ad60f1467283c1003a007c14f843d86c610de33c867d172d0a7e33d867d086e0a7c0bd815288731ee43b48664886f18042fb85ef09ea10f421c8665095a1da4095843688731ee426184378f8e2ac214fc5f70bde0a7c33287b9093e2d5a14fc4870c96197c3b48b4f16862d5c1ec829f094e2d4c5828039023212f43a387910da6282c0b08ade886b10cc0e783670f8607ac00c858b0bca16742ba85290fda19ec33c85f70bde192c2a5803d086a19943b4843908c20f3421d84370d762d3c5588b570196) (q (ReplayFast.packedGroup 6 0x2d7429d8bb6975315cc2ef47d78bf217c41f787d6974b083c0ea4b9f96722cb41488adc971f2e3c59c836f16692e3e1b8837317292c9e6048c1f09222c9a5c5c20703d12e1e071807719ed2e0e2f8868a96fb18943494b7382920514011455187ca154235ac6b509712db61f285768aa3082c2a84b6987120ea23a6c7190e99082610481e88f4b049c3d24b6584fe089417b4b578a8e084465b4b538b7609225a1c0cf01ae10aa530c0c90fe5073e0e785f714c2081c5a14a618b9215ac2ef488f8b560c6e18d8a608bd31efc273888e8bcf17a42bf85e68c7314ac31c4b4f8c3e1dca5a5c2730c7a1cf25a3c12b02191b1e35986c69687035c13745958592165259dc42108b2177a599c7610ef121264b6827310911d960d787548e570e74210872b0ec92cbe1f583ac965309cc39e4b1f81aa06ea58bc575002601b2586c913123213944904725832a029a218c57f0b1a10aa214c4310b0a10a2367c0ed059e1c3436746fd87960e1c0778b0d0735077e2a481de8bb31d2c07f817b014d17562ec85d50b351b761b681b08d6f1c9436e445581d60a4423f82a912f5113e227845484bb1adc37e825c932b0cdc19e89948d7f0e6c38986be80cf019c2664b1387de0fb4035806905de0b9c3118660962315fc2c6842c961b1c4c3684b09826a1332582c3d10d652bfe313869295ef047c06d849102052af60638abc95e7033422280aa95df036c0774adf81c603da56bc0ed000e022235ec65f05d9129e37686bc877f110c25383be80ff01fc0554ad38fb203ba567c2b5037a07822b4c3890efa15a41d44ac780e22b1a565c6a314092a960768aa502012b1e05086c30fea022a054c075018e02a2561c20d03a92afe10781d292db09cc161829492cb25b44838301138d23c64b282fd11e12af603a8098956f29142728a5a95631b5c07f4aad826606ea2b2c6b70eb61592471c47909591df61ef877c8f9706f40e5423b8476074a212c7cb084a0bfc18488e2954b1f6436a4a9b88de22523e4c6150f912a5e2cf896288470fdc211464984460c7417b45d18b721a321dec5d10c920ef42a9453f8392186c29f4a938c861982542c2730f0529f6188881494c3189c3464a0b862a211e41488470d19282631787829377189c192868c930f02ec047497d88e213524b1c3990a81257e202859a904f1a7434f85fd104d23ee324860a91ef18a465b48878c2e169444348e58c7e1a7244ac0fd092f12dc24b488f8b461f3a445c62305ba1992443c30d0d1121b6295863b0f051e162e38784834f34340d3486980d6019c267486584e20bda42cc52b0c761fda42bc0fd1a0d214e3118cb4909f04b408648498e0a17aa423c57f0b0e1dd2414c5ed0bea1a6c413c58f05ed209609982ee904709e4153406180c2133a40bc27505e9205611182f6902709e4305481184461e42407c30f0f210e96305838d0749202e30e8782900b07040e847938e8a1dfa306c60d08e612dc3c9404d87361c4c02647f98b62189434545b38ec611421d1c5b3074632da3fbc6ab0efd1e4e1cc87928fe701f405347ed81ca04ac08344d987f611cc26c876a8fc711cc25b8cb3092a1d043a947db80fa02ba3e8c6b70dfa09823c5c59f0f151e4e27187930a791f3e67486888f93169434447c786260bda3e2c32b198513ae2db84eb0d151f0e06680ac8f7f11cc27383f709a50b560ff82d48f3f11c43cbc3fb09a51e4e24187390ea51e3e072810684c71adc37e82628f170e641ce47898b3a1a223c3c5d30d411e1610d8760889f1634227477d87120f0a29ec3f70a791d8e01f87628ef714ac4024777818634b231cc6391a311dd633c8d02871f01141c74425861610923b8c0391415028e33c80a2809f16bc027476984261da23aec5bb19f514f63398cee873b14a429e40ed804e03b20e6c0290399072e01481ca873700ac1cd408d80560e72012c02501190226012808881170094045408f804a023a081c0390205040601c810081ff00e407f409f806e027a050c0370141077e01d81de83c300ec0f041dd80760772078c02701e10e7e015839e83c700ec0f140ef804e03ba1dac03d07690ede01e83b6876700f41d943b9807a0ee239ec79f0ee91cd63cf873c8e331dec38c46eb8ef61baa37dc77b0df51c863bd87348e2b1dec39046d78f161b5a382c7150e091bde38a86f68e8b1d743a2472b8eba1caa3b0c77d0eed1c063c787008e731e3c39c471b8f1e1d82389c7130e351c9638987248eb71d6c3b846fd8eb61bf2378c75b0de11bb63ad86ec8e2f1e4c38b45eb8f1217aa3bfc7870bd51de63c285ea8eeb1dfc2f5457d8ef215f235cc7750af9013635c804c8d6f1adc02646b18d620132357c6af00991d461cc859f0c32108c04282490386150226cc7970ea2136217ac67505e91a26337868889b319cc26c44d38ce6134a26ac67309a9135e33984d68a7f14a429f45418a5215021c9c53107251ef6020888e8d3319e434c41eb8cf207aa3dbc03f1a351bce23186f28d7716b435d47b58b76340200cc67700311eae33c8cfc8ee719dc68a44078a1e101a385c6790ee50816102870a8f4b00bc67344c9808213223c8c67d19b907a602181e883db010c0f643c3808a0f0a1e3c045078d0f0602283c0877f01141df43c5808a0f1234ec6790d391a6e33c869a8d3f19e434f46a18cf2) (ReplayFast.packedGroup 6 0x149434e855706ce14723c9c4710ce6192c262835b0c1e262452982c9096e18c427d82e913662f0c3c9885686831aa42d68b69068225426a4ca5d13b213c419086908e17142c38545678ace178a516c4f5149a1b045164ceb8b5a118c6754513945a233428988d0945b05ec28c8a2c9a8f04fc46d4d4588c60ff42154d43826a06ea594c633165135061f483ac8943128426242c785920b1a68ac9cb09c6276250dc79b07321ca42104a098a5628223cfc4e909ca286a102c2050c15123624687828ed713dc360473189ca25f2320c4e50ed518a61cc8d148aa719042a945c78b8e1d822c5c4ff0f3d116e398845a803f007c010858a874718a41d145958e7212122aac5a705f6183c0e483990b2a15542a04d3f88ea182a69ec5bf0d59108e27184228da7087417d82350da616522a3c60f0a8d10a61d484288e231c4431c4c678732325235cc71b0d71151e295862f0a8d18e62718c6689b3136431c4c5589c60fdc62a4d3b84ee18cc3fb44978c62125a675c3fd0859334e2d68cd29913138c3b24a858c662a1263ec0cf013131566758c6698a7084c1374c419882314c0c58c769887310c62a818b18f120464088c65030a30ea408c18102fa312218bc31710211d9630c83990eca319e23883f709ad2d5e39e875e8ecb1d942a042bb88e21864294839909c60aea1d5c57f0b1a109a1c5c38b07550afe10982ee85770fdc6338c8909ae0afc15d87f68e6705e406787328f030c1c63e45b38b1e164c2cc85b28ed711c426b463d808200fc0d145478ce611c43c044998c7a14ac1d8876b0efe0af43a2849883a3151c5ab81d08a9f1db42a7410981c2042269bcb47021a049c15342a380620174017805b199e0a8a68bc5af0446090a5a9c5ab03d617b43464ac3860e095c10d872c83cb15640f245bb8b762d4c5618246979716e41118d168ed714ac3b54b1782362f2a25dc573162d0e6e1ea839a85a7047c25d404d8796013208bc11705a500960f880248d9f047436744d989fe13623f1c6310fc5225631e88948eaf19f43ab4391808a0e42692c3cf1a752b1e0598ac6953718f454d456f8b5615ba601c11d1a6d0ed61eb83b4894f04642534bb983e2300a2b4c5af1771077e0fb81de87d70fac2b44acb8d4e2b2a3e1c4470f852da61978d248d7b085c35e42498b02092231cc5bf0c710efe1f083be8477083411d477182261dc2051c6470145160e1ef8b6884fb0fa45e040198b060062102c27d0409165630885948807050c201456f86621a421d1c56f07451c4638882f49a470cac3b948f78426348a3e1c1a10f8515160e888f703a50206310854480ff032c055807f0101067e0668447033e02b269dc48b097934e606587f29a6f0a440784ac7883e2b1a69ac57f0b1e090a613c643096509ee10a8c26840b09ec01141bf837e0812698c447019a11b22cdc5cd07fa16b42cd474d8b460fdc273842087371d341cd4d2d8c8e07aa409c67d102534ae13d827d080934962788afe9a3b051c0a18cf69a3716b43798d1981961d8a68ac3f5084120ee1f083c081ff20ec3a580a1000e03fa516c8cd0a2e28b25bec8b70a32273a2d8c5b116f9343623a850b09bd17ee2fd85f30cc131f60e48c7c99cf0ec42ac877a95df044c577497f8ca60a444bf42d385a6339c07f408b80e202cc0454d0787c601b23c9c2730f25340e68586e50351092e09a84ce848309042c3824a9a03040c35bc6b7076d1d363a684b88d7b04dc35e4cfd87d60ea2569c3e50785132e09b865f07e2132a25dc4bb15a61d2267dc0bf0836022a63dc11b030231ea677c8dd11b61a8c46c4ced842e01b2674c4470159339e38686da99cb0fc41f685e699bf15b42d485e098f7036c63d4cdd8422334266ac5d30d3d2c1601e8b048023004400b806c850707041414cc9801e00540364ad78fea2b5a3b5c7810ed6153a026c03d070e013203dc2170aed01e603c807b0b352f4e1f6812d0946131a5e5c02703621b8437187d90d66001407743b5870e15241da4b618b5e2f2a1c6c38d075523be5b08bd311dd2d865b088ee8f97067408644a789220402012c025094e1f2a65fc6f103c132f60328cbc996f07c40de81cc996b085c1078544996711b42d6842e98f706a467080ee984f035c65f4c1f8b7217c4198868c983b124459542d182420b4260bc07d19ed09262c98248976701040728cf7027a041a573cb5f16ba2ecc1498ae6982b02d4564424984922fe41234c1195ba047c5a64c0b883602fc0474c098226036c07f4c0787da133a5f8c3db17f60f4c60c443997e210e45ba4c0385261f2a5ffc12302362be2063c0c7014f01d40534bf98a5a14cc5614bf58262133a4acc2b512b12d7e5af8ae9051a2b825afc28f05222d7a5f8c1fd03ee2d6a1edc3db07ae2faa5f6c0bb01862a6256bc7d915ad0a861508ba4975f2fb45d781f317252fb610081f716ed2ef61f18bbc97d32bc42488ada85e301a403582f0858f0b1c4ad4ba58a5a14cc5d24be58a762d0251dc115020128e6296852f1476156451c4bdd8bf218142978531095e12b422183c097b32f64326864f17892f665e7865118410296052845297ab14b4299821103a92f365a0847f16992f2e13485e4978314b429883a8977b14bc298849f07850976127825c9773099410b85e0970f00bc5c34bb596ea2c041488bce975b)))) (q (q (ReplayFast.packedGroup 6 0x125e459834d125d08a615b82290c1e19d413b83490f56173c27a850f0a22235c46888cd08de0ae62df8498856f0adc3234229845226cc1a38950845308a432282b786960d1c4a942af8c1e27844c9866f0c6618b415b89d908e2172c3d585471a5a13d415c82af13ae125c25b873f0e6a33e43c6876b0a7a19544e789cb0aae153e2318d04856f19bc11489d708de264c319860f0f56173c27a850f0a2227744e788b70b7e0ec424c8895056e153c3a1462d8c5a2782323c9b30c8b1a8c4da462d8d46278a2a3c47113c2183c2e789dd0a8e282439f875308e234b43d589d709ea22543b58b7c8c4b11c42e78a6b0a8e1cfc2e78a6b0c6634b43d58a5309ea12dc1a4849511b60ec428c8a308c1b173c319860f14b634b43d5852b149a13d423784b706921dfc46987450a3212541d88a2e8bd700843068a070c4a17aa306c5eb0c1a0c844234625927604fc1ac88c28bd700842f589c28c1b0084502860d0d46281a306c0211a5a27f431689ff0c4a008431689ff1a5a27f425b846f140a265c31986310e7e125444a88c303d6191450183b10c1918c667c87308c5b00842f585c68c4b13d427b8cd513e918364fa85d30a321a7a2f5c021132e0d1c49d45e384ce1aea2e3c14b13850a5618082948b730cac2d845b78282230a2afc32f15fd0b36338852b0b7a2cca14ac275043a18b433885290b4207243bc85eb035e1b2c382853f0e5a08dc14a855f0aba02f4166834f0fa116c62d586908b2b0cac3138625131629a42d081c919fe32e451184e10ec90c6e19585ab1376330c348898b14d2138427784f114be288c2cf8765038607244918267063605c41204555929624fc30689468a4b189c197868c863f0fec2e3431b864e099c1c042f582b61422178c5af048d0b2627c88d0858f0ec43f142978e1e0bd2010c31b052e1aa401089e0852f1aa4292802180420a5c2dc8331059103f62d5868a80430bc414b802101fa0b1c19084ef065e1a9c3fc89e31246288c4c5855514d10b1e5b480fd86360bc417c829706b6183c325859505d20b1c19984ef063e131407e88f912c2275c4c9846f096e18c45e38bc3109207243fc89da81fb165414b835b05e20ccc277864b058e0c7c26282e9028213242d888f51142245c07e84b718c116c61ad82f1066600843fc86ff066a256c2aa89ac863f0ccc277831e8b2b0bc419785b6875b0a74305438b82ce137a18fcd0d0b1a1c2a178c2f10637052c14b4307806200bc15542f18b6e0a5c2d582c989de1a42084c12702110a5e35383ad0c1e178c14b8a5f16d2138c2d5831b0592248c18f8cc305e229a43238cc485930c842d3831b1316330c53481c912c61d9c37b8ac312a50a5e2f183ad06b6183c32585b10b2a0b24339847107ee138c1838cc3052e0ba416382230b721a44662863902b6070c3aa8753035e1ca43808751130a26b44b68a8506da2cda183c59506420eb214bccc309c619cc010860f0b9616ac597868d0bda1a8436984f5130a24741838296859316542d885e3075a00841ad864b13020b242e585ab05d22ca448c831f183e335c661869110ae0e2c52c836d0732056c6374b29860e0c8442bc5ab19862cbc6338a588b630eb444785958d523532178c98b0592138c238802106b6183c32585b105e229a41cc859f0c721d943a982930b29191e0e1859f0ec9178e1d680210bc61aa41908a208bc7008451186a916a628821d6c6a7075914162828a4c875b178c2b789e285e3288c2d88c9714d20bc41cc83ad193d178e2db85e30c8e008468a835b0c96172c197896105920ba40b385ab13961fe459789db0732326a323c5e30b6e16ac42b832f058e192c1ad82e902e607ac32383350c9613144d384b706c631c237fc3351331178e2db80210c1e330c2f185ed0dfe34544ec89cb13b61b4e2cf839907ee172c2d5869d09ea14f43aa81af0e521b4c3c546ff8c4e17b4163864b06b60ba433a8cc30042183c2e585ab0d3a13d45978b3b08e20a5c17d8971130a256c29e85291a750a5e23882c70c960d6c174860f1762325414b853d07321d4c4d68a8513090a5e16380210c1e25c44cc8a1d04e62ca431988490dfe1e3429d8d4b052d2cee50c898114b20bec6334b2f965e0eb41f385de8da7155c59d45e38ee616de35489b3066a2782041c5cd08c6178a010c02119fe3522010cd490b6e008404186a713c6262c27887f90d2229a419889230b4207241b086d28107020c6a44d4b88fe19526a4c02116d1334e1a189348a0f334c6a485070a0228ba6a4ca5f09fe28ca69ecd3d13120c1c4904d3d86120c2c4764cd391ba234c27e88cc96d30d6c56586a914e519e619d856f866e254a275c52b07f634f21a0cd1b0d7508a6323850b0d39020e2db8b688043020c2e5834108021aa42d6867909da08a427586910ff215bc2f88321004108a60a589e081070d0435481410672236c3c984ea8043334c041822902c60084216842f08d20ea26a3c33911b50d061a086a90b5a183c6968d4b1a9219cc2388d471a9a13c434887f90ade0be419089db11f2275c4c989610a52072431888489a9b26cc19e89509a8f2da46a389e09a971aa42d6852509e2215e34587938bda07aa292c33712a10d9e2f8868c86830ce4696817b0d5216b42e58d4906821e4c27886910ff21a2c2b7832113b617b447c8961126a) (ReplayFast.packedGroup 6 0xba62fc85f10dea0ba2423cbcd15b920be34681730d1520b63988b5886d70dac1b68b34905305340a78cf6901711fc57445198c321462382c70517450c1e18389668eff210c3d6889883d31dfc2978533042e07a440582dd17aa181c296852f14da29a44a989b51316076c5ad83470392278c53e8922903f24cc49e833f11511f7629985310fba24cc3ef893d066a33cc49c480b940e254c19e89b48eff14bc29682170cea15dc03482ef0efe164c30387ff85ee1ff64f18953068e26d23fdc5f11a451fe637b82368fc717c42c0868b02ce1a323e2c5890b0217842f28b8f0f57085c33a4793842a172a3c6c5810b12177a36dc52d0a661b6a3c5ca91083a2faa3bfc5890b020dd42f2477b8b1216041ba85e08ef3207c186830512cd14662ce85188eeb2a84539477387e2172a0f3c20703cd1db602e805904dd1dae5d38b71045e2a7a3b2c52f0a6609ac0f447518b1216042f247458bf217c4332474396f215245dd47418a5a14cc018820d1a52074a252c52f0a6212941e1473f96b614ec5bf47358b1216042f0473197ca2cb21b3c58106cd1cb601481fb0d8d02462c8858101211c2e299853116e51c16572847f17351c060b884268dff082c0f342398a5a14cc11c86db841a074a369c43301591a7e2f8866717b2151a348c0e5182d16fe2df854689d713ac503467b9596151a33ac3ef0b9519562c3858f0bc1191e0698c528c8b00842a346318d4a291a317c5730aea01b2316c5cd008a00fc1fe8d108aa715ac2a9462780623372312c041008a12ca087c04508ea19ec305810f0a6233dc02f83c08c471aa42a3460d905a20bc03645ef808a341a277c3e1078510360ca8382840b0c7c33d8591081a081207ec4ef01f917ae238880a8123024421745cb8a5e14b42bb45478b96151a2e9c21103a5172e09f88d9129e0d4c4d845c180ee008a2aec67b1a7d0e7618f8031005e0aa2194c3fd06510e5e1cb855d07390c7e3c9831e8b67109c0bb842a863f16cc18f85bf804229222dcc34f114d16ce18f80210c4e291c351831e8b57060c625459582ca109a18fc7930c460c7c538456989fe159a18fc62313620d544a7421f843e0c7a2b3c6c109ca1f3a2aac4511a321aea2a7c4710732138c242454793be253c1a389b08a7f174c34d451989d2110414f86888a270f8c1e1451184ce0bc2049c5af0125143e1f78cec89ef187c691409f80e2027a275cb6914de1a9453844d58b5612de30f868a89430ff42318426893311cc27b8796892b12543ca449786060bfc4b744958ce613aa15dc5a9057511be30c8a9688ab16b46a244418c321e2a202c5a10a7d0b061608454874f0d2445443a387da11b21c4c349068e22a2194c46308990c6e180892480c301940304307868e24aa176c0db15490b6e1c483a685b316f43b042bb8b92159a15cc5cd12bd0ade1a78944855f1b6c080429580421a8c52341e58d4e00844fc41d18b9a153a0d6c5850b1a1782087c52f0359039e2e68340813b039c08740218bd600840e8809d1366282c4da813f125e0d64459409d83a200842f5866f03ca173c4d787ab03d634b431784f50bfa269c53e846f096e23d42d2809d135618c439f8495075e0ec44cf87ab0a32173c4d7852b0b9620043fe831316ca1dd40a18405125e086415c85c118aa266204ecd2d134e1eac27a85cf135e18bc2e581510a1e22cc4cf85bf0762339c24a877b135a1d0c2ab85a90bde177c4978459013a11020f2c64503a300842f583130bd600840e8829514fa17f40f541d1855e00845b285eb052a282c30787ab0b9634b42e7882909ea1dd40a5813f03da161c2cc82bb0a3a0adc264843303ca07441ca877d057223bc176897d0ea61ce42418353096e144a15cc6bb08c634e422842af855e008413c83070f22164c0a58295027e17ac5b28a0b0cfa192c3d58d2d0b9e1284264851d03da10cc0f282b909e623bc15d83530a26235c25b81db19150aee01085eb052a1eac27a8d2d141625444a488a5128e18c439f8a9a8573163c2c386bb08c60e8c13682b9008a16ca0f2c0210bd60a543d58d2d0a3a0adc27a85cf0b1e161c505867d0c960b642798b2f11de0b6c17684d50eaa1d4c3b6874103ca235444a8a4e83cb19cc15d81e5143d0bb61a988d285b715544a442d98b1e161c35d846304d609b42ef8b6d0b650abe0108829052b00842f582af062a2f2c2f58021055e0c5414a85f50ee50a5614a89230bd60084157831505ee161c0a58a5f0b2a1a32163c92906b222ba14ac021027e0a52157c021055e254c09f835311b90ae615c837d06fe06dc3ac42b985b60b643ac806d08d61792157c6a306aa254214ac35704ef0d5445241ad88ea23ea010c5eb035a0abc01081ad063617aa010c64b0bd606b415c85ab137609dc010860f058e0bb43ff87fb12b623d44d58471052a1f144d642ed869609da163c5eb035a13bc2dc42b98b5626ec194826707020df409982ed041e34d42b442b788e211bc52642778bd606b413b82af86562d4a114c229132509de4c989e304530d5449a41ad855e08a415b81ad136626ac3d585cf1a5a13d44d789a7092e14644cf83fb058d06b61578347069209dc15b82290cea183c3d5860d0b9e34b427a84710c4a06b44528519129a0ae44a041ad91a2294442c8a2c835706ac02381ac84530adc11487ab0a22)) (q (ReplayFast.packedGroup 6 0x20345bf8b6301362a440b7c15917a204361198bb8813705bc206809b17a103365f5852d0a66031405c80bf01862e6c5608a91168205bc11d840d17a22d8c04dc22b177101961e481e2801b203436a80eb004e2dfc01d81a11632044c086809f0d6200345f580bf03be2a42006c00d16fe068458c8113021a009c01d86d5013e1ac406d80cd01621b5438f83ed07c20fbc5f78be717f6129c248854902f6026c1dc86d3158100365bf81a11632044c086802700761b5404f86b101d6019454881df001a2faa0efc6070a5a14cc06280c317362d04109823b02de04cc1bd8cce801b1b540d0809f16322dfc377871f019a0fb41f083ef17de2f9c5fd849103be152400683b6819b2dfc0d08b190daa17e430385ff0a5e17c40668bef17ba0e445f382bd15ed07760ab8b40819b2dfc0d08b190226043436a809f0ede17e430385ff0a5e17c409b80cd17f60774243839117ce1524266864b0ac5077606d8113057a040a04fcb190a5e14c41e481e3013e03345fd83d117ce0f041e18443088a121c5fb8ac103161dc2066c2170cbe19d204fc3c90bf2181c2ff852f0be2027c5f7406596fe068458c8113021a00ec01385f90c0e17fc29785f100ca0774034813702662fbc5a080bb0d62078c04fc3cf17ba0d7a032c6c300ca02c435881e3019a03545608b4102fa027a0f1c52d0a5e078c5f541dd96fe068458c86d503ba2e6c0fb8ac1057a30240bd87f283ef02f436181f683bb068458c86c303ba2b0405981f78312027a0eecb7f03422c64089810d00761bbc36a8027057a077460481bd031a2d8c5fb80310f8e067c3ef86b083c70f645f88bef0cbe01ea0d0c12b16fe164c30381e303da09345608b9b019607dc13081db06aa0d641a7833d06ea0bdc34b88b103422fda19ec21318a60b9c18b854a84c317e42c4869a83ef0d6c19e8343057e1a644da41e396fe1be40f18b9b03e607dc5f580c506c209820fbcb7f03c62e6c0f985890df217e434d836103b61a5c5fb87c3158202dc13041e38bf216240f1869b03b5078e5bf86ef0dc2164c303852f0a621a5c5fb81f706f60dd45a08bd105ee046c08686270bba0efc0f18bfa8c4f2fac06186dc83ef084c0958b7f00761dbc01382e705de1d245f5862703ee2fbc08f83d9021a1ac20fbc64b177a197c5f38bfb17e215240fb85628e9304ac10982ef0bf2177458980d70e5e0044251810a83c72f9c2a481e306962772313c6070a5a14cc2f880c3017e2d04548823b19990a8e0208690821b01240f881f303ee2d8c5cd8bfb047204320cbc4870a5e14c4247849317de144c5f3410d81d6084c3a486e117a2181c36e8b4102660dec06982e7199e0a8c15f86270f8e192c32f8be717de34945fb84bd090e124458c819702191f1e299852d041e074c2c483db17f617745b08beb0c4e1f1a1edc84907b60f4406b85ef17cd094612889b88fff085406985810be2172c41784ba8fbf02fc5f547c7879a2f9a3b2c3c910920f44252c4a517cd1c0630385f104720a9c5fc455b8a922fea206c5910b021c0455e43898db608ac044435f87222f9a129c13d19ed07b6297853304a607b45bf43359206156c1314325816a030455c43078b1216043b286ff0bc10ba653286a71401082e105867484a315642a341e98a5a14bc02f88a90aed076e29982510a5a1f1c0eb89b50a5e07b40ed8b5b05d20bcc1a388a7060d076e29982510a5a1f1c0eb89b503d20ac45ae835f0a5e1f7c1c489b50ffe076c448882885d30ba4297853303da094429687c703ae0cd44da8b5b06260c1c20681c911fd0ba6297853303da1f1c1288325136a164c30382f706360ba45bd47c7866a099c1288335136a07a440f852f0a6607b446b8bd50b2616043e3481f866a16242c0855704ce1782206c9e7068e25521c4c9b5081a207c1c488ba903f26d420687dd86920d4c49c47c7864e090a206c3350b26181c3e3435f914e24aa19ac335136a0d1c1a9833d118e27244218841105109464da81e90c0e0e74128835f068e0d4c19e88c71392210c414435f84a20cd63ee881e84a314bc29981ed0b26203c4da835f05620acc585833510b2254c5bb89b503d20d1c1a982511176103455a485984ce1b6a1afc593101e14bc29981ed03d226d45bc87ff12a50cd60f486070be20c8c15243258ff626d41af8325066a281a1afcc1f111e22542f885810d1a0c5450343258be216043468c1f136a14b4297853313ce23fc42c82b106be272419281d712ce07240f68b5a90b3307c4da858110b226ec4e4833d1271216647f852d13ce07a429981d710b2259a44ac9b5067a225246bcbcf05622e4a46ac5890b02179406a84ba919b00bc299853100fa038c01148a98b02004a39ac62f0e692256470852d12aa07a429981d7112a24aa453c9550392238218dc77913d20c6c4c848a596162cac2a48b1a912b0b0c42cc1c916b91ffe1a382e993ba076c49c41e983d20ba42c986070ef61ffa197c6070b0217c419788590abd224e4498bfc90af215c5a24893983215245c2485982da0aaa42bcb310a922d62424c3d707ba2fba406c52f0a6608223bfcbe70a762d9a292ca91153a11fc53f42e983d216242c085e104260ba429288490efe2032424c1e90bf217c433084ea901b07a42c085890bc217e42ef8b1301ae23dc00984ea8fbf203444981db0fbd) (q (ReplayFast.packedGroup 6 0x40e0028aed01d6042458c800d17de2fcc04285810a5e033446788d311a2138c24888c9071e2f9a076c00515da00bc38540eb810a001457680eb024e1f2a075cb1901bb0014576802f01c601c409e8cf71582010c5bf81ed057a1f0203ec1150a5e0ad41b2807d16fe0b5c665828d16c503360028aed02fa01c4560409f81c233da04dc581170502160028aed010a05745484085800a2bb42c88605001a137c5f985810be20214217815f00ef1a4c4774071807e233201bc52f0a6213ba013c4b9004212f2006c00502c22bb2002c005001a2edc07581ff03f62e6c3808b62800b01c45f5800d176e04740028b1901b6009c548807701da1b3401b86eb019901de0068bb70a5a14cc1428291051e2d8c5e8823f03ad009e0028b1901b600e40388beb001a2edc08e80eb004e14b429980bf006e03b4142829116c61c045ea81d717362fc4115836f04c500de06d803917d600345db811d004e14bc29886c90d9a1d2c68583c917e20f345f383c3090e040c15a86ff16fd00160388beb001a2edc08e80270082026c04f86cd01ba001456080370d621fd4374807716c60a4407680d90012072c06f8a91011608cc3c581e317a1037e2998531005a170203bc07117d60374013809b001a2edc08e8005158200dc35887f5013e1b3402080eb0c0e14cc29885f10062037c14282a701da03640118077152207dc04540df801a03ac3808b9b006e2edc08e80270a5a14cc15681d716fe08ac12e4005808200145b180310d21001604f86cd01be2e6c0388beb01ba026c020800d176e0474013829101da001400486910d6200b43748a91045e072a06fc19b1a71037605880b9017e030c5608a91168201d4392409f80e22fac375809f019b03140668b9b03ce2dfa04fc07117d6026c0068bb7023a009c2fc85f11a1600f45f3809f07c60f945f78bfb0cce194c2a3409f804e01c45f5809b001a2edc08e8d0b007a2f9c390852f0a6204341e0409b87920f641e684a517dd01c60068bb700e22d0404d828f02b22f4204dc0711682003407585910c0e160429985310be2026c54880dd16c60aa404f8bd1049208cc3d487a702b62dcc5f9842f11d623a427188e681bb01c45a0809b001a03ac2c9852d0b0214cc38080dd03ae056412340dd801a181c07585f1054e027e03881fc81370774038c00d176e04740758071018202ec05a8b9b15222b04380802d02c600fc0cf869115ce2fdc58c819703020bb2038c00d176e0dc4038407d840607fc0d44071801a2edc08e81b1001a2edc08e80eb004e29dc293852d0a5e1b8437186e50fb2342437d806516c61c045cd81ff00e20a1407682d7000a192c32786b317f60f2466c4071801a2edc0758701173607fc08e80270a5a14bc299853117aa075c15681d517f608ac5bf806b160a096c5f3824f0782111456040658dc6342437086e90fb2047401381fb0522300c07682d7059e001400480df01ba18cc30786b30396073439e85a10ebe0e5a006c02700ca05bc03e8b9b00e22d0408d80c1001a0d6c04d82010dbe1b8c3a5811117f6085c33a81e905ca20345d98b7f013e07cc363420186b6208204dc7fb001b01f45cd80711682030408d806508b200343fa80270b2614b42c08373047a13840b2816704022a44123809b1206023c0448ad70c360fe42cf872a847b160429985310be22fcc345883713f220d45028b7309ca27fa100cb9b040203040b785930a5a1604297816502ce2a445e8824701360da419a8904834310cc1d9411180fa2e6c10080711682030408d816f004e1b5c3598765013d01c603e8b9b00ca00343fa85910c0a16042f8815902ae056c5e88a91085e2fcc3498231017a02240388ac1033e137c477407d801a1f64296853300fa2a4401680770476058c5b18bd10526055c5a0811b01da036406d8cf700822c6203ec33d001a1fd403e8ac100e20224115806501ae084c36d8b63046608f45e8407d867a044400687d9007e068403e8b6304c22d0408d8ad701da08ac11980d917a233dc1ba876c867b02ec0598b4115820986099837b03263482088c285174a2d8c1498bd1022202ec0fec15916810446032800d0fea17e42c48111011201c4560819f17ee1a8434b81da82230a145d28b6300ca17745fd81fd02de009c0e48261022204dc5f788490c9a1592130c285174a2d8c1498bd106ea019410985dd03922fec0fe816f004e14b4689864b02b22d0408d856510e20f6a11ec37504dd06a65cd85dd17f505be01d880d16fd0436219845e80cb01943a8409b8a5a14cc115822f157e2d8a032c00d0dd220345bf80cd0fea026c560810d152201c40328b41011208ac36d816f16c5019604d8ac1021a2a44038800d0dd220345bf80cd007601943fa802702360e245b181f10d661b8c0c181a8821b084c067810d06ea08f4137410d8a6614b411d8b63101a2dfc00686e917a22ee41158077021909361bd8646821b16442c0859518f9026e00686e9101a2dfc06687d9007e06845b1809b1682046c086802d00ea33dc06c817717a2077e14980ec82ef16442c0823d02ee109c55e410d901a2dfc00686e9019a06845b1809b16821fd4548810d17a20dd40ef822b130e07de3c581e382ce2fca0efc0cb18a5068601f8213001a14b42998031174a074c11d828504562a4456b81130d222c6204dc00d0dd2) (ReplayFast.packedGroup 6 0x2a040388a83009602c41ca85910b0202e405b8a991516177455380c100d204442178a9f011a14ec54387010db60dec60f81bb028223ba046c0050902023438986d115dd01a62ee8aa714fe17e430385f100d204cc09a8bdd0e022a341548667153a25fc543411180e2056c54140c181722a640388a83090e124454e809f826a02161f684c680eb01c40aa8a8280e3012c05d80b5018201d45f68a7b0bba079c5538a8902d62a542a48085150200140b58a95070e01c40cf8a7f1546060424986b70ee1021605d807501822fb42ee8aa7016a29ec0f38a8902d62a542a482a3000a14b42978031110614ec54340758182030c0588005072a02140888177007e01d40f38bd7170a027c299852d04762dac00283950b2216045c38af5177208ac2ca8098813f030c04280050a660304296823b16d604440f38b85007e00b403a8cf701b20e540bb80470dce1bac366809f024e2c7204fcbd7005a027c0ef8af4824f011c05882bd0bb1021629980c10a5e2e2c05a8085024e2b3409d8ac5000a03042ee8ad90a6614b411d8ab30a7617e429785f1156a15240ba866114e905d62ee864d15b1049e05a808502762b1400280c10bba2b64299852d04762acc29d802d016214bc1f681271556079c55a8549110a23dc55d82b5136d049e1f68127000a02d4042813b158a0e1c06085dd15b214cc296823b156614ec016804b016217e42978041025a23dc0368abb040e2ad42a48a3502ea2f4c34e872315aa076c28183b682eb06f402580490de21bb43ad81e1196e0b142b04127816a021409d80c10a6614b411d8ab3005a16242c8845702ea2f4c01680850a660304296823b016a2acc09d8175008210cc56280050bba2b6429d804b0162181c2f88acd08ca064455a8207101a01b455d812705822aa20c8c005070e14ec1da871f0dd21c5c65b808d050a11fc3d28aa882eb10cc05a8ac5000a03042ee8ad90a7617e4302852d155605d41f68acd095e12445274175816a2aac00280c10bba2b6429d852d0a5e05d45668bdd0922295c2a481e7156905d605a8aab000a14ec0608049016214b429781e7156a0ed42a48723110a1bc447b8acf157503e6023804b01f104ee05880b50182021400285dd15b214cc296823b156614ec01b83e1027a110c022800d15aa00b42fc86050a5a2aac256818111ee2aec0f38ab5056a22d409d80de810b02140b5c445027902162c080c102c617c40b28693000a00fc5c386050b22067c26f800d005a01d467b80d903ce1774299852d047602d402385f90a5e12cc0ba843302d602140c88adb15fa2b845718af10a7615242498a56810b2c8c612818101090646023804b000a14b424080ef0d921b3438e87190322290452584e7073d064600283950efe0ed439f416b96562dd40b58b0117c630340c0849305260bb20bac0c1007e00b403a8cf702761eda0b7c005072a1dfc2a4873e827b14bc298883a81f304f4080408581f2011c02580050866111c2228085180a04041c3813d8db21c541d940c1818204f40b78165174d05be0608325027a00fc002816f09022e1c572416f818204f419280c3174202c40b7819502ea06420cac17b030202a42238baa832305bc01f802d00ea33dc06c81911756111c055419183561b7c3a58a3b090e124c01b8b9c82eb0c9409e81a5119e00fc0168075027633da0b7c00d161d05ae56c819f185505a62968533175e08ec21c4129901a04a204fc041013d04f606080bb151504a601e803b170103360668c04822f04845e2411181863052086ca450ab2290a083cc21183a3032081c5f90c0a00fc3ac81bb033206542594005800a2f041f385310a5a33f43c640f7983210ec60640f3856a1b3a076c0e1037503ae54a843f1545038609d825281bb04a40728191020d033660d8491164502463288546810b30946028493164501de59380770916123c58d40779802124c590400d8082039406f4005800a2bb40b0800515da0034070812701d601dc03e802f17e61c2c048400d81d601dc03e85f90b2218142c085f1095e00340768bf302221a4c477842708922f7203ec5f90c0a010402284ae80ef03ac042852f177a128c5f38b1900ee010c5bf807d168203340798bfb0a9203743d140f380ee010c5bf805500ae03ac04284a3163214b429785770cbe2edc15a880080fb00140aa8aec80ef03ac04284a3163203b40068bf3000a2bb409884870122036403b8b41019a01f408a82ae80fb001457680eb010a128c58c800d17e603b403b8b41026202440798117177a2f9c2c885810a5e1c34086810311de04f4213842f176e0fb40ba84cf17a2192c03e40778b2216042f88076812300bc2c08cf701ee02442af88ee822f03ac04284a3163203b40068bf3177a2f9c0028aed026200bc2c8852d0b0214bc29985310be204445e88693020623bc2138091085e0fb4011816901a2025c26780d901e62d0403681d70c96045c09ec80d0d7a156c5bf4117819a07bc5b18bb7051a045a088c00502be2bb2086c00d0135040e55b8a6a81d7001457680eb02620432075c00515da03ac0848b19005e2fbc081870b008a05545f38b4109220334468410d800a2bb4017810d0e16015c263410d801a2fcc2c885810be2131c1f684270d1623ba081c00515da00345f985910b0217c40818b4100ef05a40b5842f00ed))))) (q (q (q (ReplayFast.packedGroup 6 0x12b2055c1d10d76085423185ad0b9a0ff46758427019e0e540028cf104dd02a618f82a88123004c287402584660092046c67b09d5022e67081b08103004c03688f7042a198a02fc01301ae09ec47b866280bb16a42b6808080b7004c020843480b3185427287cf0c8100de00987330701004e00980368097187c07e40138d3221f4009804b0d4e1f4c2a38b4f06420cdc40c404b8096004e0098876809720d41958b4f006d00be30f868c802700bc02d805900ba017c35186a50026012c4334033861a168c294808c80271a8c04585a3005e19fc33880330f9a1f9c43385c5003a004c43185af0a521ebc10d830d011b072404882eb0152221c3cd86cb011a1d82054c413083e1fe42be4091861a168c3af87670e361ab437b8799046e105c443408d882a08da034c5c90aa500be336802f0a8600bc019801d00b6016402e805f1a66022c017867f002616bc034408b805e19fc00985ad1095021e30a84fd0acd01a627483990fd201a43d9407789ca18542d187cf0a7901d61cc84e900d3221c14f82ea8097150c306402f8cfe00ba024c3990392320a023c4f90bd100de322885c805f151c3518876805b022c21d845a801f0f7c16d400980e2002400781571605003e004815d001200b40388047009600140ab816302ca2b745a880db090203bc364871d001e2cd405b80c5155e2d2401f816b033e03845a28b5501520e1c24981a0801f01c459e8add001200141ca86070a5a14cc2f8823b001e2cb41558aaf052602e44bd8b490bba20b2007c009005a02c401f80e10fe500260388047000a0e542c9858100d202f4007802f006200dc0048b9d166a2c3c5d18491009205b40b98ae50e0a091c06d86fd010e2442024c005072a16442c0842f011a2e9a004c02f001e01c403a800903ce024458182bd166100260f38075005e17740078031006e01c4023804b0092001403b8091169a2cc442b8b45070e12441db8d010e46002465f40918bba04cc1bd872f057d01de03a802f0bba003c018803700d202cc03880b10a5e2c0c55588a506f62ab40cc8077135101d6017800f0bf2177434f40318bf2181403a84ae805f003c03480bd016602fc03880b116922b245d0802f177e303c2fc85f10cca0242017c13306f6064c0dd400f80d202f405980bf00e202c4303802f16922b245d08135007e003c06083e30156084c1bd88f719b606ec0188ccf09620cb417340ab8bf217c406083e300d202fc01780bd174202cc56481e7170a00fc0388b49026a2c742968bbf056a1ffc60c80ab0cc6193c12840c1801e01a405980bf005e2b2401f8071169204d405e8ba10b12164422681991a420dec06083f10ffd030603480bd017e2e840f388930155003e0178069017e02f45d080b31592079c01f8071169204d4058800f00be0fc41f1889301560dec07640ab80d202fc05e8ba103ce2e1458e8005072a16442c0842b0a5a14bc5df82b5136e266c1cc89a4801f079c5c2803f026a2c74002852d0a5e14c41e0800f11ee01b45df820d042a0ad45b58c19112614ec4db402f80d202f405980b107da030409a802f157200fc075824b0e6a003e00780aa81d700bc03480bd01662ae40b580c1026a0fb42fc8605088e12cc263402f818204d41f68069016602c4002852d0bba00bc022816b15562b640758abb03ce2ad415a80f30bde0834559853b135903ce002852d006203cc40140eb826a02c4002852d042623dc0188ab30a7634ca017c0f9005e079c2ee83ed01d60402017c0f90bba079c452802f0206040656c8ac50a922ad2017c1e70c0e14b4018802f073a04040b787430fd6200c5af82c306f220e2080c607073a00bc0188b93176a2f3c15a87e081f317741f686070a5a14bc0f380f90202040c018802f11060e7440387ef176a00141ca853b0e7e2eb415a8b068207177409a83ed0bf217c4331810316110406002852d0a5e2aac56c8ab515760ad440489b7100e14ec3dc820d156503e62ee83ed026a14bc0758ad910ea0014296852f11ee1d0444180f38a762aca075c13506f6084c2c0803f11ee1d0441282e7065e004a060c3ed00d202f40598071016200141ca852d0a5e2abc59a803f02d617740f38b3110ae030447b8031105a220a060cb59160617e429785f11672198c15a864f1379023620f847b142101d61f08bdc80d301c4541815500d22a54297853100ea2a8c046803701820f1a046c069011a2a52060c44b153202e453d408d80e22a0c00283950bf2164430385810be2056c0ac842f153e1a4c477814502921424087407594fe01a454a8a8100e22a0c023804b000a17e4302852f0a6213d403a8487095a0f8c1e0878705ea076c046848102b62a7a046ca7f01b62bbc364874b0202140451f407594fe036c00283950bf2181c2ff852f0a6217c45698391154e0f8c2928a9d091e0232034ca81000a0e1c03a8a7f01b601a424980c101d629ec0c5843f01f103ae0388a611505030624984f5000a0e1c1d78071150605ec07c80eb032629ea034c075150201c45418aa300d229ec0cc80c11532031454581e7151203cc53f8a81000a0e5430385f1026604d43808a8d0a4a2a1c154829112b103ce53f80db00e22a0c02480b103760d6c1bd83790e022a3457380f281832a8c0388a8300d229ec0cc80b119d1023651c82d280d301d453f8005070e) (ReplayFast.packedGroup 6 0x14a412d40a18032116418983270646190c260846d00c602840ac89791226284c51589d3148608742e1803282b30c4c193832305f2040c0ac890d04c22474274819119ea06620accb2509d21f243cd872902b225d40c8898482b301d469341039396258447c807513b5021e024801b06260c9c19184f7010e0e8c3358145124213dc4c48a5d1442291c4f08a6b04ea18741fb84710b4e087408140878092006c00c832709ee190c260806308ce0284490867106260c8c27b8a311312288452389e114ce170c1fa85a70732087429486b905d5012600d801908b20c9c27b8643098201240a2846d00c602845248a7302b2021c491415989d2288a043c32314920be43e4879b0e52021c4b989770322263a043c32706460c4c52482f90f921e543878087139a259c47f807513cd05160b3850880931164189832709ee0be4477833713c601241d185cd19be29240a2890b123624742d183f7143606620a2c323149213dc47782f9043a1f243cd87950e521c3c40b89731306263c1cc874c80930c8c19384f711de0a0c00c80630142350452481d91446262c491804914d1028602e8621003a0a741d24087843a0be440b401b8626190c26085ad003211ac043847509da10040b18145085e02841d4801b033e0562050c05d0142080a043c5ad0bee1aec189832706460be419e8341010e27641a78948810f0d7c043890d123e244c476820f0a5618d430a827503f5021e2d282b7010e0d3c4a0435f93a6273c47c85a5010d0d0627b87ba867b0c4c19e8383036608ea19ec7e5033d0cde27b8a72866b0cd421640cb807e032a19ac3ff08510cbe23a838a8657190c261805e8303310c0c08c6b02fa312a10fc5b309e5085610a8355043d0ca62a3802114250a0e19584f281430284141432591b629cc1ac8950862b07b447741978c0e065a016c3cd00590c464088c40842b0d1c10a40998b9a02620c2c5cd0651017e1f6805e805b02fc01641818302061461e42f58b5631e2169c8db11a6139446741e1889e0b4c229804503c10bb615c8a0713ea13f44ff42e78c4215c433142db90c221e4272886e85af151c0f285be859b0b344a242d3889e165c2c8858908a50b3e15982b118b50b364a484e512a106d60da892285930b246578c37083632aa164c2c91866106461a42c9883a107c65442c5827e052c28f411b8236313a161c137098d0b061fb8058857f10944b242bd92a22524273893e82b30e0c0ac837c80cb01940d842b9940a27d44ff817513f10abe30f85d0855b187c34740cf819e0202155c8bf118a01dc460429b8c16198c14d86f48197032c040429d853a201213ec27d054905c60b884308553136c27942a7992231b40c08c5c854b16042c88426854716042c8842e853f32bc0c08c6880d7015c02984c680cf01ac0334011802233240a94291884a0a444f288fd0f02271a148c42505f60c04483428f98be0af4642428d85660af464342539192234c27388da803f14c400f4207840e28120ebc25303ae14cc305428983c21142045c11b0115042e34e853f0a3903c602283df00d902a629985810c0e151405440e581ca042a045c08b01e108162d684a08017048439640078e8e11fc003800b040904e655681bb026a1992082c105027109ee09980d5012109be1ac893a84c30c9c48440a1863e0eb201cc5910b121142000c03901fe028400086ae84a304d426341b584a2246209cc1b5027109761ec84be847f08fc46e8a5509f6297a12dc6350325094e0e081d684a313e448b424b8b0a15fc01f804508ad090630c861d131d08fe11f850511a508fe28082c8847b29145158a37147e1364467422f845e30c211bc237047726d43ee88dc846f08dc1a58357116d08de4c98351116508a63fe8229069e0d2c497421f9272228c1ab892c842b0d2c1d34213938a2632107c4fd1219039e44e835911bd02ce49383591155029e05980a701cd079e20581e6841b0c545a78a0b0b7d081e10389f709ce27aa103c4e509d227b208cc213041e0902013c119079e1244013420599f6106c35f42038a5a188430542018a520a4c1448b570a810296007838d1a8212a204cc467014901e603c809883fb06e40db81e883f719bc23887f70d81011e30b80468027004c39a40e1802603820fbc0131a3907b6009870a83d3004c31741e7802608120f1c013080507860098d2a83bf004c47b41dd80262dca0e6c01304f5072e0098bb2837b004c47141ab802611e20d4c0130ead069600987688343004c3ac40238026008a036c01300d9067e0098cc0833717f433241998c261e220cbc0130c060a0413f82230571065600983ed1a3d064e33985ea806719bc01941918b3e18a20c1c6150ad105de339821e82eb18542b341738c32153a0b7c59f191105b618f882282d70c7c4094149863e0a9209dc31f0555049e18f82a68227064c5304111825e04c4334410f84ce0c4468b41038c6a0b32080c31f1a6d03f62e68d1a81f31844542404d80560132079c01307e208543dc40ef8c3e1a4a076c8810f420d643ea40eb8902036c08986fc818317b42f984ae817301140208475184d02de0c1817f187d029e0e886bb08c616b41fe85cd0a6214bc0028ad3072a114422a8b43014d02ce00981d10d76085423185cd07fa1bcc226834101960f9466885f10c0a17e42e584c30e06)) (q (ReplayFast.packedGroup 6 0x1d438380830426146c6118c7906da27f44ff8a07140a27bc3df84730c6e1a043a9878304e22052041c5af032e205203cc0d100f1020603480750e0e02ac109851b18f2308c653836d13ea27f44ff8a07140a12641fd85c30c6e11cc34286810eaa1d4c3b0878304322192034c08300d21dd4352820680d3020c0408075010e1a0c055809509ca01a415c409580ea021c04080ab0a36329463b808d0c9616b420880830eee328c234809513fa27d404c81cf14060f141d88ca0813311a43da809702ee17740888178812b1a9452440878156084a041c8ef14e6294c52e84f9140a020403a80ab0a360d8c63b40818d0e0d74502407580ea02045cc8c7481032e5c04089e1067629ca040cb970d4a01a42728a4880eb0d745cb40698d4a297a031cc450312315a025c5af081100b62e684630aa90076002841f08322a6200dc005072a025c1514017852a292200ac5cd08ad004e00283d707963032008c86110e60e64426400b801600440b3809a801713040088bc1000a1644302852d0b02190c17c800b10f22184312887309ea16741cc884d0b66118c42a817510de005400b806880170204008816703da13045e0852d0986190c17c807511de002c00e869d184a004c0ed8709063a0c64352801b13f100760f684c10c86130c5e0807511de00142f884a3093e018c60280cb0656033c5688c13153e106c01640138c861a74025400b800a18142ff852d0b0214bc29885f106b60074193832303420c1c3318bc903ae004c5c688d501062dc4058803b16a20f0400583cb18090206070801080eb16442c085f100ea2d0c04040758b1216042f081e70bc901a607681ec80c713d42c485810bc2179432f88d5012a34c45c788ef15a20664591817d16a1012e008820303b5007632f877a802b143419740118022012c00880170296005200dc90112d227bc03a8a00802f142c47240158982130c00d8017003a2e5c00a86a50475007626084c30036005c00a89e11a8e281200bc1a1103620041a387d4802b004400d84c30982143405c8151010d004600883210022190c189801513f218c40f58a48802b00441898643002a21e441b81eb0f59005600d84c10986190c0bb81eb096a005400b8011062607643528011002a0c4c25a80170322076200bc2f911ba297c539825b124611c4272861514661f243cc873909060e5400e8a690732288c2d6846307fa087c1024015827e0046081864303d6005c00d84c30982004400a8a49148e1a941254015802a005c29084f505f2018c43c886f0c5a01dc42640638982130c00d8015002e0044290849f093605dc199831f0b9a130c32184c100320cac06582890c15005e00a85170451005608186430d3a006c26184c1041e004400a80630141005600a801702a5018e26084c30036083c008806309c20982031c20f0982130c00d801103c20be4321869d0982130c00d817700220264199831f0102018c03481fb0d4a0c92107c6430d3a006c26184c10172028426084c3003602e4321869d02ce0984107826503c3173400c84c30c8613040bb8333063e032c19581e084c3130c32184c105b623bc0bb8333063e0cac0678260841f190c34e820f04cb21e444086a5106d083e321869d0036130c26082f902ee0ccc04c831f0102018c03481fb0676083a130c5ad162202542ef4069863e006432180690ad6127414d420f903627644f0817706bd07ee4f18a5f110229cc5368a3302ee248c10e85a5092a1f2205cc3790c7a0682008c26d04d60042043c6430a1a02e4043817784ca09a4036408788ea05dc199401b810e006a0f3c46b097505de0f3832e81430284524401b82ee012c00d4191868a236a019c33913c5006e0c8801b006607ea0c8c1770296064200dc01b0066230c503817706a2171a0bbc20f0642006c019820f02ee07640fdc34503f505de52482f90642297c25a847114e6237430a84e504b628cc35d817684b7139430a847109fe1e5c0ba87530b3a1ce45348483072a0072125c8bf06a22702107c1910066006c21e8345067622da101c1d903f61a941a889e083f71a9446d41d984de230a0ccc2ab11790646019801b140e278c19c88dc814318c44fc409985da24042d28a04806704fc08180a1006618c45244033828200ca041c54d03d100ce0198083014102562d6856d03d211ac04a833481071a9440e40498b5a020a019c01b098613040248a330d76190c17c85cd0a2a026401985e10b5e092c199806d063e0b7c3314099813216142a64033806622640f440498986190c26082f9096a29cc4f18a5f0c2a1394238804902ef288c2d186890f321ce42418395073200745344049910216b42fb8a6d0a5606442f3846b00da254c0bb8a690c4201220bbc1990b3a05dc3cd41918ada29a40cc859d0f3605660bb8952828b0b7c036410382ce1352050c0a100362e42050ca070037006c043c64303d5012665a82e6806715b42ba855703d2223428c88508037006c2f3865f070606cc07681fc80370c4c193832309ee0be422c801b0092021c05085cd0cd6051466f88ef020625e44898a1313a6290c522821d0b7a00ca081c10302b223b448e891f123209d429481990c6a064c3cc41598ce2169410e87c90f361e6439481590322296453183f70a560b620c8c07507321d344c0415992e2287450c8a1f04ea) (q (ReplayFast.packedGroup 6 0x14bc2988513180a0f2c01e80710c9600ac32f8bc902420b540ff81a70dfe05ec5c6884f056a2c8a017cb5106e62e9a012c52716a22f2457d8b71021201c40324007800e1d1200ac1f503e62e52003c025000e04bc00a81cb006200141ca85910b020574217815f0bf214b400881ed01c2042c0014025800e0a840978005072a14b42c0852f0a6614c40af80e315be0a141048015054a03bc0ae801103da008c477806f18262dc454f8bdf171a106c012401582c2001e00a8007005e005400381790a5a17e42f886610bba160425b8533001a036405080370036174a01bc5930c0e160409d824305ee005a017c5f90be219842ee8581096e00141ca85910a5a058c217801103da23bc60d8afb08fe07442c98581048a1dac48940158b0200bc02d80070bf217c433085dd166a14b43eb855702ca2a0c0d185930b0214cc0b38b3d048e00541b582310ba611ac01b87b1033d0286574812501b62c5200ac5910a6614c427982a903ba005402b805108d9016e2c0805b005f059c01740378c0e04ec29780a1029604fc0fb84f3106600dc03e862d106220ac26c883c80b7001c2fc85f10cc214cc29681650bba164c2c08167048e174c3eb82170aae01c40df800500560e5406f84ed08d61aec02d813d006204a409580cf06b6203436381910361033e303813b0b261604123819917b6033c69e890083330014297819903ee0384050880b0479037e002852d0a6614c4008801d83ba13ca003c005072a073c00382a501b206d400e8a1308f6120457c40d9800a14b400881ed0c9616040b180df01de036447781d5183502c604d88ee800f02c416e84f7000a0e542c8852d0b02059c0b2842b000e092400881f7002d02c600283950b2214b42c0816702ca10ac0de800706da02c2095c12b000906c63258005005606c436386e3107e1fc45b781f11711001e0e7864b000a2f6c5eb8a8f000e2ba20eac74715f50286303813b0b2614b42c08243084a0afc47880a105220da40d141258c9600145ed874715d1045e0928117169906f60e7864b000a2d345a481bd15b90746296853317aa0cb42e941cf800a0f4c1ea8c0e837f2ffc60841bd800e2a0a0dac64b000a306c6098afb000e2a7a0d1c005072a211a0c8c1910e0906660028861033221aa092c12502462ce20ccc47f17d106460fc81f316b504362a380210219061667284cc8303151c439855910e905de02b80550b95054e2c485810bc20e0c3d585e4829f17342238d190bc905161a9834d132504ae1e583d51801047628e8d2d0a41046e0a7802281ff03fc2a341198b0e1172088c28f05660ac462c410f851a0b3c63141098212048408d410998e6047462640f1895601140de40d18a8e008442d885f01a1039e26184c100d903961d0843081a30f6435a40c38912123200ac03f008a005205dc257043608d205ac5a50f0902be07281a2811f16840e481d10d76155c12a84610809022e0348b970cf2334a041c5850b1a177a034c953132a281a024c6070db604ea01bc89f118a0c344564027809206141f58454801f196c32b860a800716c411480030296020a001c22900d204441ad813f0116329c63c8cb10246000c0078411004e05740848c3718d602ec0d886e10fea023c115817f0255009e653813f02f2025c09580c705e9000e6588c79024604fc1ad828504f2054c0ae8109186e31ac00180bb0c960b740d88149193a1b8c0df8d09191a0ad4168400f996231e40918147027e0d6c01b815d021230dc63580bb03621b8437187f5107e009c6568109186e31e465380c30256039c69c8af31926003c14f8231181632aa01bccb118f2048c0bc8c79027e0d6c0638c4b016a06c437286fb006e0d6c115810f04ce06fc6498c8d049e097a045c229029604fc1698229027e051c088814b0116057408480d119d602bc0a2831081a31dd412983590579030e1118510811708a409f8069029604441ad817902ee04646528c7718a211f40458ca301a20b4c51b80f118ca0c4424880ad088a3282045c12301860f6404581b1162e1b8437187d9107e2bbc12e8c6505962d1c64c4177845201a40a9c27910a6000a08cc229027e052c08c8b0d02a629cc09583590599054e186898109ca25e20a2c687064904ae46d88a1061a22ba08cc1790452052c04b88ee82230b1411440ff92a61a8c4a8404f809e0e1200bc0ff002e0c3447940ff9312258418288ec802f248418089e08007151c3228016800303fc00086af0d8a000c55840cf819e32041178c8e81db09b407640f186fe04ac07240ed87fa1734102826b01e21142073c17b02120602007c00f05761df2027c2670b5e013c123811904420752067c0cf185e08cc63f40cf846208b461640cb8c2a184c30b897a8167032c06780b3061a039a067c303060a0d4444d40cb819622e41ac893681970d442dc40b9803623ba058ca0113f20e644f7406980d202c415685470d4e16fa058c9f9055a1912050c91505fa2752034c0690296028405880b913c622dc1ac893481730ce419d88dc816301a42db89c30692265a055c6a30a8d02860a0806881330b840a2409583d21982040c57505be19a203ac46b08d201b2034c06900ea02041628ca7010704fc11f408180d201d40408083010e0db41628c78810f281c4cb83551275020e4b581b506162222040c08100d2) (ReplayFast.packedGroup 6 0x346273830300a1033650a80cd019f02a451440cd84ea0c0c14c40cb931602f4065874f0c722922065c4d1142a02a4514859d0f3e00c205eca230092248c4c581c902dd02e65248a2308821d7c05ac74f0c7102c623884e3073205cc08f848281530cc415780208143138420388ee80df0464050865480a701bc029404580de0112007c06f001d0046037801080b701bc02d40a180de09ea04ec06f01cd02560378094813301bc04c400380de000a03ac06f00e9026e03781fc800f01bc003409180de0652046c06f01e5021603781e880ff01bc0ef407d80de073203dc06f035101e603781a4804701bc011406d80de01b2038c19f00df01bc038813f15d61f52038c0210d322202037c05500be1f541ac888080d7040c5a74065997a350a021c04313d20bec50640618086264200ac67709e2081401b8463014e160c00a405f8d32008202ac0210d32015202bc5a30581015646e82771165014e18e805304461d740e0864880a7025c18e82230b76078c2da87b50286051c01185d701c901062d2804080a3168c06586888043151c0108048809b19bc05a40498092274c4a2813f119e0d4c4d1404b829613ca024c9a3068e251201dc6430075011618f864305ba222c33184c303d1010e24b89c90612259a020c30b02e900c630a827506061a2402c87950af60a5a007c643035600c2000c001001d00b6000802c807f000403c403d8002012a01dc0010ab900e6000807e806f00042cd4035800203f2018c00102d500be00085d4805700043b1401d8002182a00dc6a504dd005600085cd0b0e166400a40178b0e163c2ef4015829e1142009c30f02d900465b2811a801b17d40cd4009813a0402003c5af032d001630d82008003001c000805700a6133c00b80018022026c004801103da00040028395007a23ba004c009002200c40008135000e17e42c485810136177c2f083ed03421a6c0464009800200440028395007a0044003852d0a5e00dc00081550022306c57d811f001a2a7c00380050022306c1ea8009065100360ab80008013106c60985dd0f5619d41058ba7179207bc10880bd06de00ba000c0070a5e0034021804502ee000442b887480030034003852d0a5e0604003800d02ee01140098041001201440218035007e015c008800500560e542c88c2916562b6400e811502fa00042198cb302d2340a000c00702ee0104595803f15b205f408a804317260044614804500260024029803500aa00140158ac7154e05a40d3800106b60ad41778bce801b00440038005072a14b42c08533001a00e401d82a507da006c5fa804910d2133c56e80150a8a04dc2408b5901521cc45cf897a8093004401d8005072a003415283ed082200e4003852d0a5e04340388007000a21a42678015025a2c04595848118f603ac6158bbd181900ee01d80070a5a14bc086403b807200340088007098a01844348015007630641d18509016100ee003800508320ca2017c011171a00ec5d380050056098c3e8822b0ed62af4017403980220034003852d0a5e21a400a8037821a30a200ac0070ee50036003852f0a5a04340068011000a00ac29685810a5e30a45ac8c2100e20f5423d81231486217c0f68a3f0fc6291c47780b909ce2c3400a8d030d6a013427d8487181a0e3c61540158a5a14cc0f781c503a62dd2006c011000e00141ca852f0a62003420882a508d208142ee87ab04160f0408b80370a8e00845228a2b002a0e1c02683b100e20e6c5a64015980219445dd400d8022001c00687ab0136151c18a8011183619445e4400d801a1f8c18a400d800e0044194852f0a5a14c45a88c1b182601c4091800d15a60f942a884870f2601ec5c6801501a100360088005000e151c010841b153e17e43028039146e003425740398022001420d8a9f001a033200ec03f008a00e40088005072a0a94003817718322b6420c80f710890046008800700a6015c2678011002f001c0bb8045008214b4297807d10d60604083401182c2056c2c085f102ce1a340b3801d00be07dc2c485f90d42001c04682670022012400b405f800e054c00e80070a5a1f142c485f90d42076c002808d05d213c40f289fb073227c200ec16706ce00141ca8165003a136c07084550239016e06b83ed03bd00de00a8b7703fe2de2018c00707e221a42e540118b1217e435081db0d2e2f82003c591006200141ca8581006e001c2178010800f055c003403d82ae0a8a01bc15b000d00c600380310bf217c401b813500be016c003803d006e04d42fc85810be21a3446a866280b7001c01880d50b121604099809100b60fb40d285e080b7001c099803101aa024439740318062001c3a880f30f1900f60038037026a002c042878d006e002c00383f104a100de3978007006217e42f8827b0cc900c62fc85f10cca1d4400385f101a617e40998094805f2e9c5c6824f15a100462968010800f17e400385890d36181c2c9802585ee08a200ec5330a620072003c15f005e059c003800b0bf217c4012827d0bba198c1f682c2804b00bc003800b0bf216242c085f100d6009433181370586017c5d4402582ce001c005806b0b0212dc01782390cbe07b44778a7916a200941b88bc8805f059c0178005072a058c151402f800e002c0b3806b0b0212dc18a8167174e001c0058b510b12160401785e1000a)))) (q (q (ReplayFast.packedGroup 6 0x8e13f8022808b0cfc02c403982f6324462e82a7031606ec0648c4680230044032400f8632003a018c5e900ee28f200fc35706a6238200ec08500a500661a580588023004c0dc81350089002e01c809f00620074051803900160fb406a8099026a01b417186590cba00640088477027e007a008c011011500c600e803907da019c584401d8072035409a83ed163e01c45848d2d006201a41a9801c807301cc09a8039005a179a01cc073007201ac26080790bcd01ae01c8067836601aa01cc06700720b5c01c8b090026339201cc1b300e6179c03f857f007101fe03985e701a601fc1f4808f00ce10dc01f81410426146c01481570591023e03985e70b5a034c03f8ba907d2023a033c69900ce06cc4124073842e01cc32f84cb1a5a06e416b408f82e20eaa046c19d0fd90226635817f18f101f603e86a51245020631180890d32020418586a5062e248a044c69906120216352898a810709a404940818d4a01f417f89e280fb1aa434c854680eb052c014403f93de288c352803e808b027c022818480e70fc409b806c80d7028c16b401d803a03fa034c01d19dd00c600e803080c30074477405b803a281202cc01d1365014e00e898880a30074539404f803a24c2026c01d137d012e00e89e0807f0074510403b803a2542017c01d12ad00a600e84f280470a04011401d80d60082000c0210002003e17080f502d900060078081001e09e418f867d0002190c03d803b003a11dc03a867d028e2a4c017808508ce103a000c00111ca01d45a7800f00520b7409f8b1f007d00a600088e5001e05b402580d50051012e00780850cd1000613c831f0cfa000403684650096137400e863f02a2148a000c27908ce035c02584dd0002052417b83170b1e089466f81d280971a6428d400184f219f4000865505ed003e13c800f024e016c025865f0caa1e42025c279001e049c09b8c06801f04c4603813107da1e445b28227001e131a022c0850bcd00f60ab803c807f012c001403d84460bc200bc017004100e62ef85af049900ae05685cd0055005e34c8016804b0c4c012402d80263482012c37d00260dfa00bc013002e0dfc1898228802f09b40388573004a005c04182e506ea08a45b282f70bea17f430480e9012a0e4c0a38022804b09b403882e505ba0dd4012801904d6099c27b8013012211942ed85d700ea000c01c803f009600a401680af0f1e00f4059831a807b0c4402a402982c2000a012c01904d6099c13684f700260114321809d00520dd403882e50ae602542fd80250bb6175c03a83e1007e32ec06087a5005b0aa40bc40258c8609b4135809d00520b9404a85f500e215cc1ba8017004900a6135826d013a004c334808506fe00a40af810480530dfc189823680270dec1358021005a004c1bc81b70366026c014801705ee24bc0a28054806326cc05589b480270554009402980fa02443344013836603741bd8379007a00c4069802900261fcc02a835706a60834133826b009e0134413404f9256255c18688e0809b06dc0a5815b00da0474087846501da028201ec03101ba0442018cce3198e2d942e78215047500b600685f50bfa0234331402980520d2402a4029926a0d4c02a4015831a063c61d4011829a0042002c535000a00c401e80150a6a0014018803d005a29244c58a7313c61674014402d87fa16b433e802d08c616b42c18d0f02ca115201ec13f000a00c40288069131629cc4f185e30ef200f449140438ade281a01ec21d011d00c60028051000a2924021803d009a14d41208a730b3a1a2417c80591246014c04b80310366013a02cc8871315013e133804e809b29cc294859d009a0164487805313a226841a3894280b31e6c491805302b2278a026c79b0a5228cc1fd804d12a500f652480430079014627884d50b7d010e27084e50b7e1354539403d9492001401e806b0b7d00f64c584d10a0e25f4355879d0a6a0904539859d0d12221c18189e300a6248a018c04300c100a62728030800b292405e8005015229ca002c005131611c427186390732186c29a87550ea61aac0d787390f3a11bc242829300a1001601480bd0172262c4e68073000a14dc03984710c3614a433980a9145200f43a986ab0f3a1a2418489f3133a09cc07c886d144e28942d782670bed00f60548a2900e6088c33e808913e60c2409f88cb0b16016450783f30079022603982230cfa155c09f88cb0b16283c13381ad007901ce27280ce800b00a44e68471017a02e42ab898b0c3614a433980050e761cdc39c81af0e9e1e640398541015228a4344828701121cf2039c57909ad001623885570c3614a43398485015228a42ce80730a821d7c38d874f0f321a240028089827e26744658b4b0c76162c50b8a25077a283a039c0a914521674238861b090a120c111867d0a520a4c14586890f32064c315807307e60fec01e8a0e80e702a4514859d0d121e543a78799063a11c429a85290ce6134426984f50186285c05284f3193d00a605e80b91316186c26880cb0a7202d43ca8029142a02a4514879f06061a22014c0b50f2a1cdc39380b9019614ec4c581c70a7200a413a80bd0456186c29a83f701a2292423884e3084605cc0588483084202fc14983dd019a1ac43fa808900e61c42066c0a9112d02d652480b51445032e06580bd13161d7c066846f1491) (ReplayFast.packedGroup 4 0x12a002c547000a00360068055008a016a006c01b00a9001602f80490c8601540288a5f140e0ce404089e30cfa001c03e85a5030628cc002831f04f201ec01b80570025001602f80510092020427287c90f361b2c2d2800514d201740e180bb12a5002e00582288007007c00184c90029000e00f801111ca000c00b87da800708fc0248055002600a400182f90632003400e861d068a297c0188050803f017c28f40178cfa1bcc01a80c7004d00560318054802304fc008813f002a213c02a86990cfa147c11f80a700ea01840444015827e1a6465e8011109e02b4034400d940e016c4fe8969008e27fa003c0210d3204fc111831d0106008402a86490bea17f40038521002a02b400681390fda018a00ac223063a020c0a187bd1a860154111831d010600ac031401380be288c34a803f167e002e1898017004a06cc00a801300be0ddc005806f16ca0bdc04685fd0c12051c0a5802300b2147a00ac0dd004a06cc02a801300be0ddc037803d101e044c033802f003e0c3400a402f809e01341a9802e809f0d641ab804e80c70194031406980aa08fc28f8062805716bc33e802a80cf05ec163895d06a624aa031c0b700c5005600a8c650312312200bc017070101960c68187031e30e200fc01f11e9016607884af07761482029c6a512a5)) (q (ReplayFast.packedGroup 2 0x4fc4f1400180be151c002823f0a3e005400380110006003443f805114be21ec5038a5500fa0204000898b0c2e17a4009804900be014402080171465000604080550a8e0c6400780010012328c6328ca5005a00e406283d901f6096430080411a5d005602f8055002a00cc5034015802a1a945c840158032) (q (ReplayFast.packedGroup 1 0x1a941a989b48007017c02883430075000602f82d70c960004001805f05e6022a001c003027e270a001c0030d4a04fc025400380be000c02f80428007) (ReplayFast.packedGroup 0 0x17c005805f010e017c00180530002050402f80550006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19618 : (runProg 6 (evenMask 217) (s19618,get4 s19618 0) p19618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h31 h48 h64 h77 h78 h87 h91 h106 h112 h120
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19618 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R Z5632 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6634,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z4672 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z5962,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z7526,Z2154,Z2154⟩,(R u64 Z3171 64)⟩,⟨⟨Z515,(R (R Z5120 u48 48) u112 112),Z515,Z515⟩,⟨Z1505,Z6162,Z1505,Z1505⟩,Z2417,Z3566⟩,⟨⟨Z712,(R (R Z5390 u48 48) u112 112),Z712,Z712⟩,⟨(R (R Z1656 u95 95) u128 128),Z6422,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u117 Z2738 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4404,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R Z5691 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z6682,Z1945,Z1945⟩,(R u121 Z2974 121)⟩,⟨⟨Z303,(R (R Z4914 u48 48) u112 112),Z303,Z303⟩,⟨Z1328,Z6016,Z1328,Z1328⟩,⟨Z2221,Z7751,Z2221,Z2221⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z563 4),(R (R Z5176 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1536 78),Z6214,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2451 u112 112),Z3647⟩,⟨⟨Z749,(R Z5463 u91 91),Z749,Z749⟩,⟨Z1744,Z6470,Z1744,Z1744⟩,(R u53 Z2760 53),(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4466,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R Z5762 u106 106),Z1123,Z1123⟩,⟨Z2002,Z6936,Z2002,Z2002⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z351 4),Z4983,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z6070,Z1394,Z1394⟩,Z2276,Z3382⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R (R Z5261 u48 48) u87 87) u112 112),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u31 Z1561 31),Z6318,(R u31 Z1561 31),(R u31 Z1561 31)⟩,Z2585,Z3719⟩,⟨⟨(R u65 Z845 65),(R Z5511 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z6512,Z1814,Z1814⟩,(R u53 Z2819 53),(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1207 u56 56),Z5837,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7243,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z5072 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1436,Z6114,Z1436,Z1436⟩,Z2348,Z3470⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R (R Z5333 u48 48) u112 112),(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u64 (R u31 Z1615 31) 64),Z6364,(R u64 (R u31 Z1615 31) 64),(R u64 (R u31 Z1615 31) 64)⟩,Z2690,Z3778⟩,⟨⟨Z941,(R (R Z5570 u48 48) u112 112),Z941,Z941⟩,⟨(R u68 Z1851 68),Z6558,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R u120 Z2907 120) u128 128),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4352 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z5641,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6642,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z249 u14 14),Z4688,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1294,Z5978,Z1294,Z1294⟩,⟨Z2190,Z7608,Z2190,Z2190⟩,Z3183⟩,⟨⟨Z541,(R (R Z5131 u48 48) u112 112),Z541,Z541⟩,⟨Z1513,Z6180,Z1513,Z1513⟩,Z2438,Z3583⟩,⟨⟨(R u31 Z722 31),(R (R Z5401 u48 48) u112 112),(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u65 Z1689 65),Z6430,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2742 117),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u87 87),Z5707,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1972,Z6694,Z1972,Z1972⟩,(R u121 Z2981 121)⟩,⟨⟨Z329,(R Z4936 u87 87),Z329,Z329⟩,⟨Z1338,Z6030,Z1338,Z1338⟩,⟨Z2236,Z7805,Z2236,Z2236⟩,(R u64 Z3277 64)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1541,Z6224,Z1541,Z1541⟩,(R u57 (R u53 Z2512 53) 57),Z3675⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5476 u91 91),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1762 u106 106),Z6480,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 (R u117 Z2780 117) 120),Z4128⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4476 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1127,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1127,Z1127⟩,⟨Z2014,Z6998,Z2014,Z2014⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z4995 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1407,Z6078,Z1407,Z1407⟩,(R (R Z2291 u106 106) u112 112),Z3412⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u31 Z1565 31),Z6326,(R u31 Z1565 31),(R u31 Z1565 31)⟩,Z2623,Z3726⟩,⟨⟨Z882,Z5520,Z882,Z882⟩,⟨Z1818,Z6518,Z1818,Z1818⟩,(R u120 (R u117 Z2833 117) 120),(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4586 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u120 Z1224 120),(R (R Z5842 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z7279,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5078 u106 106),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1442 u91 91),Z6130,(R Z1442 u91 91),(R Z1442 u91 91)⟩,Z2365,Z3489⟩,⟨⟨(R u78 Z689 78),(R (R Z5345 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1620,Z6376,Z1620,Z1620⟩,Z2694,Z3784⟩,⟨⟨(R Z967 u91 91),Z5586,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),Z6604,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R u120 Z2911 120) u128 128),(R (R Z4286 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4374,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5663 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6656,Z1924,Z1924⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z263 78),Z4706,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1302,Z5998,Z1302,Z1302⟩,⟨Z2198,Z7649,Z2198,Z2198⟩,(R Z3208 u128 128)⟩,⟨⟨Z546,(R Z5148 u106 106),Z546,Z546⟩,⟨Z1528,Z6188,Z1528,Z1528⟩,Z2443,Z3596⟩,⟨⟨(R u77 Z732 77),Z5417,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u65 Z1700 65),Z6440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2747 117),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4436,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R (R Z5736 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1976,Z6843,Z1976,Z1976⟩,(R u57 Z3002 57)⟩,⟨⟨Z334,(R Z4952 u91 91),Z334,Z334⟩,⟨(R u31 Z1346 31),Z6044,(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2240,Z7843,Z2240,Z2240⟩,Z3352⟩,⟨⟨(R u68 Z587 68),(R (R Z5220 u87 87) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1546 78),Z6298,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u121 (R u117 Z2550 117) 121),Z3690⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R (R Z5491 u48 48) u91 91) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1782,Z6493,Z1782,Z1782⟩,(R u117 Z2784 117),(R Z4152 u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4512,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u31 Z1137 31),(R (R Z5797 u48 48) u112 112),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2026,Z7134,Z2026,Z2026⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z5022 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1417,Z6086,Z1417,Z1417⟩,Z2295,Z3420⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u31 Z1569 31),Z6334,(R u31 Z1569 31),(R u31 Z1569 31)⟩,Z2649,Z3735⟩,⟨⟨Z911,Z5541,Z911,Z911⟩,⟨(R u4 Z1828 4),Z6538,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2844 117),(R Z4220 u87 87)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4650 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,(R (R Z5851 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z7439,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z466 u14 14),Z5086,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1446,Z6142,Z1446,Z1446⟩,(R u78 Z2394 78),Z3505⟩,⟨⟨(R u78 Z693 78),(R (R Z5356 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u64 Z1625 64),Z6386,(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2707,Z3799⟩,⟨⟨(R u4 Z973 4),Z5595,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6612,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2932 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4394 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5680 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1935,Z6666,Z1935,Z1935⟩,(R u57 Z2954 57)⟩,⟨⟨Z277,Z4732,Z277,Z277⟩,⟨Z1313,Z6006,Z1313,Z1313⟩,⟨Z2215,Z7694,Z2215,Z2215⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z5165 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),Z6202,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2447,Z3637⟩,⟨⟨Z740,(R (R (R Z5447 u48 48) u91 91) u112 112),Z740,Z740⟩,⟨Z1729,Z6456,Z1729,Z1729⟩,(R u117 Z2751 117),Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4446,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R Z5755 u106 106),Z1113,Z1113⟩,⟨Z1983,Z6902,Z1983,Z1983⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z341 4),Z4977,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u31 Z1353 31),Z6054,(R u31 Z1353 31),(R u31 Z1353 31)⟩,(R Z2264 u48 48),Z3359⟩,⟨⟨Z595,(R Z5234 u87 87),Z595,Z595⟩,⟨(R u31 Z1556 31),Z6306,(R u31 Z1556 31),(R u31 Z1556 31)⟩,Z2573,Z3710⟩,⟨⟨(R u78 Z798 78),(R Z5496 u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1790,Z6504,Z1790,Z1790⟩,(R u117 Z2788 117),Z4168⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4558 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1193,(R (R Z5817 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2030,Z7217,Z2030,Z2030⟩,Z3088⟩,⟨⟨Z387,(R (R Z5039 u48 48) u112 112),Z387,Z387⟩,⟨Z1431,Z6094,Z1431,Z1431⟩,(R Z2321 u13 13),Z3427⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z5317 u91 91) u106 106),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨(R u31 Z1573 31),Z6342,(R u31 Z1573 31),(R u31 Z1573 31)⟩,Z2668,Z3741⟩,⟨⟨Z916,(R (R Z5559 u48 48) u112 112),Z916,Z916⟩,⟨(R u4 Z1836 4),Z6548,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2897 120),(R Z4236 u87 87)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4668 u48 48) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z5939,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z7483,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z493,(R (R Z5108 u48 48) u112 112),Z493,Z493⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,Z2413,Z3546⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1646,Z6406,Z1646,Z1646⟩,(R u53 Z2724 53),Z3809⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5610 u48 48) u106 106) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),Z6620,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u121 Z2936 121),(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4346 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R (R Z5633 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6636,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4674,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R Z1282 u91 91),Z5970,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2157,Z7542,Z2157,Z2157⟩,(R u64 Z3172 64)⟩,⟨⟨Z517,Z5121,Z517,Z517⟩,⟨Z1507,Z6174,Z1507,Z1507⟩,Z2418,Z3568⟩,⟨⟨(R u31 Z713 31),Z5396,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6424,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R u117 Z2739 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4414,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z5692 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,Z6689,Z1949,Z1949⟩,(R u121 Z2976 121)⟩,⟨⟨Z306,(R Z4923 u87 87),Z306,Z306⟩,⟨Z1335,Z6018,Z1335,Z1335⟩,⟨Z2222,Z7756,Z2222,Z2222⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5177 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1538 78),Z6218,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R Z2452 u112 112),Z3649⟩,⟨⟨(R Z756 u95 95),(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1750,Z6474,Z1750,Z1750⟩,(R u53 Z2761 53),Z4104⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4468,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1124,Z1124⟩,⟨Z2008,Z6942,Z2008,Z2008⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z4984 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1395,Z6072,Z1395,Z1395⟩,Z2278,Z3384⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z5267 u87 87),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u31 Z1562 31),Z6320,(R u31 Z1562 31),(R u31 Z1562 31)⟩,Z2607,Z3721⟩,⟨⟨Z864,(R (R Z5514 u48 48) u112 112),Z864,Z864⟩,⟨Z1815,Z6513,Z1815,Z1815⟩,(R u53 Z2820 53),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4566 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u56 56),(R (R Z5838 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u120 Z2059 120),Z7244,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5074,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1438,Z6118,Z1438,Z1438⟩,Z2353,Z3471⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z5334,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u64 (R u31 Z1616 31) 64),Z6370,(R u64 (R u31 Z1616 31) 64),(R u64 (R u31 Z1616 31) 64)⟩,(R Z2691 u56 56),Z3780⟩,⟨⟨Z942,(R (R Z5571 u48 48) u112 112),Z942,Z942⟩,⟨(R u68 Z1853 68),Z6562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2908 120),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4366 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z5642,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6644,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z250 u14 14),Z4690,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1296,Z5982,Z1296,Z1296⟩,⟨Z2194,Z7623,Z2194,Z2194⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z543 u91 91),Z5137,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1515,Z6182,Z1515,Z1515⟩,Z2439,Z3585⟩,⟨⟨Z723,(R (R Z5402 u48 48) u112 112),Z723,Z723⟩,⟨(R u65 Z1692 65),Z6432,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2743 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4428,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1076,Z1076⟩,⟨Z1973,Z6702,Z1973,Z1973⟩,Z2999⟩,⟨⟨(R Z330 u87 87),Z4938,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1339,Z6034,Z1339,Z1339⟩,⟨Z2237,Z7812,Z2237,Z2237⟩,Z3337⟩,⟨⟨(R u68 Z580 68),(R Z5207 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1542 78),Z6226,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u57 (R u53 Z2518 53) 57),Z3677⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R (R Z5481 u48 48) u91 91) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1763 u106 106),Z6482,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u120 (R u117 Z2781 117) 120),Z4136⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4486 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1128,(R Z5777 u106 106),Z1128,Z1128⟩,⟨Z2021,Z7031,Z2021,Z2021⟩,Z3052⟩,⟨⟨(R u68 Z366 68),Z5001,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,Z6080,Z1409,Z1409⟩,(R Z2292 u106 106),Z3413⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u31 Z1566 31),Z6328,(R u31 Z1566 31),(R u31 Z1566 31)⟩,Z2634,Z3727⟩,⟨⟨Z885,(R (R Z5525 u48 48) u112 112),Z885,Z885⟩,⟨(R u4 Z1822 4),Z6520,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4212 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4596 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 Z1226 120),(R (R Z5845 u48 48) u112 112),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u120 Z2072 120),Z7287,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3104 u128 128)⟩,⟨⟨Z440,Z5080,Z440,Z440⟩,⟨(R Z1443 u91 91),Z6132,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2382,Z3493⟩,⟨⟨(R u78 Z690 78),Z5346,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u64 Z1621 64),Z6378,(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u120 Z2697 120),Z3786⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5588 u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u68 Z1860 68),Z6606,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2929 57),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1929,Z6658,Z1929,Z1929⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z268 78),Z4708,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1305,Z6000,Z1305,Z1305⟩,⟨Z2207,Z7682,Z2207,Z2207⟩,Z3209⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5150 u48 48) u106 106) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1529 78),Z6192,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2444,Z3613⟩,⟨⟨(R u77 Z733 77),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1706,Z6442,Z1706,Z1706⟩,(R u117 Z2748 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4440,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z5737 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1977,Z6860,Z1977,Z1977⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u31 Z1347 31),Z6046,(R u31 Z1347 31),(R u31 Z1347 31)⟩,Z2241,Z3353⟩,⟨⟨(R u68 Z589 68),(R (R Z5221 u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1548,Z6300,Z1548,Z1548⟩,(R u121 (R u117 Z2551 117) 121),Z3691⟩,⟨⟨(R u78 Z787 78),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1787,Z6494,Z1787,Z1787⟩,(R u117 Z2785 117),(R (R Z4162 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4520,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u31 Z1146 31),(R (R Z5800 u48 48) u112 112),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2027,Z7192,Z2027,Z2027⟩,Z3072⟩,⟨⟨(R u68 Z377 68),(R (R Z5029 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1418,Z6088,Z1418,Z1418⟩,Z2316,Z3422⟩,⟨⟨(R u77 Z651 77),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u31 Z1570 31),Z6336,(R u31 Z1570 31),(R u31 Z1570 31)⟩,Z2660,Z3737⟩,⟨⟨Z913,(R (R (R Z5544 u48 48) u106 106) u112 112),Z913,Z913⟩,⟨(R u4 Z1831 4),Z6540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2846 117),(R (R (R Z4226 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4652 u48 48) u112 112),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1239 57),(R (R Z5852 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z7440,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z472 78),Z5087,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z6144,Z1447,Z1447⟩,(R (R Z2395 u106 106) u112 112),Z3530⟩,⟨⟨(R u78 Z694 78),Z5362,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u64 Z1626 64),Z6392,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u120 Z2709 120),Z3801⟩,⟨⟨(R u4 Z976 4),Z5597,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,(R u121 Z2933 121),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4396 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z5686,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,Z6674,Z1937,Z1937⟩,(R u57 Z2955 57)⟩,⟨⟨Z289,Z4905,Z289,Z289⟩,⟨Z1315,Z6008,Z1315,Z1315⟩,⟨Z2216,Z7708,Z2216,Z2216⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z557 4),Z5171,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,Z6206,Z1533,Z1533⟩,(R Z2448 u112 112),Z3641⟩,⟨⟨(R u77 Z742 77),(R Z5449 u91 91),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1734,Z6462,Z1734,Z1734⟩,(R u117 Z2752 117),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4448,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z5756 u106 106),Z1114,Z1114⟩,⟨Z1984,Z6907,Z1984,Z1984⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z345 4),Z4978,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1355,Z6058,Z1355,Z1355⟩,Z2266,Z3373⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u31 Z1557 31),Z6308,(R u31 Z1557 31),(R u31 Z1557 31)⟩,Z2576,Z3712⟩,⟨⟨(R Z809 u112 112),(R Z5498 u91 91),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1802,Z6506,Z1802,Z1802⟩,(R u117 Z2789 117),Z4184⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1203,(R (R Z5818 u48 48) u112 112),Z1203,Z1203⟩,⟨(R Z2052 u48 48),Z7223,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3093⟩,⟨⟨(R u1 Z389 1),(R (R Z5040 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1432,Z6102,Z1432,Z1432⟩,(R u77 Z2325 77),Z3428⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨Z1606,Z6350,Z1606,Z1606⟩,Z2669,Z3756⟩,⟨⟨Z935,(R (R Z5566 u48 48) u112 112),Z935,Z935⟩,⟨(R u4 Z1837 4),Z6550,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2901 120),(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4669 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z5954,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2147,Z7491,Z2147,Z2147⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z500,Z5109,Z500,Z500⟩,⟨Z1501,Z6154,Z1501,Z1501⟩,Z2414,Z3548⟩,⟨⟨Z705,(R Z5376 u106 106),Z705,Z705⟩,⟨Z1649,Z6410,Z1649,Z1649⟩,(R u53 Z2735 53),Z3823⟩,⟨⟨(R u4 Z984 4),(R Z5614 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z6622,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2937 121),(R (R (R Z4341 u48 48) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4348 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R Z5636 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6638,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2942 121)⟩,⟨⟨Z228,Z4676,Z228,Z228⟩,⟨Z1288,Z5972,Z1288,Z1288⟩,⟨Z2161,Z7578,Z2161,Z2161⟩,(R u64 Z3173 64)⟩,⟨⟨Z526,Z5122,Z526,Z526⟩,⟨Z1509,Z6176,Z1509,Z1509⟩,Z2420,Z3570⟩,⟨⟨Z714,(R (R Z5397 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1658 u128 128),Z6426,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u117 Z2740 117),Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4416,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z5701,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6690,Z1961,Z1961⟩,(R u121 Z2977 121)⟩,⟨⟨Z316,(R (R (R Z4930 u48 48) u87 87) u112 112),Z316,Z316⟩,⟨Z1336,Z6020,Z1336,Z1336⟩,⟨Z2224,Z7760,Z2224,Z2224⟩,(R u64 Z3268 64)⟩,⟨⟨(R u4 Z566 4),Z5192,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1539,Z6220,Z1539,Z1539⟩,Z2453,Z3651⟩,⟨⟨Z766,(R (R Z5468 u91 91) u106 106),Z766,Z766⟩,⟨(R Z1760 u106 106),Z6476,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2762 53),(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4472,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1125,Z1125⟩,⟨Z2010,Z6943,Z2010,Z2010⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z353 4),Z4989,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,Z6074,Z1398,Z1398⟩,(R (R Z2289 u106 106) u112 112),Z3385⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u31 Z1563 31),Z6322,(R u31 Z1563 31),(R u31 Z1563 31)⟩,Z2608,Z3722⟩,⟨⟨Z877,Z5515,Z877,Z877⟩,⟨Z1816,Z6514,Z1816,Z1816⟩,(R u53 Z2821 53),(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4570 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u120 Z1221 120),(R (R Z5840 u48 48) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2062 120),Z7254,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5075,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1439,Z6122,Z1439,Z1439⟩,Z2354,Z3472⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z5338,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨Z1618,Z6372,Z1618,Z1618⟩,(R Z2692 u56 56),Z3782⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5575,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u68 Z1854 68),Z6564,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R u120 Z2909 120) u128 128),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4368 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z5652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6646,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z253 u14 14),Z4692,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1299,Z5986,Z1299,Z1299⟩,⟨Z2195,Z7627,Z2195,Z2195⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z544 u91 91),(R (R Z5141 u48 48) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1518,Z6184,Z1518,Z1518⟩,Z2440,Z3586⟩,⟨⟨(R u31 Z724 31),Z5406,(R u31 Z724 31),(R u31 Z724 31)⟩,⟨(R u65 Z1694 65),Z6434,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2744 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4430 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z5718 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1974,Z6801,Z1974,Z1974⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z332 u87 87),Z4939,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1340,Z6036,Z1340,Z1340⟩,⟨Z2238,Z7827,Z2238,Z2238⟩,Z3341⟩,⟨⟨(R u68 Z581 68),(R (R Z5208 u87 87) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1543 78),Z6294,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u121 (R u117 Z2538 117) 121),Z3684⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1764 u106 106),Z6484,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u120 (R u117 Z2782 117) 120),Z4140⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4488 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u31 Z1134 31),(R (R Z5789 u48 48) u112 112),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2024,Z7078,Z2024,Z2024⟩,(R u64 Z3069 64)⟩,⟨⟨(R u68 Z367 68),(R (R Z5005 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1410,Z6082,Z1410,Z1410⟩,(R Z2293 u112 112),Z3417⟩,⟨⟨(R u77 Z637 77),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u31 Z1567 31),Z6330,(R u31 Z1567 31),(R u31 Z1567 31)⟩,Z2635,Z3729⟩,⟨⟨Z888,Z5531,Z888,Z888⟩,⟨(R u4 Z1825 4),Z6524,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2835 117) 120),(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4620,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u120 Z1228 120),(R (R Z5846 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2078 u112 112),Z7424,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3105⟩,⟨⟨(R Z461 u14 14),(R (R Z5081 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1444 u91 91),Z6138,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u78 Z2383 78),Z3495⟩,⟨⟨(R u78 Z691 78),Z5350,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u64 Z1622 64),Z6380,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R u120 Z2703 120),Z3789⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5590,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u68 Z1862 68),Z6608,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2930 121),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4382 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5671 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z6660,Z1931,Z1931⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z269 78),Z4730,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1310,Z6002,Z1310,Z1310⟩,⟨Z2210,Z7689,Z2210,Z2210⟩,Z3211⟩,⟨⟨(R u4 Z551 4),(R Z5155 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1530,Z6194,Z1530,Z1530⟩,Z2445,Z3620⟩,⟨⟨Z736,(R Z5430 u91 91),Z736,Z736⟩,⟨Z1712,Z6450,Z1712,Z1712⟩,(R u117 Z2749 117),Z3873⟩⟩,⟨⟨⟨Z88,(R (R Z4442 u48 48) u112 112),Z88,Z88⟩,⟨Z1098,Z5738,Z1098,Z1098⟩,⟨Z1978,Z6871,Z1978,Z1978⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z339 4),(R Z4960 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z6050,Z1349,Z1349⟩,Z2242,Z3355⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u31 Z1554 31),Z6302,(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2560,Z3692⟩,⟨⟨Z790,(R (R (R Z5493 u48 48) u91 91) u112 112),Z790,Z790⟩,⟨Z1788,Z6496,Z1788,Z1788⟩,(R u117 Z2786 117),(R (R Z4163 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4528 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,(R (R Z5801 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2028,Z7198,Z2028,Z2028⟩,Z3076⟩,⟨⟨(R u68 Z378 68),(R (R Z5036 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1419,Z6090,Z1419,Z1419⟩,(R Z2318 u13 13),Z3424⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z5302 u87 87),(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u31 Z1571 31),Z6338,(R u31 Z1571 31),(R u31 Z1571 31)⟩,Z2661,Z3738⟩,⟨⟨Z914,(R Z5549 u106 106),Z914,Z914⟩,⟨(R u4 Z1833 4),Z6544,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 Z2891 120),(R (R (R Z4228 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4656 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z5854,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z7449,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1472 u13 13),Z6146,(R Z1472 u13 13),(R Z1472 u13 13)⟩,Z2401,Z3531⟩,⟨⟨(R u78 Z695 78),(R (R Z5366 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1643,Z6394,Z1643,Z1643⟩,(R u120 Z2710 120),Z3805⟩,⟨⟨(R u4 Z978 4),(R (R Z5601 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6616,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5687 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,Z6676,Z1939,Z1939⟩,(R u57 Z2956 57)⟩,⟨⟨Z301,Z4907,Z301,Z301⟩,⟨Z1319,Z6010,Z1319,Z1319⟩,⟨Z2217,Z7727,Z2217,Z2217⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z560 4),(R (R Z5172 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1534 78),Z6210,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R Z2449 u112 112),Z3642⟩,⟨⟨(R u77 Z744 77),(R Z5453 u91 91),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨Z1736,Z6466,Z1736,Z1736⟩,(R u53 Z2758 53),Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4452,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,(R Z5760 u106 106),Z1116,Z1116⟩,⟨Z1986,Z6913,Z1986,Z1986⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z346 4),Z4979,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u31 Z1358 31),Z6060,(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R Z2267 u48 48),Z3378⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R Z5246 u87 87),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u31 Z1558 31),Z6310,(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2581,Z3716⟩,⟨⟨(R u1 Z814 1),(R Z5500 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6508,Z1808,Z1808⟩,(R u53 Z2817 53),Z4186⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4562 u48 48) u106 106) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1205 u56 56),(R (R Z5821 u48 48) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7228,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3094⟩,⟨⟨(R u1 Z395 1),(R (R Z5041 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1433,Z6110,Z1433,Z1433⟩,(R u77 Z2334 77),Z3430⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z5326 u91 91),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u64 (R u31 Z1610 31) 64),Z6358,(R u64 (R u31 Z1610 31) 64),(R u64 (R u31 Z1610 31) 64)⟩,Z2680,Z3763⟩,⟨⟨Z938,(R (R Z5567 u48 48) u112 112),Z938,Z938⟩,⟨(R u4 Z1838 4),Z6552,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2904 120),(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4670 u48 48) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u121 Z1271 121),Z5956,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2149,Z7502,Z2149,Z2149⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z512,Z5113,Z512,Z512⟩,⟨Z1502,Z6158,Z1502,Z1502⟩,Z2415,Z3550⟩,⟨⟨Z710,(R (R Z5383 u48 48) u112 112),Z710,Z710⟩,⟨(R (R Z1654 u95 95) u128 128),Z6412,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u53 Z2736 53),Z3830⟩,⟨⟨(R u4 Z986 4),(R (R Z5618 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6630,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2938 121),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4350 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z5637 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z6640,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2943 121)⟩,⟨⟨Z244,Z4686,Z244,Z244⟩,⟨Z1293,Z5974,Z1293,Z1293⟩,⟨Z2189,Z7584,Z2189,Z2189⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z540 u91 91),Z5125,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1511,Z6178,Z1511,Z1511⟩,Z2421,Z3582⟩,⟨⟨(R u31 Z715 31),(R (R Z5398 u48 48) u112 112),(R u31 Z715 31),(R u31 Z715 31)⟩,⟨(R u1 Z1663 1),Z6428,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2741 117),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4418,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z5706,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6692,Z1971,Z1971⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z328 u87 87),(R Z4935 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1337,Z6022,Z1337,Z1337⟩,⟨Z2233,Z7763,Z2233,Z2233⟩,(R u64 Z3271 64)⟩,⟨⟨(R u68 Z574 68),(R Z5194 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1540 78),Z6222,(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2507,Z3671⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5474 u48 48) u91 91) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1761,Z6478,Z1761,Z1761⟩,(R u53 Z2763 53),Z4126⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4474 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1126,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1126,Z1126⟩,⟨Z2012,Z6972,Z2012,Z2012⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z361 68),Z4990,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1401,Z6076,Z1401,Z1401⟩,(R (R Z2290 u106 106) u112 112),Z3388⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u31 Z1564 31),Z6324,(R u31 Z1564 31),(R u31 Z1564 31)⟩,Z2611,Z3725⟩,⟨⟨Z879,Z5519,Z879,Z879⟩,⟨Z1817,Z6515,Z1817,Z1817⟩,(R u53 Z2822 53),(R Z4204 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4578 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 Z1223 120),(R (R Z5841 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2066 120),Z7268,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3102⟩,⟨⟨(R u65 Z427 65),Z5076,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1441 u91 91),Z6126,(R Z1441 u91 91),(R Z1441 u91 91)⟩,Z2356,Z3488⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z5339,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u64 Z1619 64),Z6374,(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R u120 Z2693 120),Z3783⟩,⟨⟨(R Z966 u87 87),Z5576,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1857 68),Z6602,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R (R u120 Z2910 120) u128 128),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z5662,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1919,Z6654,Z1919,Z1919⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z254 u14 14),Z4704,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1300,Z5990,Z1300,Z1300⟩,⟨Z2196,Z7647,Z2196,Z2196⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z545 u91 91),Z5147,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1527,Z6186,Z1527,Z1527⟩,Z2441,Z3589⟩,⟨⟨(R u31 Z725 31),Z5407,(R u31 Z725 31),(R u31 Z725 31)⟩,⟨(R u65 Z1698 65),Z6436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2745 117),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4432 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5725 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1975,Z6824,Z1975,Z1975⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z333 u87 87),(R (R Z4945 u48 48) u112 112),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u31 Z1342 31),Z6042,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨Z2239,Z7837,Z2239,Z2239⟩,Z3351⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1545 78),Z6296,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u121 (R u117 Z2544 117) 121),Z3689⟩,⟨⟨(R Z783 u48 48),(R (R (R Z5489 u48 48) u91 91) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1765,Z6486,Z1765,Z1765⟩,(R u120 (R u117 Z2783 117) 120),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4510,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,(R (R Z5796 u48 48) u112 112),Z1135,Z1135⟩,⟨Z2025,Z7124,Z2025,Z2025⟩,(R u64 Z3070 64)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5014 u48 48) u106 106) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1415,Z6084,Z1415,Z1415⟩,(R (R Z2294 u106 106) u112 112),Z3418⟩,⟨⟨(R u77 Z639 77),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u31 Z1568 31),Z6332,(R u31 Z1568 31),(R u31 Z1568 31)⟩,Z2639,Z3733⟩,⟨⟨Z908,(R (R Z5535 u48 48) u112 112),Z908,Z908⟩,⟨(R u4 Z1827 4),Z6526,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2843 117),(R (R Z4216 u87 87) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z4624 u48 48) u112 112),Z175,Z175⟩,⟨(R Z1229 u87 87),(R (R Z5850 u48 48) u112 112),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u57 Z2086 57),Z7436,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z462 u14 14),Z5082,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1445 u91 91),Z6140,(R Z1445 u91 91),(R Z1445 u91 91)⟩,(R u78 Z2384 78),Z3500⟩,⟨⟨(R u78 Z692 78),Z5351,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u64 Z1624 64),Z6382,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u120 Z2704 120),Z3794⟩,⟨⟨Z970,(R (R Z5591 u48 48) u112 112),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6610,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2931 121),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z5679,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1933,Z6664,Z1933,Z1933⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z274 78),Z4731,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1311,Z6004,Z1311,Z1311⟩,⟨Z2212,Z7693,Z2212,Z2212⟩,(R u64 (R u31 Z3221 31) 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5158 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1531,Z6196,Z1531,Z1531⟩,Z2446,Z3633⟩,⟨⟨Z738,(R (R (R Z5436 u48 48) u91 91) u112 112),Z738,Z738⟩,⟨Z1726,Z6452,Z1726,Z1726⟩,(R u117 Z2750 117),Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4444 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1101,Z1101⟩,⟨Z1982,Z6878,Z1982,Z1982⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4972 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u31 Z1352 31),Z6052,(R u31 Z1352 31),(R u31 Z1352 31)⟩,Z2245,Z3357⟩,⟨⟨(R u68 Z592 68),(R Z5233 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u31 Z1555 31),Z6305,(R u31 Z1555 31),(R u31 Z1555 31)⟩,Z2572,Z3707⟩,⟨⟨(R u78 Z796 78),(R Z5494 u91 91),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1789,Z6502,Z1789,Z1789⟩,(R u117 Z2787 117),(R (R Z4164 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4552,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1184,Z5802,Z1184,Z1184⟩,⟨Z2029,Z7199,Z2029,Z2029⟩,Z3087⟩,⟨⟨(R u68 Z379 68),(R (R Z5037 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1420,Z6092,Z1420,Z1420⟩,(R Z2320 u13 13),Z3425⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z5312 u87 87),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R u31 Z1572 31),Z6340,(R u31 Z1572 31),(R u31 Z1572 31)⟩,Z2666,Z3739⟩,⟨⟨Z915,(R (R Z5552 u48 48) u112 112),Z915,Z915⟩,⟨(R u4 Z1834 4),Z6546,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2895 120),(R Z4232 u87 87)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4666 u48 48) u112 112),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1248 57),Z5923,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z7450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z490 u106 106),Z5102,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1495 u95 95),Z6148,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2412,Z3534⟩,⟨⟨(R u78 Z698 78),Z5372,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1644,Z6402,Z1644,Z1644⟩,Z2716,Z3806⟩,⟨⟨(R u4 Z980 4),(R Z5609 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6618,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2935 121),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4400,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z5688 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z6678,Z1942,Z1942⟩,(R u121 Z2973 121)⟩,⟨⟨Z302,Z4908,Z302,Z302⟩,⟨Z1325,Z6014,Z1325,Z1325⟩,⟨Z2220,Z7744,Z2220,Z2220⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z5173 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,Z6212,Z1535,Z1535⟩,(R Z2450 u112 112),Z3644⟩,⟨⟨(R u77 Z746 77),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨Z1738,Z6468,Z1738,Z1738⟩,(R u53 Z2759 53),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4464,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1119,Z1119⟩,⟨Z1995,Z6914,Z1995,Z1995⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z347 4),(R Z4981 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1361,Z6064,Z1361,Z1361⟩,(R Z2268 u48 48),Z3380⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u31 Z1559 31),Z6312,(R u31 Z1559 31),(R u31 Z1559 31)⟩,Z2582,Z3718⟩,⟨⟨(R u65 Z840 65),(R Z5508 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6510,Z1813,Z1813⟩,(R u53 Z2818 53),(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1206 u56 56),(R (R Z5822 u48 48) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7238,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3098⟩,⟨⟨(R u1 Z396 1),(R Z5059 u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1435,Z6112,Z1435,Z1435⟩,Z2342,Z3469⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z5327,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨(R u64 (R u31 Z1613 31) 64),Z6362,(R u64 (R u31 Z1613 31) 64),(R u64 (R u31 Z1613 31) 64)⟩,Z2681,Z3775⟩,⟨⟨Z940,(R (R Z5569 u48 48) u112 112),Z940,Z940⟩,⟨(R u68 Z1848 68),Z6554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R u120 Z2906 120) u128 128),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4671 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5958,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z7507,Z2151,Z2151⟩,Z3158⟩,⟨⟨Z514,Z5114,Z514,Z514⟩,⟨Z1504,Z6160,Z1504,Z1504⟩,Z2416,Z3563⟩,⟨⟨(R u31 Z711 31),Z5387,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R (R Z1655 u95 95) u128 128),Z6418,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u117 Z2737 117),Z3833⟩,⟨⟨(R u4 Z987 4),(R (R Z5625 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z6632,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2939 121),(R (R (R Z4343 u48 48) u91 91) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19618 ok19618)
