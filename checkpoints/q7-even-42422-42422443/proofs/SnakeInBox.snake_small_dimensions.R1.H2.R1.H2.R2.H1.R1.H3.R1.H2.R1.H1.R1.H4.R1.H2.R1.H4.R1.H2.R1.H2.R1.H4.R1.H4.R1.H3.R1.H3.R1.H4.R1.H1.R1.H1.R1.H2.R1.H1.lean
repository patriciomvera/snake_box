import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s24017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 8191210140627843072142) (lf 9298140900131284402234) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866551) (lf 8117414151631694954518) (lf 140200551866551) (lf 140200551866551)) (lf 827491)) (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 11879653541) (lf 14362214486) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 8117396146029278461990) (lf 5436416071) (lf 5436416071)) (lf 7315693645)) (node (node (lf 46732801155093) (lf 17046757502) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538930286629) (lf 8559964867118130970636) (lf 33538930286629) (lf 33538930286629)) (lf 122609573945487) (lf 8389369917)) (node (node (lf 102815008776339) (lf 13825065006) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222637226) (lf 6493947549655459119124) (lf 104466222637226) (lf 104466222637226)) (lf 119311441764553) (lf 3522847))) (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 125357211287616) (lf 11208532131) (lf 11208532131)) (node (lf 4362543137) (lf 7010555466210603302938) (lf 4362543137) (lf 4362543137)) (lf 13208364209916567371846)) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 15436021862) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 8560136023695180660784) (lf 14564335817) (lf 14564335817)) (lf 7449927759)) (node (node (lf 84022336846697872777953286) (lf 112160789856286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 6493920524759159963662) (lf 34638441930775) (lf 34638441930775)) (lf 114912656949392) (lf 8523817073)) (node (node (lf 12684796045) (lf 837768494254080052) (lf 12684796045) (lf 12684796045)) (node (lf 11658900736126696718380) (lf 7010591491709087449108) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 104576584825607806998102042) (lf 3309863))) (node (node (node (lf 581639) (lf 3244383) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 119860458373196) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 7305703374689027883040) (lf 13624713411) (lf 13624713411)) (lf 108807456308923179341512744)) (node (node (lf 1140973581) (lf 12080701492) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 846759199962005526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8560145035292481929272) (lf 1679437) (lf 1679437)) (lf 679987)) (node (node (lf 5972893719) (lf 810742498443296812) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 6493974567954688507918) (lf 1515577) (lf 1515577)) (lf 121510599237829) (lf 3383707)) (node (node (lf 34636831121423) (lf 1026919678603984948) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980123837) (lf 7010456384819777716246) (lf 16980123837) (lf 16980123837)) (lf 14832853205) (lf 3408183))) (node (node (node (lf 79791760605869320014184452) (lf 3260777) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1035927981061849222) (lf 139651802185806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 8560262115688654241824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811051)) (node (node (lf 14026940557) (lf 14362402902) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 891816086956720188) (lf 62126769446957) (lf 62126769446957)) (node (lf 8117504253868195217548) (lf 8191327250706466537534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1892535)) (node (node (lf 14564139161) (lf 1144008871808729132) (lf 14564139161) (lf 14564139161)) (node (lf 864792845495992472) (lf 7010609502809062080526) (lf 864792845495992472) (lf 864792845495992472)) (lf 12617996332616565440534) (lf 3178773)) (node (node (lf 88521357582479) (lf 139650191573046) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148527) (lf 8117315072439892623382) (lf 34638576148527) (lf 34638576148527)) (lf 52232641437727) (lf 3277117)))) (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 10625612834976808763408) (lf 12483231802) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9371810785588751548574) (lf 7969849206241004863510) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1876069)) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 15637815465) (lf 125358956118106) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 7305766428382346068006) (lf 5973286981) (lf 5973286981)) (lf 7315497005)) (node (node (lf 10182981059645083369476) (lf 6862963501421172195358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337380) (lf 8560009903114404757516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8781587041621250719886) (lf 16980345020)) (node (node (lf 10805797005) (lf 117655261069358) (lf 10805797005) (lf 10805797005)) (node (lf 104466155389082) (lf 8560009907512451268628) (lf 104466155389082) (lf 104466155389082)) (lf 977398781112287384) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 138551351017536) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 8560117997202043240474) (lf 106115691389089) (lf 106115691389089)) (lf 131407277777063)) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 17046683760) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 8560145030894435418160) (lf 5302231115) (lf 5302231115)) (lf 7449731119)) (node (node (lf 118208171548823) (lf 9298113863140357341214) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835947558) (lf 5903633721598635327502) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6107586579) (lf 8389599297)) (node (node (lf 990895282853200020) (lf 113261777895476) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139101174472891) (lf 7969849205141493235732) (lf 139101174472891) (lf 139101174472891)) (lf 999920078253801626) (lf 3457325))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 13691125836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 8191183119025716002848) (lf 46734412161093) (lf 46734412161093)) (lf 128108608659625)) (node (node (lf 2214731789) (lf 100064618741814) (lf 2214731789) (lf 2214731789)) (node (lf 34637770711055) (lf 846764697520144416) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 7674701321951836094524) (lf 51132727140365) (lf 51132727140365)) (lf 8121131093)) (node (node (lf 3825475609) (lf 105564659515436) (lf 3825475609) (lf 3825475609)) (node (lf 66524816023607) (lf 7969714093854136991758) (lf 66524816023607) (lf 66524816023607)) (lf 120960776315076) (lf 3260681)) (node (node (lf 34636696870935) (lf 102266795671606) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 6789122477532624715798) (lf 16980091053) (lf 16980091053)) (lf 139103053717709) (lf 3178809))) (node (node (node (lf 1646727) (lf 3391851) (lf 1646727) (lf 1646727)) (node (lf 3825541159) (lf 126458065109076) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 7010591500505180471332) (lf 47834058006599) (lf 47834058006599)) (lf 1941707)) (node (node (lf 7674638256168252850316) (lf 15435874309) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751766697) (lf 999902478013808700) (lf 106114751766697) (lf 106114751766697)) (lf 8707854109071898083468) (lf 8121032793)) (node (node (lf 50031738707979) (lf 864791188308672558) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 8560226076996030562318) (lf 1531963) (lf 1531963)) (lf 119311441649815) (lf 3293461)) (node (node (lf 122606352326799) (lf 9298023806540972556346) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705583) (lf 7010555464011580047382) (lf 69823216705583) (lf 69823216705583)) (lf 122610245099727) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808763408) (lf 1026922977675739194) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356228129) (lf 8560226081394077073430) (lf 35738356228129) (lf 35738356228129)) (lf 130307766132933)) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 8560145025396877279270) (lf 7047159881) (lf 7047159881)) (lf 16980484301)) (node (node (lf 117110136283283) (lf 100066161770526) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 7010591487311040937996) (lf 101716973625493) (lf 101716973625493)) (lf 12396576851988690042896) (lf 8523604031)) (node (node (lf 14832328853) (lf 983086) (lf 14832328853) (lf 14832328853)) (node (lf 68723839311931) (lf 6936723450620822208532) (lf 68723839311931) (lf 68723839311931)) (lf 52233044189211) (lf 3227941))) (node (node (node (lf 565253) (lf 3359067) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 1144019866925006912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7121298999747529801888) (lf 8560289133987883630618) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1071984270166769830)) (node (node (lf 81605370723245044590043142) (lf 1134993976576671774) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 90673421238057828838834188) (lf 1144039658134306916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 8117504237917893689392) (lf 13758980291) (lf 13758980291)) (lf 7584161841)) (node (node (lf 7895918115861830975622) (lf 10604183582) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 7010438366023221690382) (lf 105015777091735) (lf 105015777091735)) (lf 51133264076821) (lf 3195139)) (node (node (lf 1302559) (lf 9371900851529957670964) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 7969885233938512265236) (lf 12685107373) (lf 12685107373)) (lf 51133398294605) (lf 3457327))) (node (node (node (lf 335877) (lf 3359079) (lf 335877) (lf 335877)) (node (lf 56628540203047) (lf 9298185946023162839116) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943859833552900) (lf 8191201133424225517600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108541313192)) (node (node (lf 5436088337) (lf 12885426181) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 846773493613166640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082885) (lf 8560145037491505184828) (lf 114912724082885) (lf 114912724082885)) (lf 8389566517)) (node (node (lf 10805780631) (lf 116559775957036) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 7010510423617259749390) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1761367) (lf 3195149)) (node (node (lf 34636696838159) (lf 112162400469046) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244527) (lf 8117288050842128351254) (lf 35738356244527) (lf 35738356244527)) (lf 1135028616763703500) (lf 3309881))) (node (node (node (lf 1253521) (lf 3539307) (lf 1253521) (lf 1253521)) (node (lf 7046766629) (lf 139652204838996) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 8560226089090658467876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1663147)) (node (node (lf 5570207763) (lf 917511) (lf 5570207763) (lf 5570207763)) (node (lf 97318323159184) (lf 5903597691702104670220) (lf 97318323159184) (lf 97318323159184)) (lf 52232238784527) (lf 13872496542763149099064)) (node (node (lf 10671579283) (lf 12482723886) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115739) (lf 6051207677487115059220) (lf 34638576115739) (lf 34638576115739)) (lf 14430036119) (lf 3227927)) (node (node (lf 122606218076311) (lf 9298077849736501100602) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216672799) (lf 6936804516513626652694) (lf 69823216672799) (lf 69823216672799)) (lf 122610245034143) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 116561118134336) (lf 12953329817) (lf 12953329817)) (node (lf 4362575921) (lf 8560289131788860375062) (lf 4362575921) (lf 4362575921)) (lf 127558718357668)) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234443) (lf 15301804132) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 8560118009296671146032) (lf 15638012103) (lf 15638012103)) (lf 8523751535)) (node (node (lf 7822230218758660702340) (lf 837756399626174494) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103366241058964) (lf 7969849200743446724620) (lf 103366241058964) (lf 103366241058964)) (lf 114912791199944) (lf 140203706269886)) (node (node (lf 14832378005) (lf 8053981230) (lf 14832378005) (lf 14832378005)) (node (lf 35738221977645) (lf 7231916391796985692180) (lf 35738221977645) (lf 35738221977645)) (lf 104576584825608357357961290) (lf 3162407))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 116561923440716) (lf 125905692565667) (lf 125905692565667)) (node (lf 869298094524989600) (lf 7969741125347505913888) (lf 869298094524989600) (lf 869298094524989600)) (lf 66528037642343)) (node (node (lf 927820697673220230) (lf 1105966) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6936768500368374268044) (lf 846754801915494414) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 7969840217733447778360) (lf 14698537163) (lf 14698537163)) (lf 958547)) (node (node (lf 1253401) (lf 11543101484) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 8559964868217642598414) (lf 105015642742935) (lf 105015642742935)) (lf 64327672045589) (lf 3326211)) (node (node (lf 52229017165851) (lf 12080513076) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953559221) (lf 8560262109091584475156) (lf 12953559221) (lf 12953559221)) (lf 1567303803656110156) (lf 3375413))) (node (node (node (lf 598033) (lf 3506535) (lf 598033) (lf 598033)) (node (lf 819747502366670982) (lf 117661569302606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747322053) (lf 7969885240535582031904) (lf 117111747322053) (lf 117111747322053)) (lf 892971)) (node (node (lf 11879456911) (lf 105562176880704) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 972878682836893752) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724033677) (lf 8191327249606954909756) (lf 114912724033677) (lf 114912724033677)) (lf 2089191)) (node (node (lf 12416393365) (lf 11543707692) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703145) (lf 8560081961807954444302) (lf 106115288703145) (lf 106115288703145)) (lf 52232641372183) (lf 3211535)) (node (node (lf 88521357615255) (lf 125356540198966) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211743) (lf 6936723451720333836310) (lf 35738356211743) (lf 35738356211743)) (lf 52232909938719) (lf 3473723))) (node (node (node (lf 1646745) (lf 3391859) (lf 1646745) (lf 1646745)) (node (lf 11342766245) (lf 9372081013107238862932) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 8560081975002093977638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389533805)) (node (node (lf 10403111059) (lf 983047) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 6493920523659648335884) (lf 3691421747) (lf 3691421747)) (lf 114912858300615) (lf 1007675)) (node (node (lf 14698111123) (lf 12885426222) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 7010438369321756573716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12691760790363645214744) (lf 3162395)) (node (node (lf 122606218043535) (lf 954865383100809274) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200686117051) (lf 8117396137233185439766) (lf 140200686117051) (lf 140200686117051)) (lf 140202699514015) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 8191201127926667378710) (lf 140200551866527) (lf 140200551866527)) (lf 843875)) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 12416524453) (lf 14362280022) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 8560118003799113007142) (lf 5973286983) (lf 5973286983)) (lf 7315693613)) (node (node (lf 10182836929063844724740) (lf 125353386180708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 6493974566855176880140) (lf 33538930286613) (lf 33538930286613)) (lf 122609439662223) (lf 114852565098911132447113276)) (node (node (lf 102815008776331) (lf 14227767342) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222637210) (lf 6789095454835348815892) (lf 104466222637210) (lf 104466222637210)) (lf 119311374647496) (lf 3178785))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 126456722931776) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 7674638252865355120666) (lf 4362477601) (lf 4362477601)) (lf 13208364209916567371814)) (node (node (lf 13758505101) (lf 3441023) (lf 13758505101) (lf 13758505101)) (node (lf 33538124898317) (lf 138553901154406) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638077641) (lf 7674701315354766327856) (lf 15638077641) (lf 15638077641)) (lf 7449927727)) (node (node (lf 84023517438318590189256710) (lf 9298077834343338311710) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 6789068429939049660430) (lf 31339772698647) (lf 31339772698647)) (lf 5839167571) (lf 8523817025)) (node (node (lf 14832279693) (lf 105565196386356) (lf 14832279693) (lf 14832279693)) (node (lf 106115557187765) (lf 8560117993903508357140) (lf 106115557187765) (lf 106115557187765)) (lf 122610379350171) (lf 3326247))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 6641602578041397330052) (lf 9298140910026889052236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 7674638256163890004000) (lf 13624729795) (lf 13624729795)) (lf 108807751456828358694338600)) (node (node (lf 2214731791) (lf 98965107114036) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994343) (lf 855766399216762902) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921869) (lf 8560172056890246201400) (lf 44535388921869) (lf 44535388921869)) (lf 13651140117477859147826)) (node (node (lf 2214797333) (lf 100067101294636) (lf 2214797333) (lf 2214797333)) (node (lf 35737953558581) (lf 6789122473134578204686) (lf 35737953558581) (lf 35737953558581)) (lf 121510599237781) (lf 3178761)) (node (node (lf 52229017165839) (lf 1144013269855240244) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685058221) (lf 7674539171474529533974) (lf 12685058221) (lf 12685058221)) (lf 139103053766861) (lf 3424567))) (node (node (node (lf 1187975) (lf 3309929) (lf 1187975) (lf 1187975)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 8191345248612301635616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 614443)) (node (node (lf 11879587985) (lf 117655797940229) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 936852083230507068) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707800064226900869260) (lf 8560262132181328658494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1761463)) (node (node (lf 1269787) (lf 954862082686615598) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 8191201123528620867598) (lf 833265998702641304) (lf 833265998702641304)) (lf 122610110881991) (lf 3195157)) (node (node (lf 105014166282391) (lf 105565599039546) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148511) (lf 8560036930209727168534) (lf 34638576148511) (lf 34638576148511)) (lf 69825364418591) (lf 3309885)))) (node (node (node (node (lf 286731) (lf 3457359) (lf 286731) (lf 286731)) (node (lf 1297054836638023696) (lf 138550948364346) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1581121) (lf 8117423158830949711894) (lf 1581121) (lf 1581121)) (lf 107598678076773038304280644)) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 15637881001) (lf 126458467762266) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 7674701309857208188966) (lf 7047028805) (lf 7047028805)) (lf 16980484325)) (node (node (lf 10182981059645284720644) (lf 94568603549726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93091568025198314593337364) (lf 7010510422517748121612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8781650092566125265038) (lf 139104060407996)) (node (node (lf 12684894363) (lf 14630469678) (lf 12684894363) (lf 12684894363)) (node (lf 1548349) (lf 7010501419716539875348) (lf 1548349) (lf 1548349)) (lf 119311374549144) (lf 3326241))) (node (node (node (lf 106501) (lf 3277145) (lf 106501) (lf 106501)) (node (lf 29140078338083) (lf 139650862661696) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691323553) (lf 7010609509406131847194) (lf 106115691323553) (lf 106115691323553)) (lf 15638257863)) (node (node (lf 43433863667727) (lf 1026907585519583262) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124849165) (lf 16912449656) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 7674728336952530599984) (lf 6107537483) (lf 6107537483)) (lf 17114718415)) (node (node (lf 100615985488019) (lf 117658348077086) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437260579666835947542) (lf 6493929531958414721038) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1744981) (lf 8389533761)) (node (node (lf 990895282853200012) (lf 116560312827956) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 103916399665325) (lf 8560145015501272629268) (lf 103916399665325) (lf 103916399665325)) (lf 120960977551514) (lf 3506477))) (node (node (node (lf 204807) (lf 3424613) (lf 204807) (lf 204807)) (node (lf 8412526040113757855876) (lf 13691191372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 8560118000500578123808) (lf 55531042086981) (lf 55531042086981)) (lf 128108541542600)) (node (node (lf 3288473613) (lf 100064618807350) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 990879885596262432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 7969849227131725791292) (lf 51132458639373) (lf 51132458639373)) (lf 8121131061)) (node (node (lf 5972959257) (lf 9298023798844391161900) (lf 5972959257) (lf 5972959257)) (node (lf 66524816023605) (lf 8117288046444081840142) (lf 66524816023605) (lf 66524816023605)) (lf 120960776315028) (lf 3293449)) (node (node (lf 52228882915351) (lf 9371783759039157452854) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401697964) (lf 6936696430122569564182) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14832804045) (lf 3211577))) (node (node (node (lf 1187973) (lf 3441003) (lf 1187973) (lf 1187973)) (node (lf 7046766631) (lf 14227996756) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 7010609514903689986084) (lf 56630687948871) (lf 56630687948871)) (lf 1941675)) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1044938474623098940) (lf 106114751766673) (lf 106114751766673)) (lf 1695823) (lf 8121032761)) (node (node (lf 10404368998033136959498) (lf 12214255662) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638710399027) (lf 8191327224318187470862) (lf 34638710399027) (lf 34638710399027)) (lf 14564384919) (lf 3326229)) (node (node (lf 122608365609119) (lf 9371810782835944980538) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216705567) (lf 7674638250666331865110) (lf 69823216705567) (lf 69823216705567)) (lf 140202699612375) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 1297071879269580816) (lf 1135009369001164858) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738356162593) (lf 8191327228716233981974) (lf 35738356162593) (lf 35738356162593)) (lf 128108474179749)) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959808043) (lf 139652607492186) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 8560226090190170095654) (lf 13490512069) (lf 13490512069)) (lf 16980484269)) (node (node (lf 12147957909) (lf 9297978755151535980574) (lf 12147957909) (lf 12147957909)) (node (lf 103366442524836) (lf 8560117989505461846028) (lf 103366442524836) (lf 103366442524836)) (lf 12396716465226540187664) (lf 14093884496544365527102)) (node (node (lf 14832328845) (lf 16912449582) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 7010510426915794632724) (lf 33539064504365) (lf 33539064504365)) (lf 51133398278171) (lf 3260709))) (node (node (node (lf 1155205) (lf 3391835) (lf 1155205) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 1144019866925072448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194305118384) (lf 6494001599448057430048) (lf 869299194305118384) (lf 869299194305118384)) (lf 1908841)) (node (node (lf 113810124972175) (lf 11543830572) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390292645) (lf 1144052852273938544) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 8560226095687728234544) (lf 14698520779) (lf 14698520779)) (lf 62129454063665)) (node (node (lf 7896026202252887867526) (lf 138549069316126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 7674521152677973508110) (lf 101717107859607) (lf 101717107859607)) (lf 48933972254741) (lf 3227907)) (node (node (lf 18144022454295) (lf 117659824472116) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100906021037) (lf 8560181044298291658772) (lf 139100906021037) (lf 139100906021037)) (lf 68725718605909) (lf 3506479))) (node (node (node (lf 598021) (lf 3408231) (lf 598021) (lf 598021)) (node (lf 88858040197222780681601030) (lf 1144026463994773580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111478853827) (lf 8560136014899087638560) (lf 117111478853827) (lf 117111478853827)) (lf 128108407095464)) (node (node (lf 5436219409) (lf 12885426183) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 855780692867924016) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 8117450201319434911804) (lf 112713566560397) (lf 112713566560397)) (lf 7852564565)) (node (node (lf 12416393367) (lf 954857686519414828) (lf 12416393367) (lf 12416393367)) (node (lf 94300641436780481642561560) (lf 6936768483318561112078) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 52232775721031) (lf 3244301)) (node (node (lf 52228882882575) (lf 116560447045686) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738356244511) (lf 8560009908611962896406) (lf 35738356244511) (lf 35738356244511)) (lf 1826911) (lf 3359035))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 3825606697) (lf 116556286525524) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 6789194543922755797030) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 130857723052202)) (node (node (lf 1812127763) (lf 1106032) (lf 1812127763) (lf 1812127763)) (node (lf 105564995944592) (lf 6936615359831718608908) (lf 105564995944592) (lf 105564995944592)) (lf 52232104501263) (lf 1024123)) (node (node (lf 12550660251) (lf 102262098051118) (lf 12550660251) (lf 12550660251)) (node (lf 32439015923739) (lf 6124994653782087483412) (lf 32439015923739) (lf 32439015923739)) (lf 1777753) (lf 3277079)) (node (node (lf 105014032031887) (lf 113262180548666) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216607263) (lf 7010591492808599076886) (lf 69823216607263) (lf 69823216607263)) (lf 140202699612319) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 9371900858127027437632) (lf 12953329809) (lf 12953329809)) (node (lf 4362575905) (lf 6493974574551758274586) (lf 4362575905) (lf 4362575905)) (lf 129757741613220)) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550758563) (lf 138553766936676) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 7010609521500759752752) (lf 14027399365) (lf 14027399365)) (lf 7584211023)) (node (node (lf 1237015) (lf 9297996769550045495326) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 8117423153333391573004) (lf 846777897163456660) (lf 846777897163456660)) (lf 941365585509941392) (lf 8523849849)) (node (node (lf 12684894349) (lf 138546787516462) (lf 12684894349) (lf 12684894349)) (node (lf 68723839311925) (lf 7674638249566820237332) (lf 68723839311925) (lf 68723839311925)) (lf 104576584825608357357961242) (lf 3211559))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 125906229436579) (lf 954875278705459276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 8560036935707285307424) (lf 1597507) (lf 1597507)) (lf 66528037642341)) (node (node (lf 927828394321764486) (lf 9060614190) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488486564) (lf 972855591482097678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 8560136028093227171896) (lf 13893197963) (lf 13893197963)) (lf 958515)) (node (node (lf 1677910037) (lf 94565516558380) (lf 1677910037) (lf 1677910037)) (node (lf 12819292311) (lf 6493947546356924235790) (lf 12819292311) (lf 12819292311)) (lf 102762974726248130400632900) (lf 3416479)) (node (node (lf 18144022421519) (lf 12080578612) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 8560280123490093989908) (lf 139101174472885) (lf 139101174472885)) (lf 1567320846287667276) (lf 3424565))) (node (node (node (lf 335897) (lf 3178857) (lf 335897) (lf 335897)) (node (lf 1035920284480454790) (lf 13825343566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377215173) (lf 7969930276531855818784) (lf 125908377215173) (lf 125908377215173)) (lf 909387)) (node (node (lf 14026940559) (lf 105562176946240) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688745) (lf 855787289937690684) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510062301325) (lf 8191345264005464424508) (lf 121510062301325) (lf 121510062301325)) (lf 2089175)) (node (node (lf 14563877013) (lf 138550008840236) (lf 14563877013) (lf 14563877013)) (node (lf 106115288703129) (lf 6936804512115580141582) (lf 106115288703129) (lf 106115288703129)) (lf 12617996333166656897094) (lf 3244303)) (node (node (lf 88521357615247) (lf 12214730806) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 7010510428015306260502) (lf 69823350956087) (lf 69823350956087)) (lf 52232909873183) (lf 3506491))) (node (node (node (lf 1646761) (lf 3424627) (lf 1646761) (lf 1646761)) (node (lf 11879653543) (lf 119861129461846) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 6936804525309719674918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584194637)) (node (node (lf 84672462880915) (lf 1106040) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 7010429357724455305228) (lf 3959857203) (lf 3959857203)) (lf 122609573945543) (lf 2072701)) (node (node (lf 12550627467) (lf 1135012667535654958) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 7674521155976508391444) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 103972048106303450790821912) (lf 3195163)) (node (node (lf 122608365592727) (lf 117660227125306) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200686117047) (lf 8191183113528157863958) (lf 140200686117047) (lf 140200686117047)) (lf 1004422578034032798) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144299327646) (lf 8560136009401529499670) (lf 864796144299327646) (lf 864796144299327646)) (lf 811075)) (node (node (lf 1812062219) (lf 3408249) (lf 1812062219) (lf 1812062219)) (node (lf 15637749925) (lf 138552827412566) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 7010609516003201613862) (lf 7047028807) (lf 7047028807)) (lf 8389501005)) (node (node (lf 10182981044251920580612) (lf 126452897808486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339638464533) (lf 7674566187574735667212) (lf 31339638464533) (lf 31339638464533)) (lf 8781650092566125297862) (lf 16980476124)) (node (node (lf 8043618172539877081226) (lf 116555749425198) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844155546) (lf 8559982885914686996500) (lf 855787295844155546) (lf 855787295844155546)) (lf 977398781112287384) (lf 3211553))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 12885819456) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 7969786158045244817434) (lf 106115691421873) (lf 106115691421873)) (lf 13208364209366475784230)) (node (node (lf 13758734477) (lf 3473791) (lf 13758734477) (lf 13758734477)) (node (lf 33538393350181) (lf 983152) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 7969849220534656024624) (lf 15638143177) (lf 15638143177)) (lf 8523735119)) (node (node (lf 84023517546408279848181766) (lf 113260301500446) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307680295) (lf 7674512145478718750734) (lf 34638307680295) (lf 34638307680295)) (lf 6107603027) (lf 8523751489)) (node (node (lf 846764701211852940) (lf 9298023803242437673012) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115557187757) (lf 7010609506107596963860) (lf 106115557187757) (lf 106115557187757)) (lf 122060556427466) (lf 3375405))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 8412490009117514285188) (lf 125358016593996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 111063963566275) (lf 8560081971703559094304) (lf 111063963566275) (lf 111063963566275)) (lf 108807751488355205487591464)) (node (node (lf 3288473615) (lf 864791193073483830) (lf 3288473615) (lf 3288473615)) (node (lf 26941189316623) (lf 972859989528608790) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132727140421) (lf 8560226100085774745656) (lf 51132727140421) (lf 51132727140421)) (lf 8389599349)) (node (node (lf 3825410069) (lf 102266124582956) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 6936696425724523053070) (lf 31339772813353) (lf 31339772813353)) (lf 119311307415701) (lf 3211529)) (node (node (lf 52231030448159) (lf 1144013269855305780) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100905971885) (lf 8559982887014198624278) (lf 139100905971885) (lf 139100905971885)) (lf 14832853197) (lf 3473719))) (node (node (node (lf 1253511) (lf 3342697) (lf 1253511) (lf 1253511)) (node (lf 2751782949) (lf 963886876006727764) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167501956) (lf 8560289137286418513952) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 109412288176133264657432618)) (node (node (lf 14027071633) (lf 14630838362) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446929) (lf 972880880249536572) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132620) (lf 8191345265104976052286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121131097)) (node (node (lf 50031738740763) (lf 12080021550) (lf 50031738740763) (lf 50031738740763)) (node (lf 864792845495894168) (lf 8117423154432903200782) (lf 864792845495894168) (lf 864792845495894168)) (lf 14967054551) (lf 3227925)) (node (node (lf 122606352326807) (lf 864793390553235514) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705591) (lf 6789194535126662774806) (lf 69823216705591) (lf 69823216705591)) (lf 69825364353055) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 1297071879269629976) (lf 139650460008506) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738356260913) (lf 8560145016600784257046) (lf 35738356260913) (lf 35738356260913)) (lf 107598678076773038304280612)) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 14630649946) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 7969849215037097885734) (lf 5973352521) (lf 5973352521)) (lf 15906676941)) (node (node (lf 12147925139) (lf 837756396002197534) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 7674638245168773726220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8781650092016033906830) (lf 139104060407996)) (node (node (lf 14832378011) (lf 15301640238) (lf 14832378011) (lf 14832378011)) (node (lf 35738222026805) (lf 8560027921910960783380) (lf 35738222026805) (lf 35738222026805)) (lf 119311240331416) (lf 3178789))) (node (node (node (lf 172037) (lf 3293529) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 9371972915721065496640) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557105825) (lf 8560145018799807512602) (lf 106115557105825) (lf 106115557105825)) (lf 15638257831)) (node (node (lf 81604190059559036492267526) (lf 86870479208478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651620) (lf 17046683768) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 8560172052492199690288) (lf 6107553867) (lf 6107553867)) (lf 62129856913489)) (node (node (lf 118209782210711) (lf 125354929586206) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579116744491030) (lf 6789077437138304417806) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 48933972369429) (lf 8121098305)) (node (node (lf 990895282450497676) (lf 954862084565925940) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107381) (lf 8560172037099036901396) (lf 12685107381) (lf 12685107381)) (lf 122060489179290) (lf 3408175))) (node (node (node (lf 139269) (lf 3457381) (lf 139269) (lf 139269)) (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7010609512704666730528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108541542568)) (node (node (lf 5435957261) (lf 1135007170716205110) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 846766896543399972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 8117423179721670639676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389566565)) (node (node (lf 5973155865) (lf 9371810775139363586092) (lf 5973155865) (lf 5973155865)) (node (lf 66524279119897) (lf 8560009904213916385294) (lf 66524279119897) (lf 66524279119897)) (lf 118761551593620) (lf 3326217)) (node (node (lf 34636696870927) (lf 105565330604086) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 7674566193072293806102) (lf 1564735) (lf 1564735)) (lf 16980353237) (lf 3227961))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 3288670245) (lf 14228062292) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 8117423166527531106340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958091)) (node (node (lf 1543675923) (lf 917509) (lf 1543675923) (lf 1543675923)) (node (lf 864788446778294416) (lf 972881979761164350) (lf 864788446778294416) (lf 864788446778294416)) (lf 52232238784583) (lf 8120901689)) (node (node (lf 10404369013426501148690) (lf 1144014369366392878) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638710399003) (lf 8191345238716696985614) (lf 34638710399003) (lf 34638710399003)) (lf 122609976533143) (lf 3162391)) (node (node (lf 87421577519247) (lf 112162668904506) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307647519) (lf 7969786155846221561878) (lf 34638307647519) (lf 34638307647519)) (lf 122610245099679) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 10805829777) (lf 1135009369001230394) (lf 10805829777) (lf 10805829777)) (node (lf 4362592305) (lf 8560262110191096102934) (lf 4362592305) (lf 4362592305)) (lf 129757943210180)) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234467) (lf 126459138850916) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 6936804530807277813808) (lf 14027399367) (lf 14027399367)) (lf 15906480301)) (node (node (lf 14295441557) (lf 102265185058846) (lf 14295441557) (lf 14295441557)) (node (lf 103366442524820) (lf 7010609501709550452748) (lf 103366442524820) (lf 103366442524820)) (lf 12396716465226405969936) (lf 17114718399)) (node (node (lf 14832607387) (lf 17046683694) (lf 14832607387) (lf 14832607387)) (node (lf 68723570860085) (lf 7674593213570546450452) (lf 68723570860085) (lf 68723570860085)) (lf 51133398212635) (lf 3309861))) (node (node (node (lf 1220741) (lf 3440987) (lf 1220741) (lf 1220741)) (node (lf 88255274414891845003001860) (lf 9372081002112122585152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118368) (lf 6789149504627947126816) (lf 869299194305118368) (lf 869299194305118368)) (lf 62129454243941)) (node (node (lf 711647915559436422) (lf 98965106622510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318390243469) (lf 1144052852273938552) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 8560280138883256778800) (lf 13758980235) (lf 13758980235)) (lf 7583965233)) (node (node (lf 7896026205551489900678) (lf 139648580960286) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639143) (lf 7969669057857863204878) (lf 12416639143) (lf 12416639143)) (lf 64327403610133) (lf 3260675)) (node (node (lf 18144022454287) (lf 963869283820683316) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980091067) (lf 7969930269934786052116) (lf 16980091067) (lf 16980091067)) (lf 68725718605901) (lf 3522863))) (node (node (node (lf 204817) (lf 3424615) (lf 204817) (lf 204817)) (node (lf 88859811084653856798556166) (lf 116562057658446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289283) (lf 8117423164328507850784) (lf 117111747289283) (lf 117111747289283)) (lf 893027)) (node (node (lf 9731956877) (lf 12886007872) (lf 9731956877) (lf 9731956877)) (node (lf 26941189365801) (lf 846777891659677752) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510062301381) (lf 8117459208518689669180) (lf 121510062301381) (lf 121510062301381)) (lf 7852564533)) (node (node (lf 14563877015) (lf 117659287601196) (lf 14563877015) (lf 14563877015)) (node (lf 106115288719541) (lf 7674638246268285353998) (lf 106115288719541) (lf 106115288719541)) (lf 52232775720983) (lf 3260685)) (node (node (lf 86441664369572614550798358) (lf 117659958689846) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823350956091) (lf 7010501420816051503126) (lf 69823350956091) (lf 69823350956091)) (lf 52232909938767) (lf 3391803))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 7046832169) (lf 1144030862041284692) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821735768159698950) (lf 6936768496512700645414) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941613)) (node (node (lf 10134659219) (lf 983045) (lf 10134659219) (lf 10134659219)) (node (lf 105564995911824) (lf 7674485122781442850828) (lf 105564995911824) (lf 105564995911824)) (lf 100949364644900102929465414) (lf 1040507)) (node (node (lf 14698143899) (lf 1135009369000722478) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550665770) (lf 6789077440436839301140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66526426882133) (lf 3293463)) (node (node (lf 122606218076303) (lf 927843785336537146) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691405495) (lf 7674674279463350894614) (lf 106115691405495) (lf 106115691405495)) (lf 140202699579599) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 117660629778496) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35737953509409) (lf 7674566195271317061658) (lf 35737953509409) (lf 35737953509409)) (lf 1892455)) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550758539) (lf 139653278580836) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 7674692308155511570480) (lf 14564270277) (lf 14564270277)) (lf 7584210991)) (node (node (lf 30238650327059) (lf 9371783745845017919518) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 8560145011103226118156) (lf 1499191) (lf 1499191)) (lf 114912791199888) (lf 8523849841)) (node (node (lf 14832377997) (lf 100067638165556) (lf 14832377997) (lf 14832377997)) (node (lf 68723839311917) (lf 8560081965106489327636) (lf 68723839311917) (lf 68723839311917)) (lf 104576584825608357357895706) (lf 3227943))) (node (node (node (lf 188423) (lf 3244381) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 117661435084876) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 6936768493214165762080) (lf 4765294659) (lf 4765294659)) (lf 66527500738633)) (node (node (lf 927828394254614662) (lf 9060679726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707709976289488486540) (lf 990869989991612430) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 7674701319752812838968) (lf 14698504387) (lf 14698504387)) (lf 811091)) (node (node (lf 2214797335) (lf 1135001672419229740) (lf 2214797335) (lf 2214797335)) (node (lf 12282290327) (lf 7674539167076483022862) (lf 12282290327) (lf 12282290327)) (lf 102762974708232082422267924) (lf 3514795)) (node (node (lf 34636831121431) (lf 138550545711156) (lf 34636831121431) (lf 34636831121431)) (node (lf 12953559213) (lf 8560289130689348747284) (lf 12953559213) (lf 12953559213)) (lf 121510733455565) (lf 3473717))) (node (node (node (lf 598041) (lf 3211625) (lf 598041) (lf 598041)) (node (lf 8486322021408760414342) (lf 13825409102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377247941) (lf 8560226086891635212320) (lf 125908377247941) (lf 125908377247941)) (lf 909355)) (node (node (lf 10805715085) (lf 13825531982) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 855787291548303420) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 8560226103384309628990) (lf 121509793800333) (lf 121509793800333)) (lf 2089143)) (node (node (lf 12416458905) (lf 139649520484396) (lf 12416458905) (lf 12416458905)) (node (lf 7084382990303170461848) (lf 8191183109130111352846) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12617996333166656897046) (lf 3293455)) (node (node (lf 105014166282395) (lf 12214796342) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356146207) (lf 7674593214670058078230) (lf 35738356146207) (lf 35738356146207)) (lf 69825364451359) (lf 3522875))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 125358687682646) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 7010591501604692099110) (lf 1646665) (lf 1646665)) (lf 7584194605)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8559955859918876213260) (lf 3959873587) (lf 3959873587)) (lf 131405666967751) (lf 8389566557)) (node (node (lf 14698111115) (lf 1144019866924613678) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 8559964871516177481748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12691900403601495359512) (lf 3244315)) (node (node (lf 7010483411371519295630) (lf 963872582355566650) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117023) (lf 8560117995003019984918) (lf 140200686117023) (lf 140200686117023)) (lf 1144036915530088606) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 155655) (lf 155655)) (node (lf 35736342749201) (lf 12483166266) (lf 35736342749201) (lf 35736342749201)) (node (lf 1144019871287689398) (lf 7674701301061115166742) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 811043)) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 12416589993) (lf 139652339056726) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 8560136018197622521894) (lf 5436416069) (lf 5436416069)) (lf 8389500973)) (node (node (lf 83418980840614172431630340) (lf 1135033558995271782) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 7969714092754625363980) (lf 33538661720085) (lf 33538661720085)) (lf 8191291231262545068174) (lf 16980476092)) (node (node (lf 10805797013) (lf 14362001454) (lf 10805797013) (lf 10805797013)) (node (lf 103366643761306) (lf 7674566191972782178324) (lf 103366643761306) (lf 103366643761306)) (lf 119311374647448) (lf 3244321))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 93469629776035) (lf 12885884992) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691389105) (lf 8560081968405024210970) (lf 106115691389105) (lf 106115691389105)) (lf 131407277777095)) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 16912449648) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8117423173124600873008) (lf 1663051) (lf 1663051)) (lf 8523735087)) (node (node (lf 118207768879251) (lf 116558836432926) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 8559955861018387841038) (lf 34638307581975) (lf 34638307581975)) (lf 6107619411) (lf 8389599345)) (node (node (lf 990879889287708812) (lf 9371810779537410097204) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953559227) (lf 8560136008302017871892) (lf 12953559227) (lf 12953559227)) (lf 122060556427418) (lf 3440941))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 8412526037914533249156) (lf 126457528238156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 6936804522011184791584) (lf 1613893) (lf 1613893)) (lf 128108608659657)) (node (node (lf 5435957263) (lf 12214919222) (lf 5435957263) (lf 5435957263)) (node (lf 34637904994319) (lf 846761398985261082) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388872717) (lf 8560280143281303289912) (lf 44535388872717) (lf 44535388872717)) (lf 8121131109)) (node (node (lf 5972893717) (lf 837764096207568940) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 7674566188674247294990) (lf 66524279136309) (lf 66524279136309)) (lf 121510330671253) (lf 3227913)) (node (node (lf 17044242358287) (lf 7084387493895012302902) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 6493974572352735019030) (lf 16980091061) (lf 16980091061)) (lf 16980353243) (lf 3522871))) (node (node (node (lf 1384583) (lf 3359083) (lf 1384583) (lf 1384583)) (node (lf 3288670247) (lf 119860995244116) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 6936804524210208047140) (lf 1630279) (lf 1630279)) (lf 1958125)) (node (node (lf 14027202705) (lf 15301927012) (lf 14027202705) (lf 14027202705)) (node (lf 91882494649641645491159056) (lf 990895278759051324) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8707854107422429315212) (lf 8560280156475442823248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528305946681)) (node (node (lf 50031738707987) (lf 837769590141796398) (lf 50031738707987) (lf 50031738707987)) (node (lf 864792845361676440) (lf 8560145012202737745934) (lf 864792845361676440) (lf 864792845361676440)) (lf 122610110881943) (lf 3277077)) (node (node (lf 105014166282383) (lf 864793391090106426) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576082975) (lf 6936768487716607623190) (lf 34638576082975) (lf 34638576082975)) (lf 12913288357382309134366) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297071879269629968) (lf 1026922977138868282) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356228145) (lf 7674728322658879438870) (lf 35738356228145) (lf 35738356228145)) (lf 107598678076771388835266596)) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 14630715482) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 8117423167627042734118) (lf 7047094345) (lf 7047094345)) (lf 15906676909)) (node (node (lf 14295408787) (lf 864777994169073694) (lf 14295408787) (lf 14295408787)) (node (lf 103916265447589) (lf 8560081960708442816524) (lf 103916265447589) (lf 103916265447589)) (lf 62127843434573) (lf 2089087)) (node (node (lf 10403094669) (lf 917550) (lf 10403094669) (lf 10403094669)) (node (lf 35738222026797) (lf 6789149498030877360148) (lf 35738222026797) (lf 35738222026797)) (lf 1794139) (lf 3195173))) (node (node (node (lf 303109) (lf 3342681) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 1135012667536048192) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 8560226083593100328986) (lf 106115288670369) (lf 106115288670369)) (lf 128108608413863)) (node (node (lf 81605370651179753903570950) (lf 86870479274014) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 7674737344151785357360) (lf 13893214411) (lf 13893214411)) (lf 7584161873)) (node (node (lf 6715326495144419672198) (lf 10604118046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 6936651389728249266190) (lf 105015777091751) (lf 105015777091751)) (lf 51133264076869) (lf 3162371)) (node (node (lf 990895282853150860) (lf 954862085102796852) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139100906021045) (lf 7674737328758622568468) (lf 139100906021045) (lf 139100906021045)) (lf 1810525) (lf 3440943))) (node (node (node (lf 204805) (lf 3506533) (lf 204805) (lf 204805)) (node (lf 30239724216359) (lf 139651667968076) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 7969840204539308245024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1049465172316979368)) (node (node (lf 3288604689) (lf 12483354682) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122137102) (lf 846767996055027750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939107644646129676) (lf 8191210156016643063868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8389566549)) (node (node (lf 10268893333) (lf 918828889500385324) (lf 10268893333) (lf 10268893333)) (node (lf 94298575369917379513745432) (lf 6789149494732342476814) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 120960574849172) (lf 3178765)) (node (node (lf 52228882915343) (lf 9371810780636921724982) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738356244535) (lf 7969714098252183502870) (lf 35738356244535) (lf 35738356244535)) (lf 16980353229) (lf 3277113))) (node (node (node (lf 1646725) (lf 3506539) (lf 1646725) (lf 1646725)) (node (lf 3825541157) (lf 138552693194836) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 8560145024297365651492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958059)) (node (node (lf 1812111379) (lf 1089648) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944616) (lf 999917871176597592) (lf 105564995944616) (lf 105564995944616)) (lf 44535523106831) (lf 66527500640313)) (node (node (lf 10404369013426501148682) (lf 864793387331960878) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638576115755) (lf 8560289127390813863950) (lf 34638576115755) (lf 34638576115755)) (lf 14967038103) (lf 3211543)) (node (node (lf 105014032031895) (lf 918836586081779770) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672815) (lf 8560081966206000955414) (lf 69823216672815) (lf 69823216672815)) (lf 140202699612367) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 12953329823) (lf 112163071557696) (lf 12953329823) (lf 12953329823)) (node (lf 35738222010401) (lf 8191345243114743496726) (lf 35738222010401) (lf 35738222010401)) (lf 129757943210148)) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550774955) (lf 15301738596) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 7674674293757002055728) (lf 14564270279) (lf 14564270279)) (lf 7584211047)) (node (node (lf 14295670933) (lf 8412553054010376405022) (lf 14295670933) (lf 14295670933)) (node (lf 101167217803412) (lf 7231979437793722482700) (lf 101167217803412) (lf 101167217803412)) (lf 114912858316945) (lf 17114587327)) (node (node (lf 10805747853) (lf 126451354222638) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 8560036929110215540756) (lf 68723570860077) (lf 68723570860077)) (lf 52232909840411) (lf 3326245))) (node (node (node (lf 1351813) (lf 3473755) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 927853680941187148) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194305052832) (lf 7674593220167616217120) (lf 869299194305052832) (lf 869299194305052832)) (lf 66527500755045)) (node (node (lf 7600770206283894702214) (lf 116557292929070) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 846753702403866636) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 7010609525898806263864) (lf 13893198019) (lf 13893198019)) (lf 958563)) (node (node (lf 7896026205551422750854) (lf 1134993975838441502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639127) (lf 8117243010447808053262) (lf 12416639127) (lf 12416639127)) (lf 51132995510293) (lf 3293443)) (node (node (lf 34636831121435) (lf 126455917625396) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557138605) (lf 8560226080294565445652) (lf 106115557138605) (lf 106115557138605)) (lf 68725718556749) (lf 3309873))) (node (node (node (lf 335889) (lf 3457383) (lf 335889) (lf 335889)) (node (lf 88859811120682653817520134) (lf 954876378217087054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 7674737335355692335136) (lf 125907840311491) (lf 125907840311491)) (lf 893003)) (node (node (lf 10805715087) (lf 1035933476472012864) (lf 10805715087) (lf 10805715087)) (node (lf 35737416622125) (lf 972878681226281016) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323589) (lf 8560226102284798001212) (lf 130306155323589) (lf 130306155323589)) (lf 7852433461)) (node (node (lf 10805780629) (lf 11543642156) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 7969786151448175050766) (lf 101717107974297) (lf 101717107974297)) (lf 48934106488855) (lf 3162383)) (node (node (lf 86441664369572614550765582) (lf 119858981978166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738356211759) (lf 6789149499130388987926) (lf 35738356211759) (lf 35738356211759)) (lf 69825364451415) (lf 3440955))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 7046897705) (lf 1144030862041350228) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 7674638259462424887334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194661)) (node (node (lf 10403094675) (lf 1089656) (lf 10403094675) (lf 10403094675)) (node (lf 864788446778294416) (lf 5903624713299868942348) (lf 864788446778294416) (lf 864788446778294416)) (lf 100949364644899552838074382) (lf 1007707)) (node (node (lf 12550627475) (lf 1144016568389681198) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 6936651393026784149524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66526426865737) (lf 3326231)) (node (node (lf 105014031999119) (lf 116560715481146) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 7969822184643240591382) (lf 106115691405471) (lf 106115691405471)) (lf 140202699579551) (lf 3211591)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 4362543153) (lf 8560009910810986151962) (lf 4362543153) (lf 4362543153)) (lf 57731273252903)) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 1417261) (lf 15435956326) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 7969840213335401267248) (lf 15638012101) (lf 15638012101)) (lf 8523735143)) (node (node (lf 47832447049751) (lf 105563719991326) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 8560226075896518934540) (lf 34638441930791) (lf 34638441930791)) (lf 114912791167120) (lf 8523849793)) (node (node (lf 14832607393) (lf 102266661453876) (lf 14832607393) (lf 14832607393)) (node (lf 68723570810925) (lf 6936804515414115024916) (lf 68723570810925) (lf 68723570810925)) (lf 104576584816600607743361050) (lf 3260711))) (node (node (node (lf 319495) (lf 3342685) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 963882477960216652) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 7231916398394055458848) (lf 13356277955) (lf 13356277955)) (lf 66527500738601)) (node (node (lf 1187857) (lf 138547525812270) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 846758100450377748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 8117423177522647384120) (lf 14698504331) (lf 14698504331)) (lf 811059)) (node (node (lf 3825410071) (lf 98967589650476) (lf 3825410071) (lf 3825410071)) (node (lf 855785096552431766) (lf 6125039686479826386958) (lf 855785096552431766) (lf 855785096552431766)) (lf 102762974726246480931749908) (lf 3547567)) (node (node (lf 52229017165847) (lf 139650057355316) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472877) (lf 6493947550754970746902) (lf 139101174472877) (lf 139101174472877)) (lf 139103053766869) (lf 3522869))) (node (node (node (lf 598057) (lf 3228009) (lf 598057) (lf 598057)) (node (lf 1035927981128999046) (lf 138552290541646) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7822338331541218279556) (lf 8191327234213792120864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811083)) (node (node (lf 11879456909) (lf 14228168788) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 882808887701962812) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132676) (lf 8117540274411494113342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1892567)) (node (node (lf 14563942553) (lf 1135001672419770412) (lf 14563942553) (lf 14563942553)) (node (lf 864792845495992488) (lf 8560117990604973473806) (lf 864792845495992488) (lf 864792845495992488)) (lf 12617996333166656798742) (lf 3326223)) (node (node (lf 122606352326811) (lf 138550679928886) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823350956079) (lf 7969741119849947774998) (lf 69823350956079) (lf 69823350956079)) (lf 69825364418639) (lf 3244349))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 126458199326806) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 7674674288259443916838) (lf 4899528773) (lf 4899528773)) (lf 8389501029)) (node (node (lf 46732801122323) (lf 17046741118) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 7010438364923710062604) (lf 1482805) (lf 1482805)) (lf 114912858267791) (lf 8389566525)) (node (node (lf 14698373275) (lf 13690830894) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 6125012668180596998164) (lf 105016045559963) (lf 105016045559963)) (lf 12691900403601361141784) (lf 3490079)) (node (node (lf 8191210140627843104918) (lf 119859250413626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 7010609507207108591638) (lf 105015911309471) (lf 105015911309471)) (lf 1144036915261587614) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p24017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x212a3f2c7e5107d1fce3f287f290c71f94432482f8fca20ba40ac7e510291ffe3f287fe9087210c43147e390861f8a3dbc8430f6d1e8642187a08f2b210c3ca4731911e1cc23f5c88f0fd51dee447877a8e5f22343974799911a1e62361c8810d8521c643f86c290df21f4361486b90ee1b0a332c8710cc91d3643786648e9721ac33240618e9a01823a2c74b00c11d0e3a280608e731d0c030400f8e72003a39ac735001d1cde39b800e8e671ccc00747318e62003a6a9c44b0d021b4c2678091057e08a430743758df20dd21bec6f906f90dde37c837686f71be41bd47038de61c0a389c6f50e25167637b859c8b431bdc2d045998dee16622cdc6f70b35167e37b859e8c1b1804306460f8c02183a221c04908851d4602287509a671a546a94c59808a3162269c27b09a534a613c82589a4700d469944bb808a12ea517c2791a51280613f8d2284b7011c12d425d808e0972130c04704c111ee024847a88f3012423c4477809211da12fc04704bd091601b824492f7170c68140b9808602e205ec043017904c60228130826701140994137808a04da09ac045026902ee02180ba816b010c05a40b7808602da053c033014d046601a8118825f01140974243806e090a125c0370495091e01b8246849300dc12444618072118222fc03908bd118e01c846288cb00e4232495f8de62802397c72f001d023e2408d78811b02d4046808f0ce524f64af893d12f60b644a5493d85ba0b8449e495f945e266c16b895e9b3b051c6ce4c7598ea32541918be689f313e4623841f187913e621084231929110e27c844308f1280637b86f9140136d6341822f05591f4e30186a304a2188a3a0c7410fa536ce6a482ca8f7b0c2415687bd0f5321d43d44db184a231f267ac29319e936be16982ca901721d44054dad85f60c226d5c6f905260f841ba4da98612213642688750f793596148838f1ac91e9e42588890f4d352e3d887d89a17342c36142cf8d4609446a582ce9b4f21d4426474791061d1c0304da5902a082c3f2878a9af3144c6bc80609b47054c03e4da1904a1db6446876c90f3225443c86c29b0f082c6c387709b3f033c1094d9d806214cc6cc81051b37209c3b1c88f0ec53666244857e9b2f1e1c1094d9594ce16dc5204d938b6a16cc51c4d9181da048a6c7ca91149a16c4537475182aa04ba0b7c16f0ea11f0e44487c290f7222443d86c29053220c4144d8d8f061d5e44687569b17082c6c4c8291b0f220c3c34d8590ae1f626a1c787041518862ad8d430c41203e4078d83911e1d426c0c15f01c601f26bfc0e500f935f601e876f024535ee3ea87c08c530184314882a9af31d1c44188108f23220c3c84d7781b601f26bac16100f91c362e6870c9ae705cc678c3b119e135c637b82fd02ca34042cd87dd8fba1f9c41d481f8b9a1c12404c889103d13d634d850f0cca202427a4d6f81ce01f26b6c7e70fb935ae3e2885790ea215a69ec6651a7a1f6269dc6f907ca34ea6b4c6f905fa0f8c1ba4d679a1222426b2c6f9079e34ea6b1c11f0659358623586209abf127c03e4d599ab20e1a3bcc88d0ef135763c48d5b8c5201826acc6710b55355e3c387cd91061f32434c2850ca120264348895101126be41687d190861f423d2c5270ab91d063a087a490db21b433248938d9e26ba39dc73b1125137e22e84de9aab05cc1ff4d518d2a35426a9c2970762354605282bc9063227c4184d4f8b9a1c226a6c3b50b0f1a442c1c5cf0e1512ee07c813687ff0ffc1c142f38b0601e42c342ef85e601cc17744b7897612dc01446258c061892433c74110ce199241cc665059621a444a87ac8c9b20e43268d128e7b1cf441c4833814a0afa25ac895106512c625a84b10051147628e8832900b21d440247b58a4a16c42cc473f8e7e1ed26a5c6231a931ebc42ac88910a9351e14982ca9a8b0a3c16c82ca86c30d843324d4390ae21d44104d4187ea0e0269fc665106e34f643a886c9a770bf41ba4d3985260bf41be4d379062227c44847b190ea1ec269ac0bd0176007403881309a6703d408c4259808e09623a4c40f069d18a6439874889a7011c314825a811300e404484d3014d34c6023827b04b1316e3b1816f911e1e120b6c16f001205b262cc12f0dc604c262bcc5718b2120462d4d2f8d6a144a62bc483091a315a696c03502b201f2691c62f0932348a695c221062a090a694c2210489349e0b084a51a49348e0238d229a4b011c13e807c9a470974013847a9a43125427d851e9a3f012424c807c9a3b1ac435a8c5c8f1f223c3c74d1b84f2011c110825c9a33011c13d825e8feb22343fa4d178de61f4c3ed87410e7a224441c859b0b3a1ae432b87029a2b1a2c3834d138dea0fc43894d11894601f2687c6cf0dea148c32ac6550e0622443a087d310ee0dd433086c28cab195432c8d0d8d860dd4685c87b11121f5a684c89f0fa5147639d88a08a33146403a851c9a0f1c1c33583809a0b19ac3864d038d221c32680c16506f933fe22b80288bd317a425c85a499fb17a467dc4b90b5933e622e861a99ef22843eac8950fa933d617d837499e7127c3284cf1852e0e12677c757111a20321b0c89510d10d7e1b0807706bd33b617e837a99d71bdc29285b30b31227644f889c99d3045c18a464d8e7a229a2dfc5bf0b490bde038807705ed192e325807b0c99) (q (ReplayFast.packedGroup 6 0x1ac7154e2d8cc60df2715ce07154d38962928a6a9c370d5418a49fd8d4e1c4a4ccc39510ed24ee1d28de680d7386c512831d0b1e16bc0d8806b1c4624ec4cc85f5140e05944fe859b0b9229924ccc5af0b9a266249dc31d0362163c03586f7107635b471283e305fa0594435837710fa0e2c148893a9c531a4c4ab493b9276389e34987069c4b0c740d8858f00d6281c711c3f90752341a710c3bb0e0d387e1dc8ce89c3b0f9c149887c8cb319643814d2b82ca0dea4fac395137126664cc816513f234ac4fa49ef82ca27ba70dc6dd13b5253e342894e9c1714942cd4d178896183a52bc241063128fe1d6838093fb28fc2ce85f5146d26d61d6838287130e245128729154926662cd859d0a4a12b452b465d85fa0f8c32e438987122a9a39fc7c70d85199605584a905a21cfc33249978f9a0d4a1c4ca8d1c1e0e2449748898da21a1c70543899552276c4cc8389111126263428a4891131b6c2d789890a4e16bc4cb888893131bcc4da89fd13120e540b28d16871301ac1fc87190cde0e240ca8380933301ac70c85af13b61b6c4448e1b132f1bcc2d78e1d107635b4503816510d6265c36289989c3b16bc2cc859b095605942e589ee9c37149c54048898de622245328997140d38661fc83a31bff37fc38c4e1782ca281a70ac6d10d9e26b2709c6a51a25157608f85750ab926264fe898902ca21aa441c14f025d01ae0358aa68cbb20ec39e8d6d114e21f432e8d128c9b0594441859b0cba1932708c2410c2d01ae0358e06929f1a1c4a74e0f8e362a92706c2510fa635ae6b583289c170e7c3814e098c0621ea703caa51baf1c6c554466d8d5219b26aec1170a9929ce14e8384947f16742cd84ab0a4e28fa51bc4ad095628da4cdc11f18110b3605586a90599265e0b282fd1bad222636286cf14e501ae035892e8fbb3574104406b951a1f7436c85af13b622242e5806b131e059437b829310d6220c5538a49153e1f6435e868509561a8c432406b940e382c1d385f50d560e04338829705360a741c18191031a05dc21b8435050e0bc403a806b00c601c407380d90b1600a4284843f0a99222636c85af13b6381c704899b1c12059417e86f7130a265c36785250c062222703c7dd154e263c37b85af13b60fb470683a71c0d38364ed83ed0db2281c5358a9f154a094470585f505e62a041c08575053609846464e0b8db617ea3eeca8d07f2257c2d789db1c16172c503898f14920594255886b0fba1672705c3f90b5e382c4ed4dd79106166c3308dd69c17281c4c78e099c1229aa703c38b07720ef470582fd02ca381a705c9f91342251c367852505f21a1c3818891106233ac32f885e9c130a4c292888294cb149c2928a648f4b047c3d24e079a2e0dda702c1550269380e1848e018f7e1b0a12fc27d04bd37fe33783809bfb09446424dfb822e152a6fcc15d06c937de08b81ae982701c42904b6b982606ec5b54df582a204ba296c52d10f537ce120868f0c3537962598de49be31a4c6f7c3c90e1537b61c7829106f137ae291853a9bd312cc2e285aa9bcf0a5c1c04de58d2a02942724de38fce20426f0c17f074e35626e0c43f08ed16f62de8dc11a8a1174252858b02b6153a6efc27f04b11c1634587049bbb0f046edc5c70e1137661c587029baf1cf44384d01889634026eac08b0169374e07c8dd182a604ba6e7c1610b19373614586509b970eb41c34dc9850e0d722adc55b101220d23dbc45d0b961522173c7450f6e0b9a6e3c63719db1a046764d018b6234043da4dc5914212d43da4dc38d0e1c0a6e0c5bd08ba15226dfc7310eb1137e34684de9b7b022c05b4dbb8cd21c126dcc3c10e1536de1e087089b2314ec6bcc81b109d35c61e08d149a8b1a3422e86148b871a442e187049a73036c05d4d358d2217243824d2f8a4e16d425585989a571494175c4ad0b310ba617582e900f9340629d8819106933d607c812e99db112c305489f85260df244ac2890ca1223e06c80ba8cdb0a3c43245078cda141a446c43f08f5222643d88350b35221e39787388f6b12ac3da408f8082023a27ac4a909e919563798654811b010c04646218c061882441c3e31ae1220601b8d2a859f180c167474984e61d2243fc48d1a5d21f637c8d0090ef1be467a4875807a3642439c69d1a8921b60228d3490671a54419486b87c234e23dac6f70f690de637c83788c1718043054103805a040a119c02f046508d60178234846300bc118445180621142226c0310899113e018844e813300ac04c409b8056026a04ac02b0129025e0158096813b00ac04e4123807a048a092c03d0249048601e8120820f00b408340ad807602b2057c03b015d02c601d80b084ab00fc12a4257807e095a129c03f04a5042e016810a821300b40844105805a0412430c6f919d911be020846e88e30104238446d808211b223ac04108e911ce02084728c47180c3114849912a212242fc89f10d5214644f88508e6b21cc39a47ef90e61fba3cfc8730f3d1e4e43987928eab21cc3aa484590e62182409c87310251fee43987fa8e67220c39947f99106217a3f6c8830fd91e76441879c8ee3220c3b8476591061d923f3c8830ff11f1e3f387c68f7f1f9c3df47818fce1e0240dc8451035201e42288068eff21143bf486590ea21b2425c889110d1eee44487ba9033222440c483f9112) (ReplayFast.packedGroup 6 0x131c04c4f2382aa27ba019c03301ba01f26cac7eb0fed21de1c683d110ed364e1e28e6c9b1f364c6ca8d8e9b27364c6c7450d8d56143438c4f2183e227ba78fc55702453c76077830502053c6e15380989dfb09a477e4e5f893e397a6c4c20b1b1215e278cc13d01e606cc6c381209e2f03bc0a385311b3704146cd85789e2b03e43a84f1384ca087c11a4f1185160a0c30b4e53827603b40e58e529e1f082c62d81049e1b124c2818dc09a23039c6884f0b893613542a3845e9e13021405648498d260f24383460d8c1a21244294e37818638da783c9e307ca0f544e64f058fea11ba781c303028a040a780c13b1dff03b40904efd863e0d3a77dc4a11cfd3be618382309def1d9c0824ef581aa021c05a42bf806e00cc15f4ef3810602522a1c15b0a86163272ec7631cb93bc643287d906f53bbe03c807b06cd3bb60918da10af13bae3c1876d02413ba61a4899c9dcf18dc31c8a968f7334243dc4ee5827a048a771c16106cd3b86331859e9dbf210c3a24edd8a4e382276dc49b1db3038426c85209cf7038473d4ed781c2146a286c1f30a190dde41d8d6d06ed05f625180e70a3d05e60be8179005118a631485789dab1fec4154ed38d1e1852768c1550ad204ca767c1550ad2125c2c44ecd887e118a765c7ef10553b263c2876302053b1e3c382109a47053c6914ec58442090a14dc29b07013b0e30d82850c293b0634684570c353afe34a82be9d571b1c7554ebd81ae375275dc6710b593ae61d787069ac3180c6b04d379a6e167a75bc1530269365e3a38d969a830ea46a04ea99d5218326d6c34b1b5938e6432886e9c0338e417c8e009d6b369c41b4eb3899e201c4274eb1850a092a757c2f910bd3ab614883749d47172c7514eab8c76182a754c84911093a9e08683149d4b17046fd4ea388ba153a708c68f1c21105e0618417036a0822750c46d1d3f1ffc3af4e9d803e3a6e06b8e9983c202d2274c1550ad204c2270c4e90cd213826d2c0d11b4a144274bc29b070d3a561a78e938fa21da2748c68f0c2d3a3e27f851a9d1b06c405a46118056033439c44d78c22135c2304e8b9c9e1d0a744c66b0ce21392743c15d01ae357a742c4a30a413a0e18881189d031294328450b8ffe1dda283c5070a15272e1ef83d107ae272a733ce670f1939fe07385209cfb01c42c54e7b89b6148273cc0e10a3d19b603b866c9cef048400682529ceb39c40824e7382ea169a3bcc5910ef139c63f9876a9cdf057c2c542bb8cd219c415d4e6d8d261c2a329c28b094a194a735c47d0b0939a606a80870171399e3cc82549c5703547154e658eca1d6a731c61308c5398607681049cbf184c3294e5d8206396e00480949cb328ec0824e5781de041272ac4fb0ada11da729c8751ca31dbc727c7630209393600480969c971e543b44e498646087c12b4e479b061d62722c71b1451390e08189fd02451df619189cc82d703cc0b581230ee21df23bcc083012a05ac3bc874e9c83021c06a80b69c7f0a041234e3d822e0c5471dc3190506091271cc2f906860c2271bc1bb027a3854079875b0ee2048a6afc0391abd38d630984649c57021c0534e2985fa1952712c0f30241385e06280c31885385604280ae9bdb03440638b409b87057410e4a77863a0d92046c0d9011927161988134936326c44e286d714ed26c636486cb13612236249888c8463087c11845a3856a0912035c06b0b8e2a9c2d18e0699e3054409a40bb81ae02ea532c10313fb1d8c3b7494f87e627f22d1c5a30b8e01aa0eac3af03a9168e03585c50b8217ac2d18aa70dba276c2d786f30e2e1b6467889b50706253c70a838b0e06225c5408a6b153e26e429182f91c1101ae0358a8c946f0ea44b9c3f507051e061fc83a707051976291855c87131b3c6e1408f88020e0a035c5af0712023c2e685cf0cba023c70b808f00d61e041c4808f00d625cc51b4a538d02345a51dc7550ecd25ce41d8d6d0712023c03583c9078e281c6f68973128128de41d8d6d140e37b4714870692e70bec1c683768f030f741e989728cdb01c417a42078956133a047c08f00d62aa43918aa4840b26e454b822f12ad023e36e83890b5e023c2e685cf040a17d4532859909562922102ca371c4a1662047c389011e058c1da81d58e0e19ac1c3408f80d6276c1c485af0b9a173c1da866d09d617d4532883b0f0220d44048837100a369c1ec8d151502047c2b081d5040e08144768a6b14922a5c25586810da6112c266860b0c1e09c4047466d8712173c2e685af146e0ed441b88051b4e1cf437b8d1514b6263c5358a49152e1aa430086810e9a19b414689570d26354a4fcc69307661c1a4f7c0f90261193638f8aa8871301ac3268388930b0be41954953851e0b32326c71f154d0e26554858f03621b741c48aa680d728940358e2b0b9a19321dfc693077e1c1a326c9530b5e19342e7865d94d614943da89ef0b3519360d8858f0bfa254c2d78aa90c9a27e432e86e313b5193629286e313b6193450349538b1e06c42fe8e350b9a1b8c4ed83a90b5e294c2e78e371a26228438383a90dee19ac33a86931c721af42928a3b12a612ac1b0828f130938e62cd8163070d38de32d86a70b3214944c24a5394ea1ed42e78a529c6b06c42c785fd0dc6276c39e88a71552344c719c6a7131d38c611786d50c1938be17c887a9c57))) (q (ReplayFast.packedGroup 6 0x34fe3018cfe98c7149434e82930df219ec5e882950d7e20ea628c28d10c931266a582cc90771be441a883b10f635b4330837c97a316c47ee42958b6212ac5e8422798ca2d340e98bd281470a54113409f8146027c05a4a518cf619dc5284c03895e13925fdc0df014d2f4669f8fdc97931a2443242ed850e0bb25b1cbcf03a62d225aecb451796074c6284b4b81f23e125a1cb4b17a2074c6314b2f9686300c0e18b2e968706fc0dd8b62965b2cb46248bc903a62d0a596cb5d17f6070c5964de7847a0ae21d5c3ab1bcd3f8e039807106c93f8675d83869fbf180c1288fba9fb31b4c2258fd91fbb1494255859e8c2b16c430a4fdb90be211a7ecceb50c1d3f5e14383648c2b1b4c33b863b0a4a112c255860b1d6a167a11dc68d0c2a08ec30b4fd59a7e167a098c15502613f4e32886169fa33b0c03d849f0486185a67fc6f70a4a21e2679c61719e6186a11dc23b19fd3b0e30d8ec30485189642b86249f9f0a4c17e825106520b2c7e6c7b10f893f2e07a8130938b271409a814f062905e67e581790b4d3f2e25e85a49f9312cc05282378d2a139a113c237044d3f1e25e84bf02f200a408681a885770c6c15d82b9031e16aa6d9c2511b663f1a778c6f91de11ee61c6822f1d5a1ee46d64d6b84a235ac75fc6370fa538fe34a8ebf1c7e0af27e2c3931f89183633b86350c1a3f1e31a87d29d5b0bec1c98eac9f8b0bec14883750fb21f5c3d487bb0daa08bc6da830905a60d0421946658d52199279fc6031e7d001e0a180068aff05342bf4f9983823e62224c14308913d2e09e8f4a8af7051c2bd4f0f82863c3a7e1c4950a3d3f0624d852089eb19ec27a429987860a627d9c48d1f653ec62488fb09bd71b3c6f54f5381e63d4a7bbc0c71eed3ca60428f288a1b17e428644178292105a740c28b1d013ef624d851a9a031b4c680488184f222026f7c2fd1bdd11b6241846c9f5705147d54d7f808a35fa78ec1451e393de60638f789e37032c78d4f2b818e3caa797c0c71e5d3c9e2458f269e3f050478f4099818e026277cc2651df13ed60a181049d0f0a2c743406b8ba601aa722c7231c891936395864c9c1f1c74707487f81a621fa7b3c1551f7912661428f6688f3126423c4f45850a3ed226bc4a309ad13f624c84fc8b070f1c2c14d05875e341279cc15f1e890446088854c9cbf0a1472f4f3185163d8a766c49f1e61097613f825c9d57127479c423184ca08c2741c6771d5539560ac8e829ac31a846b04e17892a3952709c0c71c2d37b60698dec938b054c4e245e58bca384a43ac13b10e921ae37c886a9d83124c7664dc189263702221c495088534a61108d28945f00dc5174def85220f941ba4b5d837606fc5ae4d9b8cea29ac33e89510cf628e433c8d9b14dd36b63658dac9b37173c6f74833828e366a14cc24110663b0414c82950052043418c4d75850e35d27dfc28104853ef62b581329f7721e43e083289ecf127c7b34ed59daa15e2236c55309da11b22d1c07b00ea0ad42d1801f014d11e631784789f73036c2808fb783ea36f271ac49f1c693ed630982469f6713c42884fb184ee05343a34faf81b23752677ccef0a213eb621082089f570c140854fa98a0234e27d3c42304253e960da8f089f471084109401b80361182688c2891a213e86073828905e1189e072852089fb189c27e84789e1710fc7854f9f8a023e7606d851a9aff05446bf4d7b85fa0cb46bd83749bd716dc6f54f9b895213327ccc0c30f0e1d6c10883df016139f61e08d4e94b301d473e45f7924a17dc52c4f97922a17e44f94f958d161c2a682cd0507013e4e3908aa69f23047c4ef4f8f87ea24ea7c5cf8b0b493e3606b8dbc9f17054479085aa9f1317ac2d24e5181da39427c3c487087a13b47a44e61827639827c2c153066204ba7c1c82b0af93e062648f7f81023dfa67cc68d19f13dfe06080969eab13b47aa4f7d8062121c6ad4f7b892e01f27bcc0851e553dde0e68f2a9eeb125427f84769ee7140c0f48e409ee31ffc0304f6f8dd215f27b6c0f903493dae6ad82c18f12082a15cc2b90cd60b02224c08100b2360c3b1809708920412370c50b08e1193e370864e9ed3057c0194f678c26193a7b2c4a50b193b2e76585789ec705841b1425d8c5e0972764cec904153d86252858a9da7090c76982469dd70584727c4a50b11005e77582088027005c009849b1afd15ee2bd8e4f104d3d7e21f849308bd3d7626c851a9eb712742c24f59819a131c04b4f578106025a7aac48108d93d4e09e81b31b0e048a77fc28b00f91dd63e887749ca304ec7288efe93df07644f74f51810203040574f4f89d614427a6c49708ed3d2e0768f0e9e4707b47914f498ab211b268fc2851a3d3d1e355871886cf0a2c1b34f458942162a00ac013002e01f2008c011002a01f2799c1f11e6539766c18e5c9d273a4c0854f438996025a7a0c4a101ca146a220c44108c13cfe43c88530c493cf6250851e9e77128427d856308ed3ce626e854108bd3cde0df8ee49e6b050c72b4f338ace3c8a4d7c4a102aa159c2c24007805a084c3c287870ec61d1c00381048aff15fc4d783529e63184c2304f2f89e2070c0574e63893e398a796c2c901593b1613c8ec49e5713bc0574f29838e0b14056402180e601ec053802108bd3a2e0168e8a9e4f10f430f846e9e4b07cc6ea40998102) (q (ReplayFast.packedGroup 6 0x5d43718f9512f606a45438a9d149e03f429185751d06112c427881b0a7917f636e8a931286327c19f821715520f042fe85af0b9e293c34d883f9a2a2a7234dc67b0956149430a8fed1d66058c74445fd8dba250c64f8aa907823e5454e85fd1fd6293a2fec9430d36327a19fc6dd1286327c1e08935067e0f341fa8a0d132a17f46ed8a928d370f0468145fd87821b240b28aa918c60e6e2c38a4e867f1b7449a8943193e0f04295833f141a3e3c2f88a371a822574549899502c60a3433586f70dc61c2c55482f3150e17f42e7867d0d3a15d42ec8a4f15de0a5219fc6dd1286327c1e086c90df22aa465c85c71f2a2a74300869b150e148c19f89bf05f6217c4238e831a06293a19fc3c10b8e3e541aa839b062a0c4c8038a2f067d1a6e36e8943193e2aa41e08cb90b8e3e5454e86770c021be42f48a610d362654149897b149e12a441f8e8299b334244234cb98dba250c64f89350df20f04364852b152614940b286e305e62a1c2fe85750bb233645778ce106d621c439e8bd10b36293c2d78d02993f023c36e8a2a97ef17cc7394ad98b8e2b5e1e38708933b059437c8e1d10761f5c7f385a0928b0f1c3834943909a1b7449fcf93155d24ae3938dd6924b1aa42548866922b2bb4686490b895a3fea426c7270dba381a411c6031fdd1f1e1d390088be305fc1d389728bdb18ec54a45ad8b8a3f221ecc2431fa23f4a1e8c0d7016d023e49f808f202e1a4c1e48fca879705d41e543c58d260f1438342bf8ce212f425f82bf00510e6e2e38d92859b12e41ec408f811e24fc1e882cd07360ed42e383c70e461c14506895d149e26fc4268a9c87b317c42d443cb8bda169a1cdd021059b0b3404783b5202d0b36047838b127e102c364852b0dba0b341af8ee90796171c36d82f3073625144cf89fb1392148c2ba8ad915ae3804117870514050e6e36e82cd127e102c04783cb0b8e3ba436d83d90a560bcc1af85ad02ea12ec1cd89431216255408f857517ed16b62d3893e87b33ba449f85d30be616b448a899f13f627241ec811f0cba0be419587c7104516b649f85f30ba6023c1c586c90736250c4858955079e0bf432e8523124a20721cdc52b05e6102c04783cb1dd20d7c1e886c90e0a0e6c291857515ae406c6d6899d109a27621cdc9d5079e24aa166d027011f023c6ed893e811f408464f839b1fb224fc0bf8dcb0ce20a340478eef0b5a1ca420c89df132624cc5428ebb0a46174c2f7855d14be20843d882cc8b5b17ac2d64c9fa042408c29586db05e6023c20587291326277c54282d7069215d464f90151971023e49f8ddb011d408e394895a811f3f6449f902102fe023a7ecc7231fb1406e4e88a3d0a4636b27ecc72d15521cb480b86dd140e345439686c90df2255c4ed8a9705fa359481185230db62a027e5c5c70e15354e0a78fca927f1c8c3968aa90e5a24fc6a99017203a406c4fc8fd8a037405c1da893e9fb3149437b86c90dba34544ed89b9152e08144ab8601073238026a9c72d205624fc80b83af03aa3ae468a81630e1219d42d78191151a2a5c18c82291fb120e630186a304a220e249fc723127d31464028da70c021a046288d52927f406c49f4fdb8c021a047ed8d169af3112c3408d791a2d406e4d99025202e1b2437c90290dba4074292901b05f61cb44ed83c912ae35943eb8e090db22a7a815c3d10e5a2922814d025204f0f1c80b5025a02e26cc38386931a2a1b2437c86dd0e5a276c4ab8a8d152e0bf46b28525204718046854d55876a3552492c6f90faa249249fc72d155124e649c898d045e1a0c307439b873626f41cc895a87370e6c1ce893ea043102c7228729155d40660bf89b49c5f26f471789de87a30f44394872d154e353450349b38e5a281a1e8c729203226cc34885cf0e161c141e4872d12ae26e44c78a9707a21ee280fc72d125d40763968a8ca0371cb44dc5019a02e160e3488582a02f1ca44d9c72d154d24ae4d98a7d0f722552492c66110f117de2fb89250bea24aa2fbc1b10bf217da4cdc575133540567f182eca02705945e842dd85c20b7449c4a6581da04ec5324357879e1ee2089c11306ae0c526bec731027635f2806c4ab0b6214943008681089640343a55011807200dc30d500982e60e0a777c40320113646364844b1b223a0a774c34b1dd10ae615c81a3063534062928d009b9f3bbc6e7500f93da16c44ff500d903214ea805c57101f520463b28810a01305cc4da500385fa1b3c801500782263f2a802c6cf0de6148c70446618cc21afc1ba50038a461952800c2291a2d3ffe2d98e0a9ffb123c2884ffb8d5221923cfc79f0f113fe6129879f0ee50b361ee82cc9fef0944439480f901e1442311c6970c72188a7fac0af1fe736341054a6594ca0482764c0ef02863b227f8c7a10e6d3e6e2878f9a9d1303f404881a49b5b1be417e8d0b1ac91ab622586d30c0212ac2d8867b1b4e20144328ced0d5a13326a8c3c3014a3a246a8484d8d120e34364822f089636b4426860e9103220418d4fef8d42219a103c5b1040d3b0e01384571d8534fe3648d3e9d07112c7414feb8b623faa759c44b1d663a0a7f6c6c908963a0c6bccd790a7d3fae33b85250d9212ac22586151d06058c42788071036133c29f80911fd303f40d6459f8fae167c7f3c65f10f53f96292816510762f4241fc83f0e95) (ReplayFast.packedGroup 6 0x20742ae4707932a264a33bca910e4e2a321c2c2050db60e121d4c2871a590e160ff87bf040a388c49983ed0ced081610287bf03fe199c1d48aa90b0e293c44287070709221610287bf03fe199c1d4816302fe2a4c30a883e8e0f19ac38343af80e20bc2102c6f50f7e07fc33383a90d920ebc44285250e42389c68a8d4d13722a5c1028a4905f23f6a34dc97f131e1a6c4c6488583fe1efc33382b187521c8415843af83fe0ebc3334851873e2224573893887b31a3480883d91d86019c01448038e4224ba33bc93305ce14ac17984bb13362a12333c32512562aba192c71b1f2507fe19282e70f7e24540ff89e10cee275c29286db13aa15d44ed83c111421c2468a89d10b5e36444ec4325922a0c946b887be864b0c9417e81ff0d9214ac401888b05e6199c54e8a9714fa1b642ba864b152a3b9c69f8ce310a6221442886228ccf222c4018525064a0bf40ff86f9122a1efc364860119fe217c4298885108e0e6c36c866711430f042c346678c9614ac17986c90cce18ec7418a3d148e15d4311885119c50e6e29282fd0d921be4300885f108e0f041cd488b83fe222c36d8a9c9117200c292832505fa1b2437c860110be211c0ff89150f7e0f0436d839b95523a0c1cd4851863e1bc2401c1ff122a1efc1e088030cee2a4c54486d90e122a2c2e78a411d06211c4288ebf1315200e1e082b19bb62a320ffc2e710421c8448a87bf0782245468a86c9064a19dc5468943125e14941f282fd0df224543df8a970c0233fc43d87c111421f5c1588957078a26e41a3832b02360f9410b898f0d4e21ac38981630ba607fa158c52505fa1b2437c860110be211c43d88030fae23c4476808f0d060ac46f789b90b0629242258a530556081a410c72113b519de48a8ddd0f7d199e54b8a4912f62a7a194c2510fae1f0c19446218a4a148c53d4325922a1efc17386c9139219dc38786d9140a281c31c86db13f615d45e483250e3225c433387d31c42215c2f8888b068e1bc2192c5750a461a5c31c860305ce272436485d30c4211ac4f98f970bde15744ff8821103a215c67f83250c452f263df89150cee1b645028a070c721b6c4fd85750a560bcc6718d710c952bb64e483ef12e119de33b8a0c922b24545768c50841f1cd43c4820d841a01541074aed85ce2bbc1f0899307c22656393898e92bf0f844ca46258c4a208239dc2510fa61bac19446598faa1cec32c8374927f21ac6c287d2922b31444af8aed122a24fa576c92b122b2f2437c82e70d921b6436d8aed122a277c5518a850a4621e467049158a561b6c17986d915da1be43df86c90e4e2a7c54085230aea217c4238817122a255c1de8ccb072a1c044dc8cdf0a7617142238a491be625ec54b49158df20a441cb8914950f0b9c5434c9f82c637a2492c29312492f2617382fd13be0b9c17e8a8692bf31445e48c9f12be32e4548893f0db22a8c69f8ce190a62a9c31c87d3132532e6393871b15521efc36486d9151a14942d9865507162a7c3018e090fae20d44378165125e085c21a83411f7609444c74aed8a560bcc3018aed0aea29fa64fcbc905fa31465058727140d2f261738aef93be2a1e39389da90df3b841be463d8b1e0da431e47bf90de1efc1da8d0690df023c437853d8a7a28aa530c6f9052212a45e4497b8d92371a4a1c5dd128521be04789e310de1b6c50e486f811e1b64511860305ce273417e86f90d92148c437885712f528de6a482d092f728944bc895d84a2188a4a1c3e305fa1be429281650f4e168443ec6630cbe342c43e49399d5e224232bc5b3096a1cec6758fff0cae058c6ec838290771aac2fc87188f7f023c3d4ca290e4e28923d3c3e305fa059441d46778e42281a2f8c99f1c4626fa1d7c3af070219ac75c451d8cee0b6471887a71b690cfe3908a2a85cf0cfc39082e7067e1bd44a186c90be214943d487bf0c0218244bd85af0b9e257428e844b0d0224e4503494f8bba37144a7451d93da28dc6aa816312fe24842ee894f0a3a166a49ccd41146e3e3c146816317a20a5441b86a71b4e24e24bdc9431b6e1ea23dfc3c10f7e173c68a8a03148a28dc6aa8163131a24b45e885dd0e7a229c4a7495d8782281c4dc8a3706aa064418a47bf9f2a2a5a3d4c5f1067e023c4a182e713c6355448f89790bba253c45084b50f6a18fe6a68a168be30b9c4a1808f0c7a2a342f88a068c7b287c4f1834d876a376a173c33f0e420b9c31e852512860d341e0833f0dea023c36487a90b5e173c3df863f152e180447888ed149226e415884ab05f6255c43786931c663142433c6810956180437a86c90d4e0a4c80688670dd2211c67647bf92861ea42e785af05ce18f4292834d07821b241aa83150626292407e82290c7e35e454b463f8c7e0d323d4c2e70c7a14944a1834d07820cfc04786c91f2a2a5c47888ed0f5226e41588e6d12ad0ac61c982b08f530f047ca8a970a4a160c1aa87a914920c54427844b0b6203f440d853e8f530f047ca8a970b061c2c1aa8a490cea400418942e7867e1c844a185c71b6e0b9a385c3c70e1518fe6b889428c7b0cfc2fec721151914f63908a24869b0cfc39082e7811e2892158c2fb05221bd43008683045e21bc3618da70f521efc6b68e311b6a0ac418483750c7e18f4065834d07d20b9a19fc9430d92327c1e086dd067e085c55485fd0b8e)))) (q (q (ReplayFast.packedGroup 6 0x191676f864490db1ed475a873e90cf17142f445a5897217bc2d245498a9206642a6485f94763982428c4a31dfd202e13d822504b113de40584f68ee31dc43ce8e76908f0204056471fa0422aac38f8aac8cdb102c33643ad875a33a2314c5270baa0baa185c44701fa153a001c53d000618a2173c30b05ce28aa1a4cc5b02150b9e810872910a2211c39683490b9a1b2c36382e690a30c2c07f8a712042212e1e38d4e908f0c2c07f89b1069229e241fc0ed1d150da6132836890431b4c68b48038d1a3b0a3e3c0c71f651efe0428f768f53031479447418b8a379239fc6d314a51cee1fb87c68e471b4c676471b8cf2294232bc6831c6118f60218e8686af0d642fe434981fe0c2c17e871b0b9a1a6c6a7870507160f1c32b83490c7a0d5c31d86c90e5a253238dca1b0e5a29d2383c3c3022e295a1abc30b1462270c1ab89608d931a0c718822f1b511a6e2e68df08cef16a46c2895c86530bf419485a88cbb0a4c69e85a88caf28b43968ab08c7f0f84487460d85fa1be4291811f0c190d261a48347134d18f64e1872d134d167e300859e8c431ac4568461b946a1cb455946178d22388230ac293189216a2306c73f065517f6142831a86fb0bf41f181b306f917c61288a371d7d177e4218736841f0f8c10745a985fa36aa2cfc22f1c0515de0768e428aeb0a4c1ba43cb8b8e0f2a230c43f08c110ee3ea84b50875157608b8ea28a7b0504776443b9c5a1682203c2211e890f6637c86a705262192192c6f9052219f4432430b86160c921e4c49d0a9d0c2e1e4830b0e46353c07f8a1887931c8473e80ff14d50e161c289a4873717041e543858786252a185c71b0e420c2c5534369843e399c11a430b87821c84184c72314490b9e38289c0856f1c1454b42b394c21f62158cdbb0b510abe35285df0e25091e039807106c5090615982b70ce508b63a082ae845734c421c41ff85b2254a047c14f026501ae04782e701fe273403583c103fd01ae04782e701fe273403583cd0d9207fc12089d70b0e274411689e11c460ff44e4896b1222059411542419bb607fa116c2e701fe2082115cc6313b507fe1738aef01ff03fc12383b503fe023c03580ff045a100c48f82471a2a28841158a1f0db628742ba85d91a0218fa116c1ff011e14f2115c1ff011e091c31e80fe82030d1c4c240ff84820e2c12381ff011e278c17e88d311a201ac1e686c90a560f241e3894913460d1c75687d90fae1f6c40287bb10961cf4185830901fe0404114822d045e08ac510868b0e0a185c30d85af0b8e173c3198447093e287c50b86f108be3f7425586890aee10ec0b484cf099a1cbc308424183fe023c1238d151442180412089e305fa1be43648587142e0ac450f852510be211c4bd86d914450ac66ed8247811e07fc3d4424183fe01ac173840683ff01ac0ff83f9074e0904123883f00d607fc1fc824704820e145498aa91a9a293c29286f706d21b243008e830c2a211c0b18eaf03aa17c2123c1ff00d60fdc12382b107361c84524894f125d0e6e390898e856309046a681fe848f090415881fe848307fc03583f90ccd07fe03583cd0d9207fc1e08d150b0e0f6417e824107360ff4123855d148a3f94496455d8a4a1be4364860110be21ec42387d71d0625fc70e89208737090429283d903fe0f042c38d1500d60f3436487090b5e083c2ae82170d360e6c54e8721152d0e6e1cd872110ce29222aec803126909061ec82fd0df207fc1e085871a2a1b242ae82411512290454686011d06211c42f86db0c4115760ff83c10e12171c2fe8a9287b307fc1e085871a2a280c4f6824113fe403c2928a070e42364450685750db627ea120cddd03ff01ac0ff8c510cce0ff412082fd0a4a1bdc3648993126638743eb8e0905771b64551424180d60ff429283cd0d9216cc393892f041f0bf437b81650f4e167c43742058c0a181c1078aca83ff01ac17386c90a56314437c82fd0cce0ff410282411522264c49986db05e62a142918575023e07fc15c8a5f0156178432e881d10f22aec4368ac4857317bc67d42418cee1c9c03582fd0df20f3436486db0572255c5248a81077a16dc291857520060e544dc8241152e18042258871103637aa15cc2fd00d60f343648687072e0a441ba82b90fb21f5c2db88570f8625fc39d86d9148d0816035866707fa314437c82e70d9214ac1028a91132624cc25985c51f120bcc54285230aea047c0ff8de8840b19dc393806b0cce0ff462886f904090ae61ba8d670e05091e4978fe51491046608c8077048d090670882411be6127c36c8dcd112a0ae415d42058a5612cc2e28f8905e60b9c364898f125e2a042918575023e16ac0ffc2fd02c612ec4358ac51a1501ae17387bf03fe01ac10289df1c4620844f043858b8e3782102ca8700d707fc3df83a70f7e07fc49d81ff0f7e081471182e70d9214ac1c2855d07b2363c33b87810db237fc37b852502c605cc2e9859b00d620d455186031c5d0f661c281ff05360814306838302ee05ec36c83d88c1b15741c281ff0f7e081471186c90cee1c1c3c086d91bfe05cc035895b15362a9c4de8aa3045e1832035c5250dee1b2439385b31372255c497806b10a115760ff87bf040a05fc3c0438583fe08147779019136a07fc3df82051c461b246ff85d30db6188433b8707070a1c9c32b892f1502) (q (ReplayFast.packedGroup 6 0x75455082510706027c45287b110e62a9211dc28b06c50756038809302fe25cc4c886a70dea0a5c4ac828f1d2e075454c86010d0608ec04f88a51146369c43287c3094e09244dd86df070e2a0c3378261052a0a3431842959a52096413e8312851b024c1fb893100e205fc4b989dd023e0e1c14e829712b22a643418e9707e623ec47b8633051a0c4c1a0832b0d76182c2238445124200a2146c28504890986049823b07ee24c4038817f12e6277412489bb0dbe2a0c08f85e3138a2644353809f114620243e1870f08160fcc233855f0ac21b0429385231ac60cac5478a6d049e0d047f08d590afe0c542ff84fb091212342a38c0e849301c4049817f13221a9c11d809f1146075454c860112e6277437a82f90daa21ec36f8a830a4e148c5478a6d0b82356211dc07102fe0e0a0eac07102fe0e0c0bf89431a2a2aaa0bfc3a70125027e049807107ee0fd449889dd0bca344c52e85e30bba2a0c67e8a8e812705fc4c8809300e2027c2018382813f024c03883ff13ba3a5c0ea829712b2289c16b809f13760d7c1a18c95129a3efc68a8c67045e2a6204fca27013e1c7a0eac29712b2289c0388399073a26ec0ea8aaa82ff0ed4438417b955a289c0bbc7251549024e51383ab012627745138071052e25641da809f1a2a3a5c4dd835f153209241cc8343045e319a04fc07103a9024e4988a27052e25640388991051e23e447a86dd155a1c7c39283b5069a353c0ea85871a2a26ec5478a4b14da2a6436a86a480e301c40bf8a8e80e3024c5138071076a0eaa038c07102c6024c51383f3052e256455282e1013e26ec1cc82ef1935027e14b8959144e2a94170867d0dee0fcc51f899105de0a34335869d19362b4c1ce8aab0b061c34525829514d901c60bb81730126289c1508aad0dee0fcc14b895906fe10044ee8991051e0b5c55282ef0cfa01c404f8399073a26ec5558583149612ac41c894e80e3289c4ac818700e20e644dd8319062a0a0c6fc407193ba289c11d80711fc604bc0bd423b944e370c10e8c9502a20d0c63a8881137505ee63a8c9511020d0c4dd409f92b2289c4c882d71262027c0bd8dd51f5e3f8c27c417b82f63e1409782f709f105ee210811d1fc60bb45f381bb16a504765ad81bb17e1027e4ac8a2713220b5c4ee8931187a0bdc7d7812f168a2d745e580ab023e29742fa8a828127024c525829705422ab47118aab07f223ec47b817702f60e9c14d80290962098404f8091054606340c8811d11f623dc1fc83a7053612c40148297147e0c6418a866b06b2091422b823b09c63e8421b42a381220a6c1f9829712b233341cf82ab055226ec6368ca7147e0a04122866b08ae139a130c2970b5e16cc22a854f022e047640184cc813f05cc49883a702ee388c55583f907e60a5c4ac8261073e26ec08e8b1b0312063c04f8c55062a2d941ad8355037604bc605411d91f623dc0bb817b074e0a6c014817312620fcc14b81930322172c57d831506320d641ad8355048a2774097845704762bfc58b8f65023a367458c4261999a064c58a409385422ab47118aab07f20fcc14b84c10b6a05cc0bb817b1262024c13081890326029c7158c5500e22d940dd8c591815024e1508aad07f2388c55585b5074e12ac37b83f301260a8c6664093852e256404982a1155a0fe42c78e23155616d41d384ab0982102c37b816307e606340c885d10a560a8c6268ba50286084c3c287630216041444485291a6d0a8e14b89590d0e0fcc15182a90dba1b644c889dd10722a82130c3f9074e0a6c1f986dd0db2264413089dd1542094458542a1854217740b989308b9f0a3c16b88388b931c9451342a18542254a266ca9905360fcc14b8959137609241cf822f18d50a860b183b50e120ed437b83f3052e256447c88f50b5e173c2e485cd0cb6292c41b8a6d10021a2468a8a990da6112c43682a10d5a133232dc831113a167432d871287e726441f98a2707be2ab41eb892c929f1b6455043f38e7624c44a78aad07e626424a7c73b126226441f6892c876705cc3c04297852e2a644a78aab07663452304c3ed1b610ec636d86d915063b7455042978762182414b8a271c4e1c7a14bc29707ee35ca14bc931129e2aac14b834d151d253e304894b92962ab214bc609155a0a5c5258991129e29b434d89539556252e38e8aa48c131824445c3f91275182643789f915550eae4458aaa852f182405283ab052e38fc14d85871295253638f8a2687570eac1e2894b9556250e5528e0f0e562ab41fc8a268b9316bc705859d14da12ac2e48a4a91a70bf437986c311a635b45568939926a0dd2492c935124a2ab249ac99107c224b636e89dc92570f9c4c8492587d22642490cea7021a38ea2edc6f90bb5245631b8d608d3f149c0b285a08bb7176c0b284ad0d3e1f6441b8e1d0d821682487c6f91249242e0358a7091e3076c7c64835863a34a240cc3e907de271a402c1490426355c1a746a58bba1332150c66305411a7e149890a8b6716cc53646458bb22a0a2d8c6f50d4a12a443288a50e25133625585b10a4a1a0422586f50c0221b43da8d01106e20d46d3880510ca206439184cf099a1a7c29f8271091e03340a3864491db1e4c3e746258c4a1582469c6f505fa342c69d48d186aa10ca445c72b154922162ec8d2e90e32aac437caa50e56289a150c2a1099d) (ReplayFast.packedGroup 6 0x2a645528a4b05221804255817f14ba1b6c54182990a4e24c436e826102d22774192874b05fa1f6443d8ead0da626ec4258a6c82ff081c0b3811315561a2c54c86010d22292c0388a090df21a4c4ac8291154a175427a846b129d059e0388a0902fe25640898aab078a26ec17d81670df21b6c5418527040a289c12486dd13ba1b641a18aa11fbe264214cca830a4e0a3439e80711412059432285a0840b044c1df8aaa82ff059c0898aab00e22824148817f144e38844dd82fb072608141658a5d05321f5c695837504c224c2165c17f144e081c0898aab051a1cf431485af1b710a660388a090df21b6c541852710f505fe0388a0902ce044c555817f0cbe12ac5258d3514da14946d6892c82ff05fc0388a0905221be4552867d040a21943ec8d6512590816301894e82ff05a455241678226059c55541698d3a26420b3c945103e26ec36b8a6c822721bc0388a0902ce044c4dd8169126226441f38e0f013e2ab20b4c16702260ef44a583fd02fd059e0388a090df225641cb894b0532277417e82e902ce29b436785250712225c704894e82cf0ba40388a090532277417e895912960b2c5258687072e0a442e5816706f635b444d870311121b3417b416785d201c4504829913ba0bf44ac8aa512961a1c1cb8291081623e447a816702ca05a4498821707fa081436c8aa106aa12b42cb8a5d0bf2098467243558d2e01c450486f910ca1f6449c42e9853227744ac8aa512961a1c0388a0905220ba42ca8593129e01c450482fd0df2180c34b86fd1c710ba60388a090532277417e895912960e5c148837b05d21f5a17bc9bb0aba2a62174c07114120bf437c86fd07610a6636e894a852b1af435b86bf0ca9044e089835514960b2c4a54113851a1cf40388a09022624c414c8165149612ac2da82cb0b3a17745564113876e0a3439e821706be29740898a4b014a252c17482f682270d7c52e84ad0b1e01c450486850596044c5568a990c020a5444c83d913210d7e176894a86ab0a3439e807114120e2c1c88397072a289c4ac89bb1296029414c8931042e1b6c54182e905da18a452e42e98b5e37dc2d942cb80e228241658391072e289c174895885970a3439e8355059624c21aac5b506be081c293835486bf16d434284ab0b1e01c450486f9051a1cf435c86d10d9a16644dd8a990ba6044c4ac86db150618a452e86ab04c21b744ee87190db20ff455089910b9e289a1aac28d0e7a01c4504862914ba098436e8e2913b9044e26086fb0e0e174408942e985d224c42da828d0e7a0bb452e82f78c52081a176c3fd10750ba6146873d00e228248098a6d0d362aac165c885040d0a661e18587155602944a5899105322a3c2d68741096617147c4849b05d229b464f82ca85d3045c7528e6f035d0a661e18587155623dc47d8299153219fc30080711412176c0b28a5d10de12bc1e185871556029434a88fb11ee0bb453685cb022e139c27281af08b2145c10c82e91bce01f2176c94b059701c450489910dba277436c82fd10d62a843eb9005040f1b6c5414113878629b4367828d10361cf426086850b6e1c0c5738891055a334c7af8cd50226024410382cb14ba17a4547852517a214fc0b18fe8859701c45048297921e2642103c11301221b3c2db828d10362a0c2918deb0a7e154c2ab80fd19b630040d681af062a057479041138b6e2b9c34286cf051a206c40380711412081c2678a8f0cc6129c2548a5d0bd22a0c2918deb0a7e154c2ab88d301fa336c60089dd1f16044c79081a8813f01c450489990fb2215c04f89dd0f620a4c14b8aa4813f0ef417f894b07f6027a156c447089637cc54c42a38bc629742f48a8285431b6c4a5428d851a2aac7078aad125a01c4504899105260a345558e0f155a24d455288590f660a5e4a7869d0fa6094435882ca851b01c4504828d052221244ac428d852e2ab414687db00e228241508a2707aa0dd41c6838f054626ea150caa5052e2ab434c807114121be41e088a11a2a292c54c867b0c021d342558ddb151d0a5e552884f052e0f044508e7d1a2a292c5368a990e4618d44a742978fb6289c0388a0905420a5c51342a3878a256214bc28d0fb601c450483c512b20a441c78938851b01c450482fd13ba0a5c1b5828c852f01c450482f7052e2aac70782a2852f01c450482fd13ba0bb417b837912b201c4504836f06e20d7c17d89bb05fa27743d587db07aa289c1dd8355062608a415682d3052d0de60388a0905f60f144dd435f80e2282417d89bb154a19f433c8959078a2aaa17bc07114120bf44ee828d851a0bb636e8aac851b01c450482fb13760bf44ee8aa5114e213c34c87131c1e1c942e98aab144e388430b83bb06aa0a34334868b14960c4c5478a99045216fc39f8a6c854724d455642a1937621dc4c8429d8526264214bc071141221841bc89dd079a234214ac6810d9a16d4381428d8e26175c3718a8284c30f3441d424980e228241e7892c83ab0f842d482511a960b2a0bfc09f00e224d4504409f937601c4504809f1556345454c8fc5077e256204fc09f00e228244dd8395190a2a9436c8aa10d2e264414989990fb21ec416582d30d621ad42198cd1199209f42518650813f24b44c8809384a2253a038c071012605fc04f8aad07f20e0a04fc29712b201c4049817f132225cc4ee83f30d4e))) (q (q (ReplayFast.packedGroup 6 0x16c636a86c8857f19a415f45ad806a12941448d808b573cbc6c6853e8b5303b408143eb81a20faa27ac4c709e9169e38e88fc8b4b1a2c38543df87be20622cec5671c09166e6c583708b2f075c493456f82a60cdc2b781348b2b0aa41aa457f806a21422bbc2a71e36002c11945618366048a1f9c0c307e5157e21e847f089d150e01580cd0e8914fe0e1820a8a5300ac06087388a4b13fc05b45238a8a056c24e858c8a3b1b14368889289f305247d644f581923d5a272c02d00562bda14ac29504c1138e0f78b4a899f316c10944cd8282048a25fc50f13e512f601a80451b4512e606384ef016108b6148822d0b5112ce5ac8ca9059231e2037c0ab07ce2d9a01ac06f006a23fa23bc72700e100d601a8476817b0a4c05e44a98e5a01c21c8cc4b08463262037c8ef00db1c840384039807a0e4201ac06d006a00e403786db0b161532253c4c71efd0dde1bb859a88ef075c46f4387810203041c3884688cf3dfc277880e88b3036c22c44618926118222cc4951d1d115e7258f1c88ab07347844017836604f400b444b905e0dc2223c6e110e9087e10f805900ae1e843ca884304ae3c4c1a38642888b07dc05a43ff9ff204821facf270ff61d9a1f9c0ef036a3c3a1f5c4811ab50f6e2428d5a87b3036479243cb8f06082a1e2c28b1abd0ef620e8d96876306cc1d843bb94d61c9c53743b7810e022c0d643b181e614f21d5c28b1a590e7609d85768737078c7c24391827620fa1c7c7a10eb905ae2c8855902d50e361cb8702871305444f743879c8e02521bfca4313e20594491437b90520dc21bcc4a10a850dd609e820a86e315e4035857c86df021c74c436b8dde01c21afc2a706ab020c06580948653033c7d3432589920272168c0ef05a10c360f0821c8617034410542f7807e09ac3a142e983ca04d2168c143020508c61558230859b0f6c4b342cb8c6e01c2159cf0905631d5c3c18208855f1a8c156c3e11f9d0a8e03c807b06b90a860f38dc2853b27ac1f089ce8533195c66c8eac84b709fc12d4297921601c214ace4500e10a36147851c84c3098430d8ab484c309843958727146509860bc8a3084930324117c1430411081e3338aac840b199c03841ff894235da0ebc06b00e10756512871d1451069e4f289e90e4e279a01bc0371a3d05fe24b8ed10ad2009423b410784fa0962006c107001a08d20bdcdbf015d05e6394807082ef02047fa41758646095a0b4c0f51105059e0248f7a8227358c7e682d081f707bc78a40bd8d46075204fc28705e1024e6ca8470811317042d2407182262a3c0388a09011224c40b480931556171c6f8870512b22a64341809f017a292c07d82fb0daa3ab411787d90fae369c3dd88210c1e0c341858a6c81f7044c54780931556171c56b89ba817b024c55581130b862a3a04fc38b0e11024e04982a11505024e0898a8f0126171452585c114da16bc044893102d201c4504809f14ba03ec1ca80bd137503ee34286cf00e228243818295052e224205ec685051a201c0388a09072e25641568f9b1549027e4a58113151e024c2e08a6d0d9e16bc044893102d201c450482b9032a064436c86dd1542277430190030c1a0e541a083151375024e4a58991011224c404f8163125a01c4504829302d2044c547886b0fb235b43d888a9017a2ab42d28a5d01561aa404982d0817b044c54786a70bca0a8c689409f811224c40b48113151e0a343bf8071141223ec47b8175096612e45258a5d013e26ec0b38991097a12fc1e1868509721be414980ab017a05dc332824d014605e47e380290ba6080c08680fb0236075a0bbcabd0e022ae204fc113151e05d425c8a5d011224c40b480711412027c4ac8ead0fb21ec44c881ff1549027e044893102d221bc4a5809f132105d608985ab151d05a6038892b1411059e4ac868700e228241cb8291011224c40b38113151e01c450485e90b4e37a452e85d30bd6292c55683eb0dbe16c43018aa082cf044c547807114120a444988de90b4e16ac52584b914ba17fc36e86d913ba2a846b486030d420aca044c113151e05d40b3816915561b4436786cd137629b454c85c11d4a0e6c08b870714b216ac2a7845b011239bc0d3416982262a3c0ba8ddd02f6289c2f9817682cf044c5478167137605a456c8aaa82d305a44a5417b8b8e0ac20b4c113151e05d40388a090be61b7415c86d913ba29744c88aa105fa1aa4128820702262a3c0388a090df211ac79f85230b4e1704536416780e228240b38a27071a05a455686dd126a1b644ee899115420d0c194416982262a3c0ba807114121c3c1ea864d1556171c1e58df1059a2a0c4ac817b14b9059e0898a8f02ea3774555816714da17042d385f31295059e0898a8f1bba2aac0b4816682f73ab467b82ae82d301c4504839505422a0c17d85af124a343c801892d1559059e0898a8f00e228241ca82a115060bec0ba8de90b4e292c49285f30b6e343c5564113954a05a454181130dc62772089c07114120a740b38aad00e2282417e869902fe29b4292817b02262aac37c83c1114234545258a99095619ec30086d31c7105fe0898aab1cfa05ea0bbc177155905ee0b3817a82d32a940b38aad0b92059c55685d702262aac146873d02d2292c3da8e7d14d905a608988a11555059e0898aab00e2282437c81670cea1a4c345869112b2) (ReplayFast.packedGroup 6 0x20d440242b3899e042a129ce7b1db607ae250854c83bb0b1415941a78e4e24f204bc56d026d002e08b82ff0a56002c5d18ce90336062c0cf8b131852331c06580ef010604243b387551eae3d0c26084c9198633140728fc08017002c08b82ff0a56069c0ee831d062e33a411082790786066c0c5819f048a351420f813f007a09cc37a834f15fa2e145dd87c90f961f3c065865701e6020c3b68d8308fa025c09084c90396071c5db8bbd1f3e2c9a0eec41f05fe09cc0d3813f0a56045c1d6800b03ce07741e3819b0316067c17081eb1cc21da43e88353078e1c4a0f5cafd170a2eec0798253019610140d881eb0ef22ef2170c2e51cc21d9c3aa82e11cc21da43e887670eaa04fc13986f506422c741c282a718de0b9c68d41dd83ba002a19cc6b5163d0b86170840f07090b9e37a83530db20b9a186c117033a0f242a542e597562e1407985f2834f09cc00582ff0a56069c18e8ce90336062c172814502161bd4381876705c21d541c2833906190e1658e835518590b9608b833d16f9069e139800b03ce09341d682e503ba107c0d3430d96020d545e241a7878e0e2c2958117061a051417f810b0ed21f441e686f506a6069c3938d7b05220e120eec11703b9152e7b48dfa861b2df40a8870685cb09cc00582e5083e14ac0a282ff02161da43e881e7075a045c37a8353061a0f1c17386d91a360c5a173c2e7034d0c360f381170636346c36c833e85cb079c08b8b7d17560c3459382c703ba066c0c58afd170a1914129c2a71a522e320f3c1170772386c0eecd290635002e00581170dc633a40cf83c91cde37ea005c2e504a6320c2958117174639843b0875705fe0b4c369800b1982077470f83ad080907760ee81e718521ea45af400b864e002c5328cbb0392062c6144253883e14ac17282531cc21da43e8813f1c3e0b4c36982ff0e19094e20f8253022e2e5c70f877d05c9094e08b854a801739843b08799064e0b0c53282530392002c614818916260aa4065855a840f01c439389de80db01b410342e5875a045c1728ba316fa103438c841f0c511c6608b82e50a971b8c674819f0a963ce4385c6b5176d18a60a88117172e0c3459382c50c522eac383c1e30e0d102636d84088c530c7c4b4440d82a2045c1dc8e1b042e3a9c09742e585a61b4c08b82ff0a560b9420583b91c36085c10c8ea7025e39f45fe8c05028a042c3b487d10fc60d4c39383a105b2264a172c3ad05fe14ac206862905ca1c2a314c41f081b10341d682ff0a561c645fe8c830e160b0c1868b5f018a25bc1f1862903b230a40778f091cca0422186c15101ae0c3238ecf0712f91c6616986d305fe14ac0a2810b0ed21f44386c70d06a51c4e3938a288e1b1c9c4258a28881b0b4c36983ad05fe14ac206870b083e1bd2385ccc117fa05440f1833b0e0f102420ac6db0269103616986d305fe14ac3818c830586105417286dd12d10b96170840d05ca32ec0cd818b162630a477980ef0ea61d940844415882a1c1c4258721040d1c1e519884b03a91c0e20786f5828a3a5408546f18b1616342a8852b0dc321d44fe8e608daf13042958f5e8dab0ad45fd46d38da21b4c13a826719051b4e3688c7304d63262368c26904ee09cc63c46cf844234c2183c303060e31a2364ce710abd11ce2ab8f1f0a1611ca354ca73005118fe0eb8a6a8c530f3c31f43ff858a0ffa2adc85f012902ae12885e108d602aa27bc5270ab618a204fc0df013d044e0ae80e50afd02ae05586a91ac6044c3e2866309ed00d602180348d8f126c73f46bf89023d22095c01d025602d235dc4ef0f7e3a7c237400d828a0c1400646b981c2126c7ae46ad82963622269c0db008605842bf44418442134c023849f0c2628bc12084b108811a9606881bf09920dd43c187850eda360c7268f368d33057c2c246979a520c4a349c9db0d230d1c03843af80ee0eba345cb3b183606ec5df468981b201f2342c6131d611a0e023827f00f9076e0f981db086d1a064c7850f130119ee03a807b05e112fe50384bf13d919d633a86b50d6230ba33acc230d5e309a1f4c1ed03490f961f28a0d12be27821f2caed07d20f944b542998c6a0a62337cc6b196e0c145d243bd84e60ef2335ce231cfa0a5a0c0c181070519a65d28b9f063e2e42333c6f71fa9199603c8c128cb70a14145831687930f242a5445f89b2117a32bc02b0196356a32ac6b501a61452326c1410afa36842664645839a0e1a319c02d0286033c39c43ff84ce1dc43ad80ad0012002c1ff463182b615147ad461b8ace07946a9461781e615542b040b189e202c2307c0c11fe6170a306c6c71d521bc2305c62d1a350d76141835c8bff0fb417c8e0c8be7072409f832102421dd43a445c5858e17122f8c32314c907fe77c83070f261d9c2d44035806a07fa0b3c03502cd17ae01a8d7e8bd300d46ba45e5806a34422f1c0351b0112de01a84b6896300d425845dd806a34922edc0351a4d00a601a802880fb00d403e4465806a12846b74121827e0482010c07b09b2008411f84648baf1a8c2f843eb80820faa2bbc26d0aed005e079801686eb03241ba43bb80d60eea2e9c1491f450e36343838c8543035c15045d18bb21e922d4c13b0b5117260778f028a4b036c292444581b211122e2c0c31f49170e06088468b7f076c75e45b787ce26722d9c6971b65)) (q (ReplayFast.packedGroup 6 0x31dc375832306a10e162f88c7682d7072c0b5419b813e0c3c08b819b06720ee40d683851bf6106410d811707721284290851f1a8a103e2078ce888330ee4202c42f19d10e1604f833903361c646fd8117077206b410d82170432386c187800b0a563c5420281670e16212c20f83850852191420c8cb1193a328c5f5870103a224ca1c2c11700160c3c20f871305fe14ac0f386810da61d9c1c28b5516b21654595471984360ee408b870705e11c4e06080cd16a9106620c87530eca39843578bee8e1b3984085814717d91c2e00582448e0f0a04143831a8d033984085814517c9196e3b087670eae1d547a8850f1efd19165aa86af16b10e163aa802d018210645f5813b070910663578f811969091658786af1619066e08b83c9013e091410c819b01ba1064187865a848b027c06e819b022e191418682450631196e03e80110032029c6a28e3c8c8b027c0cd84188c5318a406480d1161918a658180cd188516e62dc8629019a031c5784629960a03045a345b9819203440618af48b2316442dc461f979a1abc5e945f3968e1abc5a6438599660e14657409f822e027c0d783c707720c322cac48f007107765c386af1711027e04f833883b7010c06a807c813f045c1dc81a919d2077404f81db1de907761dc830f022e0774205800b05fe14ac2ca85ed8a32133a2cac3b9013e33a228cce131bda2d52272cc4505662e72271c6390bd90d260a183490411133e20f82b30953310c3578c448567050c159441f973a1abc5cd4419822e133c674440587720d6467443db89823dfa1cec8d50e5623f2187c30f0673212c186430f8772045c152854e861b11dc2548a2885bb022c0d2400b861a002c42581171aba127c16e430d80161294425811705b90b8e32d818a85bf2e1c5bd81bb16490b7632d865105531b6403642a5822e397c18c41d5828a3a4c1a941a78d0225fa0c5c6d90ca100ce26c8ecc80170b4c08b852b0016069c0c5867500661ac417f83390e16032c07781090ece1d547798595054e0b7418786b519ad00ce35881d5033606740d3818b05a619d4005811705fe14ac38580ef02121d843b387690eae1f8c15286b5005a339c66b8c110e02106409d83a105c600ca152c6b505fe14ac08b81a70e16062c169867501de04243b487e303aa066c0ce8ce719ae1c0420c82a9074109162c1869b1f2a029c00f824482bb0124249807c806700f406e815d05be0a946ad8c7108fa0a0c2ee80331926010c3d48b68855301140d381d50336335c00582a518e20a0c186418b83aa069c08b818d0316062435882ff0a560ce438586b50196335c673870108320aa41d087df0fc21d943aa8e5b021107560d381170a561ac468e82ff03aa1c2a1c3cb3d03762f0a18bcd1b06310b9e5db8b1f182233740de83da85bb1ad463842db82a618a214acbb5175e2e540a580410c3e23a43ee4261821616a40a38c14813b0a9c04e41a7834e0f0c1dc82dd062d094e163838683ab108c17341a7822e069c2e581eb034e172c28c84eb0cca1734005811705fe14ac12981a504c212842a08521017e036c14a81d505b61c3438342db883e1c6214ac2ff09f63ccc38f870d0d6210145be8ba7164e2bf45d98bad007a04f40dd802b05520e1c23f82db0fb9098612981a70b961464275811705fe14ac14a82611aba3f0405f80db09c6139438c85f30739138e386841f8d62033c2028bbd16fa107c59381bf015e36341064261822e094c0d281a70b9619942e6800b03ab0b4c2718645086e1ac420281d504c10a5608b8253034e172c28c84eb0b9a002c17f852b0a0213ec14a87130e3f1c64383c6b117a6314c5a68b09018a1c1a38cc6b117111c4e29580cf00da1c4c0a1810b0ec61ac43c2840504251c4e35885f796fa2ee45938bb30376155c2fb470d8d6210141734295822e06942e586650b9a0b4c2718f21086e1b6c14a45f384ea17cc5a48b29092200e22f9c275007617cc2488b07189e2f3c383c2a90102156a1cecc6518c22f4c5a6855503a60e72381c1c303763062322c6dd0c531b6c17045f38be6042c3b38d5b0cae031457845f3828e04ec5e7454b892212145d8441f964e020457e4253834e045c12941a780160b4c08b81dd02ba03940d381ad1bf61284290851f1a8a103c79c841f099f0a0c18c441f8dc60d92207c4a101ca057410b83591e720054008807d10ce061400c83191a660912204c8d70c72236a0d3c117034d101620c842318a50f6e0a1834904910e460f78750870b01041ed431792920b644bc42e78286042c62d8d9e85cb122c01c42e181f204ca0f5c0e50a423f040f5400b8d62002a0eec117035e069e76d854e80170b4c00581a71896033c1c8852b022e2e8c0a182ff0565069e20f81dd027e09cc67483c3078e0ee4005811705fe14ac0d38b8905c239820d3c13f04e6367c3c381a7132d077620f827319d20f1c1dc82ff0a5607740a2810b05c31da43e8871306a507760058ce904e60ee41d6811705fe2df45c480cf02920b845cb82e5170a0c5c5d582e7022e077218bc149070a3bf20eec1dd08090b9606782730772045c17f82e7172e033c13982ff05ca2eac18f880485cb0b940f7840885c3045c00582e1062d0e163e681b71d8d0b9e18e880485c3045c17f82e083bb033c0d881f703ba2c9a172c1ef09750b861398b89019e) (ReplayFast.packedGroup 6 0x1734036800b0142006c08b806f033e035c0a881e1043a386c20a400b8036173403680a1022e006c04f811100ea035c0c6819d033e010c01c85cb0b821734005830d0432085c3c08171083e2e6c57c8b8106ae357c23b837f098e2e620b8c52b05fe002c01c809f0e1a1dac417801b022e02840888075031a17340cf830d0f02085c10c8e1b01ae010c2e085af081e0d64214807d08fa11dc2728171028e01c42bc89df1522282c37281958a4e083a0b8cc2517da072465241118b96036c7e0854c80eb006c2e6833900da00e41dc8437022e102c050800b05fe14ac1fe8ef50c520694792807505c6133a050c01b0b96045c05081eb014206540a8801b031a06740cf8039013e172c005811705fe14ac19c8e1b042e086c206812f06b2009401180eb02220c6400a8ecd08b6107c1228e3d02121c4c14f87670eaa05c20cac01b0142172c08b81eb01420ce410b81170036067c70d818d0072027c2e6800b0a56139423b819516422d5c5aa8b2b167603bc2468f9110650656005801b0b9a00e40508339042e13940c6840f0852065461081d1177d06560e681c717d105c6779809501022cea050c01b0b9a01b4037c1170016006c2e6803906720ee421c84371c360fe41a086d908ee03a434e81948073027c00d85cb022e103c14383390772386c1ad842f082e01bc01c86c70a9901be08b804301b20c3c17880a3083206940458dd502e2357422980288073045c04f854d00361734036840f067210bc1db85b90772045c0d2801b084e386c2058341013e172c2e085cd00160bfc29582db054a1b6418b806f03621b6c100888d08ee028401c82e70692152c14a826b172902862dc86af01420d242fb850f1499028635780a103ba17cc32d826080df1b642dc86db111a11dc27280e900de1a7435585090ce20e040cacaa313be0ab4505406f88160bfc2fd8e1900de0b7c159803998ae00e2074c477132501be35781a7097e01bc52f409f8036172c2e6809f09421994271858a813f0f0c08b83390772386c00d85cd001603a402181950336027c1ac835b035a085c10d818d085201f46118ca30b0213940e48cf117d506b619c800b078606540cd81171736102c17f852b0c520acc621409f961a045c02183b90a8217041d68ea7063606b410c821b03e614ac08b8b9b05fe325c0a2810b0ed21f4420681e70da20d4404f419b822e0f0c005819517360ce41dc8c9d01d2102c00d85cb05fe06740c98e2b1886308c14f82d10ed21f8c23b83a0832b03a402183c30672006c2a0800b022e0bfc295819b081e0d641ad81950436063403e84a5048a0b9420f41958672103c1ad841b0336045c1e1801b0a82002c17f852b032907ce252828500f906b60d28431011607cc0c2419b81d20f0c08b83390772386c00d85410b961734005852b033a38ac06a8df3047a387c1ad865302ce01b46f9804308160bfc36c831701463bd473481b109d617e43558505096e03ac0cd81ad09522e720d6c349021230fc6198c4507ea31020cdc0d109523112074c3c3022e0ce41dc8e1b0816006c2e6800b05fe14ac0d68b9b16aa066c1ac838501d2085c0c684291846328c0e684e481d32c343898b55173614ac0748c43034a0d241f984f4870b2d540ce81930a32310c61181b50691066e5aa811717360ee464e8e1b0a820bfc2958ea7192e051408587630f0a066c58687130722086410d818d081a308c04f8beb094a1a0c0e3838487232e6c2058431188606941a4839109eb06ec5f5419b833a064c0cd8c42835b0ce4207835b035a106e74086df1ec106b61e1801b0a82002c08b82ff0a5606b41228195083e0634172c67501de020c08487670eaa3d6417241ad8786006c00581170a5606740c981ac8787006c2e58efb078500e60ee8c5d179a30dc13580388787006c2e6806d0672103c1ad811707721c1c1e180d902ce0c3c021842f1c36006c2a085cb0db20c5c1788df30146106c0d2808b1baa02e40b884b70a19106e2d183188787103c00d85cd00da1b64740811706720ee470d840f084e006c2e6852b05fe102c21783b70b72106c03686d9034a0d6c2a086db0b160b8433d829f1be60f0c25482e689cb11dc499441b8672103c1dc8117003615042e585cd08362964271c6db00d912a6271807088371c1c1788df30e360c6411483410ae61abc23b80710c1a2a6a20bcd2906310ede19c811707721c1c06f83b705e1103e70f8338880b020479743f3808a0554170858100f90f26243844e813f2e6c6598cab192e027c5f543c3814207742f980810ab6187a187c0430d11065620f84a90286042c3b387550c520c3c0ca86af1942106c272430f848a19d427a82e58d5e32b20d6c6750952107c1f986448337105c61140a1960a1abc584409f84ee0b9200dcdfb022e027c1e1819b061e384400d84a10142086c290851f014a06b4202840e8143006c2508117013e0f0c0d780a50142148200dc117013e0f0c0cd823d061e38441e48219043610146a8801a880b0f0c20243c9813e045c1e181af033608f42a785950792076c0b084388b2b045c04f83c3061e06bc0cd854f0816002c17f852b0bd908f611e83590635153e1e18419822e0ede15a83188337027c34d830c8037153c1e4801b00f9027e19c809f042e066c06b811707720edc05a435180aa03346598c9717d6))))) (q (q (q (ReplayFast.packedGroup 6 0x28141fd8d190e2e109c212842b079a0e340548d150c9605c4165832d141d05c60b885d503a902a61698a1512ea284c177863901520b3a1c6c6db084a0ff41fd83f9026a0ebc7138a0a86fb165c0b1c16300e10cb631c863514210bc625d81a882c701ac0b142ef84a2187416982f10dda1bac16782ef065a079c61c432d8376079c5ef42f1986a2d3c0dd8bd685df094417740bd87f202f446742ef859e30ec0dd8be2817b109c21283fd07f610ac1e680bd118e1b641778395065a01c4177806300ce01a4178889506fa1c9c461437d8526011c7088727120a22b448182510c6e175c61d81b5127d0cb645e88b501fe22dc00588ba85df018c033837d05de0cb445f437d80c6019c483832d9c4e0bc2177c29305fa094435182ef0f5e1eb43e188550faa0cb444f837d116222bc68a8ebf11550df6023804306fa071c59f40bd8db20b4c1c680bd11710e361fd88c6869b03b429b8104869313c421842ef886a10e41e68dae85af075c14bc38d13ee0a5c53883a102c6249c147c40302e60ed41c14163871a27dc1d083b50b0e0a5c538838d13ee058c20089d307420d3453386f71c4628644c183bb12a2366c51c84ab069212da0b1c29714e20e344fb83a1069a299c1da8e231432260c1dd895105ae0a3c1ee8d9b14d60bbc34e8ad319360e644d586db0b0634141c18a63147216bc0b184be87770e841c689f913ed0a5e3878296871b0a5c4c180710b26274c535838d124e0f8c1dd82cd096f1b6453443bb896e28640388951077e0eea1c6c4cf071a01c22c9c6dd052d04060808070871b0e341dd44cf943212de25b8070871b01c436c82ed0db60f043848ddd14d2295453185af05d6299a1b9c3730b410a4637c865c802b1a8430184ad0df21a1c1488015099e38e4448859307190b3612886231a923fda14ec29d13960b322f6c38f0b850f3e36c86db08f50b3616683cf0539175621a83d908710f3e4b683cf12ed174e49b892901fe244a2cdc59b0dda2cb22e7c0db1b7910f621e84708b7321147c145ab87460c522d3c6c10c49168e149828f121100a614d80288b37166c5b181c3037e2cd22cdcb6b18bd13e624784f88b2b052c2cd458181a2084a239c48308e50036137800c87730ee439c457d81ce12842f4456d894239ea2b0c56d0269141603480630a410c5e03883170a09156e10389da8a9f038c178454d890211bc6f185128a7f125429f411d823a311a2a5c07900f60d8a29fc4db1dad14a6139826d18cd147e07f89ac83071394497402983d6060c0144519902a195228ac6ed0af90c2626c8f5e85cf0c3418441a785ce069c5ff832319090b9617288f28a1f13cc70a424584ee0912173c1a706420c7c5ec425b8c5e096a050c0a105ce2fe227ac0711dd213d44d1450d96ea2e3c1938ba08a13056411d4003807a000a282c06b14d513de06d84f689f31acc28a44f789fe3f0a1eac30717160c045d042cd87aa0b3227ac3471399138e246857c899f0a4437c882287bf1e0c27c42cd87be0b3478343d587aa3c1a25fc5270956199a25bc72d14d50bae29385d508d60bac27b883710ae1ba46b044b388ee281a20ac0c719de3852171c2e300e10c2620a807085c70b8c1848aa88953175452d41dd818a077200bc411002d08ae083822a88cf10fc766445f893e1a0a229c679131110c60e181768853039c742401f8daa0ad400f8fbe82430c84090441f8e12081214bc071052e1c8431f441b9b1a385220cc2410495105e09e8208873f251c1cf89a0882b2a9c3948a24881f075c53740bd817a23aa206c0430092141a19ccb430672305c0dd8b6c87ff120422343f589021aea14ecf07053a1c721f9c085070d0f0e21e847f08e10ee63fa8470876f1e1412443ad8f061e143b68d831c9a048a1bac0f306e90e861dd80708723030c29f438781a216aa1a8c48106a105de0a18176870b2cbc5ae4325819a0c92065c25f0d2d0276065809c8163031c058437f8296185a1bac13d0ac10d9e01d852886b70994724435988ee381a1abc49b08bd0a8621482a0800705040014351819a119a0bbc0c902ed0d261eb85ce867f1e1c2e94339837e070c59b431780e2075c3968a1885cf0c8418f8be085cb169c48042e38e5a0cfa16fc4610c92223216dc0c301922bca125c281049508fe11f8e9084970c5412542c181b6375215ec4a11f39089e0728f3c83cf129444a41d583aa089a0b8c17103cd0ace27686be855b05842c242a589aa06ba14ac0e705120bd2055c3ed0155098634a82bc8223044435a84b2848b09a4643423d915e1c9c45842378a4e16da107c6dd06c5080613987dc83e7080411b81f3041e0e1a11bc6b50401083e0da81b30d6a2cca0f9c6b503e508063458201036a06cc59542019682071c5e341f3979a2d1c0e38c1c83ab1c0c0ea8b3883bb04fc0ee41eb8536060435441e797a631940e58c1e811f03d404741dd86460ffa0eac1bf16dd07360aa82e0835b0a241874185895e08da00ac2911de1004600a80110309069e5f88cb7064e31ea0cfc1430fb9066e252886882e305c40d981b9183105c65e281bf186104460888cbd180e0c8c645411182222fd418f8bdc82230c841938c7e81430c841938c80802f0c8400b409f81a200f409e8f7d058101d60b0836680df06fc1ba403984de0c140ea401b808e09ec03e400b8036) (q (ReplayFast.packedGroup 6 0x445648149027a2b54560833700222b2409e8ac102862afc0a582ab15c900460958011009e2b0409d8187157d013e0ec8398802304ac02a805d0c0a2b1c0088ad5029a051409f8ae5157e2b0430d8169011e2ba40d881e10aa215a455c8ae1009713cc1784011958e025455f813b1582051c57280ef0256013c025805d00b604e430386050c06180408382ff077e078410a8ab90022021457587310e5e21743b0864300d60422083cac7012a2afc09d8ac1028e2b94077804f0096016c303860502822adc06e810d10b61e6439780851572078408382f5159d04360958f3115d6017402d86030c0204320a0c12b158e025455f814715ca3cc457580ef009e012c02e805b0c0e1814301860101061cc442e810d8c820f5c7b1409582560154027804b0272181c3028199032e2b9c55b8083012a0434560814101e62b94397874f1e86148c56f410d832e2adc0b480f5073606c40f0821715b62ae46e4835d15a22b341538252812b065c55b808302560154027804b00b604e43038605021a0c4419a8acd0f1a1e44397875301e602545608c59054e085c7eb8ad087af0a1c31043358c0e180419a438f866e2b5219ac2ff06220e3a095c31d009e012c02d86070c0a180c0958ac102762afc19a8acf04ae1e6c0c383d6866b04ac560813f066a2b521ebcac701e61cc41e3c083078b065c55b43ab810a0ea60c38ac6871f08d4566412b863a015402d86070c0604ac0d881d903c607845638adb1572021419e8acf04ae0e3c796439d89422b8a095c31d009e012c02d86070c0a180c0958ab9073a03ac07c80f5158e2afc04281450e622b543cd833304ae2b3a1cec13918b104ae09c80d70256316217ac6070c06095c18e80b5003a1d42083c3331d3a041a172c0ab023e178423585a682df05bc18542998a62398210ec7351ded08062ec869e824b04f46c3812483fb055408840bd883a0802008c011017900a6008802883e700442be41138022044a0f5c0110751062e00881ea82cb00441e2411180221192051c0111ed101f600885ac80d300442bf406780220eaa032c0110bd1018e00885e4809300446af40478022178a022c0110961010e0088d2c803301f4008c2d70022141469a88fd08ee23ca008c011003223cc46a872512010066008823d05c900460248043003207f41fb88f3031623742f785f500ce011c03280690362018c00886dd0222011446788e111ca231c0b2811f17822f0c05186b5177d062e1fb806500c606c410e81f28033062c00c41f391e606c402381110db201940318043008a019c034839d05ea07cc00885c70e0a2b5c6f888eb0532233a0c5c8b9008e233c36c88eb0dba231c36d82fd0156238200cc04702221b640c588f3073a23ac46782d70b9a1a6c00c8705053322cc460829911cd062e088818a847b39f416b418b8db21b7447588b90306231c1fe8251078d05ce10b8182808f22e436c88eb11e605cc2018111008e019c034825119161abc0c58c9082e723cc1fc839d076a353c16b4111881a22e4088840f07ae0fb446c81731159044645c83cd081a1b6436e841b07ae0fb408881731c4608f2088c06700d219440328063008e010c02282f506ca1024088441b88361cb4465441b9196231471187271199103e36e88c8881b22e446783e108071b7446343f791ba060c2fc840c878f01240238043078d07f628388dc82e7010c022821707ee05cc0fe43c796a232242778c8a80331a6c2e68019078e169471e440183f615ba176c2ed05cd0dde2e08bf6830b02942e5845d030906560b2852705fa0f8c0ca86ff06ed0fce06783bc87bb0ed438443c18db633c21dfc56b1c09060e0c1891f203e01c20c1c18307820eee6a7837c873303e46fa42ab81ea3d9a0ffc2ab03fd0e363648104867312340a68744865b0c44762432b82b603d462c42f19d423852177c50b06e90b3e7cc85e685470584151858485970c8c15fc13d1c4905ae041816a8573052c2488f6a8483030c20d8390846f128c34141e782860fca0eac4c90a22204408241719cb23e0208ec4fb1b81046e2e08de0820300ec064802b1ed502f6252807d051617f2054c0a307fa165c1fe80a3084a353c0c140a38db602f405181011522040405180a902e20f34542816505fa047c2ec852708761f0440e832b0ba201c429385d90dce16dc4c941019cfa058a05ec71707fa04041fd80a3084e109421586d900e202f40ea85c70b82103a080c3fd07b20ae444740a388ee10941fe83fb085604740ea842b07f60ff421280a902e208dc051811d04820f342d7811b05fa170428e86590f8204040f34241872a07542e081e78a3e01c20eac1690db60bc208ec237084a0ff4215811d03aa02240b141d5911e0e14380824106710476051823702e202a4213842507fa0fec21582d3079a17bc44789f5023a1a4c4d4861512c9028e38a80a2817b2cb42cd86eb03ce0752051c425084e02f411b83fb014509062e0816281471b6c051867b075e162c752863e81473a9c34b80a3057e090418d811702c508de11b8477151908de05481710db60bf403884770d8a2a044c785d9046d05c60b886fb07f6156a0b8c3fd07f6109448889df1a9e058a054c3fb07f2272405483f9096502a621283fd07f20b4c1e686d9140a02a448d890d1a2a0efc48b89190b4616ca054c3f90db2) (ReplayFast.packedGroup 6 0x180c300812b00d6087c3fe40fd81c605440528ad515c6004424680fd00360064567826305120a0401f8aeb159a016c0178863108601842a180c7156e0dbc55c40fd891a054400486050c06127c2498aeb15c2016c42d87f508e211b42a882e915d102960048153050e02940b284bd02ba2bac24e8ae101fa2b24217836481fb2b9414384bd08fa2b8c00486070c0a180c30080d101fa2afc0b4808f0aa204c423882ff06221fdc566878f04e208d207ecae301a20a1c25e847d0c0a180c07e8ab702762ae427786af0a9904ee77a810195ca2b8c06881b103f22ba42a9859481fb03f4571820302a602440808ab907d2080c0a9800919ea0692080c00909de05dc0d881b519ea2b1a052cae3001200443038605017e038c06c80df15922ae455b803b010200ac09d8ae5091a029439c872f01d604040d88dd08277002409d813d85562afa09dc02b010200ec00480110c0e1814301838715d2167479981fb158e2b6c07783f5043a04e6570852b1d9d029602f80df156e036455c808101c62b2405f828702a62b8c00480a5159e04e455f834915d204ec6e4842715b6096412f86d905360f9209dc2ff0ade06c40f88ec9158d04e600486050c0605a404781b10aa215c457084711d3e3caa098c1b11a4614ac35640a5801209941358acd15d6029455f83110a11029606f8ab701b22ae40718ac900220d2457480a508022b6a052c1c10592183a049c49b01ce12f2006c78f1b0618041848f5f156e13042bb4009866e0cf4567800d15ca0c74303860315aa09a412b879b0fd6024c55f800915be026e244805480132b5419e8acf04d20c74303860304ae1e6c3c78093157e04345668315001a2b943d1886300b62bac3b18d830022127c34286131e8a0a7c01384631d9a14ac26080a5020a2adc004809a821b181c30083050469024e0068ae515aa0c743038603067a2b3c13482570f46218c02d8aeb0f321e0c3cd8d83029e024c56f849f06762b6c0868ac9030e065c5638ab7005604c4144828515a20d7c5664131863a181c301833d159e09a412b87a1007e003457280190bd602fc19c8ae2821b00442088d9f04262b4405f82890091025624f8313050a184c3274093863a181c301833d159e095c3cd87eb0f3200fc0068ae500221814300803109121ce4227852f15ce06640d18ac901922ada02dc6030c021bbc13b84910c85015630286010a66113a006c00d00aa2b3c199809480ab0034134838e801b003402a8abf005a055418e80110c0e180c19e8acf007e095c3cc80931592043402d8ab9018639ac39c405b821a024c564831d0c0e180c19e8acf04ae1e643c1879b007e003402a8abf005a055400886051e462b1c077873101062adc09881b10616016a098cf2315922afc0168155002204c401281a91d562b7c0968ae301a2121c39c412d89421612086c093063a181c301833d159e095c3d187ff00aa18142a88567025a15a45748ae11eaa11d457184eb09e62ae472085cf0349024e18e86070c060cf456782570f461ffc30280930aa2159c096856915d22b847aa847515c613ac2798d391571024e18e86070c060cf456782570f3600fc02a8abf005a18141c48ac701de1cc403f80851d362ae203ac27b008d01ae2b48ae10082004409584851ee1017606880cf15c62b4413d8110801b015455f831d0c0e180c295800d159201ac19b833b15aa0c5456d805d08221bd41828acd00ea095c09d8acf080e2baa03ac79b0f321d8c3c18f35158e3ccc57481c5041901ae0068ac90a56015455f8155063a181c301860115be024c0358333021a2b3c03a82570f361d8c3f58fb50abe03ac2748ae080d72b5456f805d0a560c74303860300d6055430286010f361fac2af844f15c2122c2b48f6115d5043604981b1001a2b242958055157e055418e86070c0a180c300833106662b6c567807504ae1e6c3ce87630fd61d6c79a8fb5089e2b1c004805903da3cb455c407580221814300826300be099c135844f15a22bac3f5811100ea1e14571840b0b01024e2958055157e0c7400886070c0a180c30082ff062a0ccc567810b0ec21d9c3cc87ef04ae017c227400d80aa003419b8314801b14ac02a8abf063a0044303860102722bac03e8ad1001a1fcc0838adf021a0cdc19d8acd0a522b5456d8305046a23b43a4400d82722bac2958055157e18043b58797027a2b1c0498adf021a0cdc566800d15a9024e07c81d909d22b841c485510c0a180c083847f012504e609c813a827b004472b413b863a181c301833715aa09dc03541398a56015455f80110c021e6c3d187630f1e1fac3ff810715be0cdc56a800d159a0434575812b0712395c563412b8c0a180c2a8856915c21214238410d893a01f47a28685050a009c11180a304c23b32084c26704d62b4403e8aea820f1814300844f08a20f2423e84c10c4e2b8a02ac10700aa2b2418e86070c0a180c300833d159e095c3cd87eb021214ac37185451e722b7c1e48ae282130cac09682f2820f0cdc04acad500bb09a402e4055866e2b5407a831d0022181c30286030c020154691852b0a8a0cec56f8adb08220cf456782570f361e643f58783089e157c02c8ae1041206c42744055863a181c30180550f3201ae12b805d867a2b3a02dc39d0b09015619b82ff15aa0c7400887c9069e104419d8ada8023))) (q (ReplayFast.packedGroup 6 0x2c4768875901d603d4398802d157d00060148ad10012126c0008ae5000e2b242f5804f04c62b1c1df81b103c6078456d8ab9058e031404280ad0eb61f9c3c8879d00ee2b3c13e827904fe2b545668aeb021a04ac0478abe800f00045728009077e00045728009027a06c40038ae1008200a456880cf00022b940aa8009002200b410587830fea1e64019852b135e2ba401a813305c204ec0128ac706ae020c55b403582aa18143018551025611c423a8aeb00be13cc03b8ab9159e09fc01a4033802206c410587850ec61e0c3fa8155001218143018f0f1e6a03ac56381331e6607b42a88ae9157213cc23a400780022b940aa849b0ad2162a000c49b00522b44004801100662b240678049011a00040b48abf0126054c56a8273083a040426c812715c20c242958097000e2b34248846715d5049e067804109060ef2080c02915a2126c0198049011a0004049815315aa09cc56480cf0022040455c812715c2010405285531f522ba2093c101157200cc004849b00920234000816905ba1492080cab700522b4424d803300920234000809302a62b541398ac9001205a40678011007604fc09b8551014a2b8421f8e1715d2070c0c140a58c0a180c24183b8812700240b4801919ea03840d2408d805a00ac55f8ab7029e038400c400180022bac248802915a209d40d8804900662b24067849b01262b8421f808d0252006406d8ab900760ae2046c0111eea2ae401d8f6a800300cc564802915a200240468001159e01e457080a5012609b407ec60b15990296301862d11d1024e02081b1019e002400886050c06356c39c87890fea11c42a88553011e2ba455f81fb15b6104c1174079887e13f426b80788003099c000408d836200a456880331592033c004801100be120c570843f09fa135c03c8acf00ee1e641e5407984ba18bc11284430ce501de3038603011901260148ad100662b2406780110c0e180c039807704c601240d8807915d60a2c11b8ad5159e107410887830f32023612a82c3058a2b6c0fb8ab880f306c413180cf002212440008acf04fa2b5420e805b0ff23b1a000c1b1019e0044303860300022ae40fb8adb0586104c12a879f0421000601f86070c060b1412a87990f3a1ce43ad800101590126131807700e600cc564849b00522b4400486070c0a33d4097813502d22b1c00e80eb157e01240168ad502ca17745758acf092200fc05a8633157201d6042872e8067126c0148ad100120044303860502a217ac02780e504c62b1c0198cf11bea05a400e80eb157e00b40248ad502ca17745758acf092200fc05a8ab9018a02144434049957e0074301860100922bac1428237159a2b3c1828369058a02d455c40498aa21814301849100b6216c3fa847120162b82019c009009e2b1c131815100522b44303860303c6078456d8ab9018a0b1c22a875b0f3a1fe412a8acf04fa117c56a805b15d500a600486070c0600a424d80e700922b540198ac902a217ac031801b04c60a045758acf159a01d4572805b10b621743cc878f04ae043418f8abf15b6078c0b4407580f23ce2019c02900922b540048033011e2afc0468ae503fa07341318281158e01d4566408d80520124004803304060234049409784de04347258faa8127023c76d81ae811b2b5426a842906d62baa019c02900922b5424d807900662b9203cc0e702aa07f4031801b04c60a045758acf02622b32024c287012500ce014849b00921544019808709222bac0318129024e01e2043c01106e101e61a08abf00520024008805f09062b8404b843f09fa2ba426b8079159a04343c787850722023455c4079887e13f43098ecd09a21062019c5730052126c0248551002220b441288290f2a210c3fa878700b62bac031803300b219b41094033957e080c01486050c0601e4238805701922b840868ab7087e00cc56640498aa2039c008814f03d6018c00c801b15aa2bac1318281159e2b340988ae5008f1bbc24885b900b500a60528ad5008e0124014855115922b8c572848d01a201e65728ac900220dc4414833e8053011c5648ae301a2002400886070c0a023c55f802d00522ae401d807901d603e45638085036a03f203cc029157200ec004808f157e00b40238ac915c60124572848d01a2029456a8011026e06c46a180111f621d1c575826f04d22b342208ace8053050455b8009011e2afc0238ac915c60124572848d01a2029456a8087088a2b6c0a18133026e01e40808ae1087e0f3c01483e4828710440168009004603e46988ac7159e06dc01f8269033d0506004808f008e2b8c04881411572050c25d81a48287023c1f44141959200240478abf027e04dc0d8817709d613bc6e08ae0827f02447b6413b8c0e1814099813501d606c407ec72f079501260238ac9014a2b5457180090022181c3028155093a03f45758289035a012455c80df00762adc0158081027604cc04780eb157e08742958588827718142a885670ad22ba457084051d3e3d5207ec15501a2002400886070c0a09dc24780fd159a0a0400c830f01be2ae455b803b00561844040806b0e5e03ac09940fd84ee0024017806b039a023c5638abf00eb115c0864047814a2b5400486030c0203f4572849d00fa011c03a8aeb048a0a045678acd0262381404781e303c22afc56d8ab9060a0b241b44131805e) (q (ReplayFast.packedGroup 6 0x140c06a80b8806b1fa40188001158200f430386050a5e2b9c0c88ac701e61cbc04181a3156d00263f48031001200d45728533000e2afa01ac7f10f42003c3f687530fe61fa40188001158200f400886070c0a00d4571803f017e038c06b80dd00c22b4455c8ab7021209cc136809901022b3c56a8acd053e1cbc19680ed157d00fe01a8ae302be1fc43d0800f0fd21fd4018800115821814301803b15c23e1c2378ae909d613bc00280bb157100ee3f987f100022b0401e80110c06180424b816704c6018406380d315722b440d6801b00ca0a045758acf15aa087c566403582be002429584a10b19003e0008ac10c061224243848b08fe2b945718aeb15c2057c0728237022600dc5678ad506b62b32004c7f30ed6000456080091cc22afa004c7e90062001e0008ac1007a181c3028197030e2adc563808301e61cba002c001158200f4303860503be07a45638ab901e601d2000c0110c0a1804004800115be003c55f80f5011e15440038ae11da22b9424480051d96113a002c00f157e03d4004800715c23b44572800500022b7c297803383322b9a003c0050012003c55f816903c22ae404785510362001c574804f158e000456f860508fe012c06083c4801f0024002804f158e05440008adf0062181c30280ef006606c40f08ab90076021439787310fd21d6404d8ae5020e14ac0078699025a125c5718f7915c1003e0008adf0c0a00c40048005009e2b1c077803303c22ae401d8607010a1cbc3f4809b15ca003c3ff86030aa215a41e18ae080670024002804f158e03bc0008adf0022180c678855100661fdc1e18ae10ad22b942998e75013500ce0048005009e2b1c077800115be00c430386050fd6026c5728569020e2b8429b804115ce1cc4014c083033a2ada003c00502a2000456f80090c0607942b0816919e216745708abf0aa22b94241843d1b2a0152002c005001200cc56381f115d200a455f808f006a15440038ae0805300140198ac703e22ba40f68ab900022b7c0148ae509122b2400880550fd61e141c8403380022b7c0148ae509122b240198abf0a6601547388f348067000456f802915ca122400480110c06023c2a88033006b00242b8808e80670dc457088250fea10f2014c0051592000456f8031001200440aa802905c22b1c0198ae903f22ae401d80c3010a04ea019c155001200a41708ac71592023c55f813301d6008c01280050362000456f8031002200cc570817f092e13ac1208ab903ee3dd40598adb03020f3c5718019053a121c06882631ed600fc1158ace8067004430286030c0211fc1c6852b025a2b8c18584ed1e0a1e0a014c00503622b240008adf0c0a180c30085510ace15a45748ae108fe10f43fb87e70fd61d6c420844d0982001c5638029157207dc56d80330e22179a019cae109d613b415e8ae28053030c287400780022b7c23f8603087a1f9c420800503622b2400881ed03de2ae456d84f3059d00165648009000a2b9478a859d158e2ba40dc8182800b00240b48abf00022b7c00884890a6601543f587f3104e1dac2bc8f350aa212ec5634001801200140b4800115c600a456886030c0200cc0a88cf11bea001c4228793006a2bac13a848f0d66190201ac023157e012456a831504e604347a28acc800f001400480331bea008c6788151000e2b1c0b48abf0ece00d4575804915aa0c547a28f1d1599012611d83190dbe126201ac82b000a00240198cf10aa205a455f802d00522b440008ae301a6004413a806b15ca1ba4271403380522b440088ac900661e241944033800a000457180090c0a1fec0198e050b3a15442b48ae91eaa2b82019c7fb001200140b48abf159200b40008ae300522b4400886050c062b94246803315c2049c2388ad50aa23ada019c00115c62b942468813000e0024002816900522b4401985511b8213ac43f403395ca2afc56380ef1e2e20cc573852b1ebe13740d24007801200140b48abf005a00a4568800115c6034c008804f1ba63c5425d8ac915aa2b942a88273091a021c416882b0f2a210c1f58d5b021a016c570803f159a2bac567822104b900160148ad100022b8c0698009002206c4002804f03da07bc0f88ac915722b6c57482c708260ac40584005836200a4568800115c6034c0088ac7000a2ba40f281f903f62b2455c8adb08260ac42e24005958e0004571800515ca12340d8802915a2034c008800715c2124c21f803303c6078456d8ab9058e13c405884150eb61d7c2608829102a3d7c289852b0d6615e457585510c5611ea019cac7000e2b840008ae3000a2b9424681b100522b44069800900222b2401981f71572079c2788085157e02bc047875b0aa20dea019c43f09262b6c0c583cf07c9001e0008ae3000a2b9424680110c0a11b42a987f5104a0dc2002c009000e2b1c002813c800f06c40008ae300522b4400486051e6603e407d81cd03da2ba47688adb0aa22ae457082c71eaa3a7c25c4005805a001c564849d02aa06c40148ad100022b8c069801101de00cc002808501062ae455b81f703b62b6c13184130fba3c3c2408138806703bc0038ac9005a06c40148ad100022b8c06980110c0e18141858f0f0f0614ac39780411d9e2b82003c1b100022b8c0148ad10012181c3028603009e078c0f281e1158e2b6c5748ab907ea0b1c01d808515c2) (ReplayFast.packedGroup 6 0x3c572809b157e18143008489089a1304227852f15ce0664564803500022b040c88ac701e600c401e80110c0e116424a853f1572146c55b82db010a039c398872f15a21d643a1874f06aa0b542e1401b8012003c572809b157e18143008489089a1304227852f15ce0664564803500022b040c88ac701e6180c275847315c2116427d8ab915d2155471b400f80121814300801f15c6128401d8ac9001e11342608626801f007c57184a100762b240af80e50032098c00d8abf091611fc0078aeb15c21e6c08980370f1e015e56a810d159900ee00f8ae3007600d60008035158100ee00d8abf003e2b8c2508001158200ec56a81610de100ee00d8abf0012000456086050c0200ec5738537089e157c72886e109162b8418e83230aa22bac5008ace8077007c57180090c0a180402b8ab700761304226848b15d60174205841d052a2b4202ec6050c02002402b8ab700761304226847f15c2007c571801b157e000456080ed04921e1422484f7157100ee064801f15c60004560801b157e03b4018803b091611fc5758ae1085211645688ab9083a11241db4057803e15b4571403b80022b0401e8011017a00ec568827708522baa01dc001158200f4210819e803f006c55f80090c0a180424383c9089a14dc2638ae7156e007c56a819d159200ec0008ac10366064c563403b81a218143008009090e11342638ab7079214dc57380011582064c5638ec91e320d1404f403380022b0406885511ea5007e30286010012121c22684c7156e006c55f83c90a6e2b9c00f819d1591007e30286010012121c22684c7156e006c55f83c90a6e2b9c295803101a205840008ac1007a00440c98ac70366007c3b182d105fe00cc3c187870eda1d1c15f8263063a0d8a019c22f0816373a00fc1b3007a1e143b78743045e0afc131840b14ed006e00480310c0a180400f8aeb091611340198ac900362b5402a8001158200f400886030c0207cc5688275019e018443186b10c81006e0198ac90c0a1804004801f15d6122c226815b00620004560860304ee01a4568803b15c61284073811100360a045678acd0dd60d6c32188630f4500ce30086050012007c575848b089a065c55b84cb0065007e0ad80090062181430084a5003e1134260805715c6018c568805d15aa01a43138ac880d30004560803d00220fca032c191158d017602b8ae30c0a1804004801f089a056c034837901c22b9c2658ab680af18043028009003e00ec226405595c600ee26384c5156e068c573401f82b6181c300805f00b2121c23f8ae315c2018c568801f1592003c072879b006e1e3c5668233054e0f1200fc0011582007c01ac1b3037606fc5638ab91f722ba200fc4a5003e2ae426980db15aa00fc3cc83de803f056c0318ad1094a0004560801f00ce1a0c56a81dd159d007e303860301c22adc00f8acf058a17b412a401f81c22adc040862f00aa13ac0578e810eae0f7c56a40098062000456087f10fd21fac3f987a10eae1e143b580091592007c23e805f00b21224243848b08fe2b945718aeb15c200d4568803b157e00fc06d80e115722adc0dd85c31ea20b142758acf00ab11e4013825a80771db40008ac1007a181c30280ed00761cbc0d881bb00fe149455c403f80022b04303860302b6019c3418ad502ea2b3a01dc00115823c042d4822f063a0bfc1a18f3115a900d600f847f15c2122c575848715c61224572847d00121fcc3b587e90eae0004560801101ce018c0ad8abf069a2b9c0be8e7b09ee34842758ab715720e147a8401f80122b243f4876d0fe600c40008ac1006a2b94024801f157e056c01d80cf01a2017401f8ad115c62b3c56381f305962b5201dc01f157e00c43f980091592012401a8ae50fd61e140008ac1007a0044030826300762b44139826d15aa2b341888ee30816105a01dc001158200f400887f300620184131803515ca007c55f815b00122b2402487e90eda1fd43f586050c060444571803b157203641878167094a2b845758f8708de0bdc1388ae909d62b3c5668fb71a522b1c18e82be807700d4572801f157e056c3f687530fd21fd4018805515c200ec06f84a7156d0156302860300d5007e01887f300122b24024803515ca1fac3c287e90eda1fd40008ac1007a004430386050c0603b43978f01063a007c030805500962ae45688081156e037c02b8ad503e60194571849715c201ae277846e80af00045608f01063a09bc1348acd0d9e2b3a00fc00915921fcc3b587f10f2a0004560801100ae033c06480d115a22adc57181f30b520d3456a82ff15ce043426d801f159901560008ac1009221d42a88f01063a1dac01e801100c2012c568805515b60f6456382d11e6a08bc17f83450a56102c1518ad480ab03640008ac11e020c740768121064e2b5456785db1a522bac1388acc8097099c13a826d159e03f4575404980022b0401e8011036606ec0de8ac715722b6c1ec8ad1019e0184139826704ea09b456a8acf15d62b34110832f1bbd00d60048ac90fe61dac0008ac1006a2afc07685331f6901062ab83c2807f03240c78ab6806b00c43f48009159200fc563800915921fb441e87eb104e1e1400880350322063c5738ab70996032410985bb0e52366201fc76d00022b0401e86070c0a0dd4079837f0aae1cbc5748ae100fe02140418ab9156e)))) (q (q (ReplayFast.packedGroup 6 0x1c572800915be000456080110c0a00c400b8ae9001e2afc0768f0f041614ac3c187850f121fd43b6878f10260acc7728ae10aa200a2007cae3000a2b2400b8ae9003e2adc007800915be001c57280011582064457386a50aa218c200bc017001e07d40c18031800e2b940048adf036200c4573854106f900c600b800f000a2b240008ac1037a2b6c1ec8ad1037e2ba400f8ab715c600442648031157e0ca40038ae500122b7c2a2815b15c6001456480d10f12204c27c8aeb0aca393a018c00515922adc57184c901a2002456f80011582004421185810f0a1e246c1876310260c9404e85a909f20a7c56682ff0d0a2baa00fc00f002e022c06a8e8d15c60014564800f00122b7c00b800715ca063c55f8001158203b4068801106163c3c3c187850f1214ac3b6878f10263b942a8801f15c200a621f8dc11ebe13ac2608da51ffa017c5758e631dd6015a00bc00f1572005c55f8001158203b40028ac9157206ec57180d1000e2b94008830b1e1e1e0c295876d1dca15441794017800a2b240008ac103762b8c008818f03222adc573816f1f01003e0028ac900022b045638ae301a2001c572800915be00c40418ab7001e1d8c3bd80170b5e3d4c2a886310351007e57180051592004418587830fea18143018481003e11ba00bc0051592000456081b315c603440048adf000e2b9424e865f0d6e1af4573854109ba068c7af8abf15c23cd4014853b0066156440b88311a121664156816d15aa005c330403180022b04079803d0c0e1814398800f8f0a00145648001158206cc5718011061500160048adf000e2b9424e8ae300022b0401e80110c0e18140af800f158e03cc0028ab70056033404187310e5e1d843a7803f1572035c00c826300621d0c55f84811eae395c36b8ae0807f000456080f3038e0122018c6050c0e0004560800f158e03cc0028ab7005600f404187310f362b8c066800915be001c572849d002201cc1318743007e123c5754005800a065c55f400580122b7c0038ae5033a2b9c24e80a301ba0004560800f158e03cc01e80110c0e181401680310a56041410e87610ed601fc04287e5157200ec2a8800515d215642c88ae10982118405382df047d001606e8005016900ee0008ac1007a004430380f3005a181410e8085157204143b087f500fe180c3708e5303622ba41e88f73006f13ac23a8ae08063002456f800715ca12740af858c803f13ac734400f8076001c572800915be003c2a08ae70a5600045608187157e03b4571801102e2007a007c00915be001c572849d001e154434c400f80022b040048adf030e2afc076802d15c600f43038605001e21d43b78731031a00a45708ec11ebe1a340c48ab7180602044788ab88053181430183fe801f0634573800f00022b0457481d3003f16fc55c400f80122b7c0038ae5093a2b8c30286030d3206242b18ab715c20334264848106a211c455c87f511e220347a7400780022b040078ac9000e03b407983a9157d001e0078ac900620154571848d00022b0401e86070c0a007c0148ac7000e2ae404388250e5e020401d400795c6003c5648031003e00a45638007157e00440c488f1156e13ac01b818d15cd00de066848d0a620752014c007157e01542468001158207240e38adb157200a478b8ae6805312340008ac1007a0044303860505422b5428a882500521cba003c055091a002456f8001158200440c38ac7038e2ae4003882509c6145401b4055805a00ac1e28abe803f00c40078ac915c60004560801f1572071c563818d15ce00440c38abf0a6205c401dc189156d00c60078ac915c600c455f8001158200ec07983a880772b8c0078ac900622afc01d8ab9003e01540c383c7158d007e0008ac10aaa007c574405580022b0401e86070c0a13343b780550e6100ee571800f159200c455f803b0092015601583c48093031c0048adf00022b0401e80110c0e181439880410ede13ac277812315c215446e0403b80620eac55f403180122b7c0008ac1007a00b4076803b15d200c42a88557003e2b8455c8dc1018e13ac0208081010a2adc0c48ac68083181c302817a80630004560848d006100ee0008ac101da12340048adf0c0a180c2aa853d10ea1934223852b0ee62b847af881309821f1c55c86ed006f1ba456a863d15d5003e571848d00022b04068800f157e00dc5748555037e010201bc02d00122b7c0008ac1006e2adc01d80410aae2b84024852b0a623d7c26e8ae6809300047a58ac080830004560803190ea00c43bb403b80022b040d881bb00922ae43ff8e410036140c570403780022b040168037007606ec55c801f006100ee0008ac101da00b401e80110c0e181410587830eda1cbc43a8081003e2ae201bc0110f16012410540318022112a007cae3091a0004560800f036606ec0de8ac715722b6c0c883d915ce2b440c78ab70056132428c8048803f002456f8001158215442ab8f0d15c1003e0078ae280371814301855708e1003e068848d001e0b5c0c1800915be0004560852b0a8e1ab42a88557083e2b842fc8dc0801f0344246800115822ba42aa8594801318143008009001e2b94244809b089a2afc02a800f15ca180430280090912113c2978ae701362afc0008ac10c06064456380f303322b2401a801f00362b8200fcf1f0a16010200dc01b0012) (q (ReplayFast.packedGroup 6 0x212468a8e7d04960c6c183801b80e203fc4b14017885a0eea008c01103060fc41f6866b002703a44c74007885a0c74217842b000e004c0d3401180220f8c0c1401192e20fb40c1400f803e10ac18e800f009e10b410b8df50706007400b842f002219a4071831f17060db405a801b12e1007e215831d001e013c2168217070610bc6788017002219a45bf836d12e20fb41f786db1239006e18f82c91645004618e800f042e37d40118d30801f0c74217842b001e004c6948017085a0044405821703060f8c00d8b7516e20c041c0899e80370c840e481d1170616fc5914017885e10ac5d080710dd61bb45d5807d1751004e216842f0d2d00465cf8ba506422dda007c50d001e2e4c1918b78801f0c8418f8b72800b0284002400d88b63b4c30c400987aa19ba003c1690629001664780a118160c8c65f40038946145c00c4001800a003455f800f15ca001c009803515920024573853100022adc0c4803b158d00060078ae5001a2afc0048ae70a62001400980351592039400d800700022b040768003007a004430386050c060a6410e876100fe02043fa8ab90a4a00dc05b4009800a002456f849b002600d456484d501ca146c275800f15ca001c0008ac1001a2afc0768003007a181c3028603033a2adc00b8ae108ea1fdc3988083031a2b1a00bc00509f6005c574401b8362004e0008ac1001a2afc076800f15ca001c266876f00122b7c002849b0c06004c275847315c213ec57480171db22ada009c6050c0e0004560800d157e03b4001803d0e621d8c0078ae500122b7c002849b0d722adc14c808115ce2ae426a8f9c801f0034002801b003e004c55c800f00122b7c15282bc8037007c0098ab900362b840078ab700122b7c0028001158200447a088f11a72135456381e915ce05ac574401f800a004c55c801b15c2003c55b80011582003455f80ed000600f430386050c0613ac2808ae90ab211d43fb87ff0e621ddc0418875158e06c4160401380362b840078ab700022b040068abf01da000c002800915be00f430386050c06030404087370e621e843fb801f09d6010423a801308de00d408f8aeb00be2b2412b815f01ca117c567401f8c0a181c0008ac1001a2afc0768003007a003c55b80810e621dbc3ac872f00362b840028011003e008443a8f010b8611a418e8367049e2b3c6948acd009609bc56881f315a9008600280011582000c0068abf01da003c55b803d0c0a181c04087330ea600d456483db1e81007e0008ac1001a2afc0768003007a003c55b8081018200140208035003d006e0078ab700022b040068abf01da000c002800915be00f43038605087e3cec57480171e9a154400d8ab90102074c6be401b8042002456f843f001e2adc0028f3b15d2005c7a6855100022b0406d8fbd0982006c0d881cb0b9e2b1a010c00f156e00140048adf087e3cec57480170192007e1138ac88037003455f80011582004443a83ad0ede01bc6c18ac91eae23c4563401780022b040068abf01da000c002803d09d613fc55c80c10102074c02040138c0a180c242846e801f00140048edb15bd0036006800500122b7c2a2815b09361632006c00500122b7c0008ac115ca001c0078ab7001a2b9c7858ae10906006c0cc87ff15921ddc1ba8064801f003c003800500122b7c0008ac10612065c0c78ae115922b1c24182ef003500362d7800f000a002456f8091001a2b3400b82830025005e00785af01220034566801700122b7c0008ac10c0e180c56a801f00422bac7318613004e10fc08c8ae1012a120c00d860b0ffa2b3c3d081748043001c0088046803f003c001800915be0004560803d0c0e181401280eb01ee398c5638aeb0106177c02d4017800a002456f826300262b5413b827304d22bac5688acf1cc60094220401382b2395407b8013035500360048adf000a126c006826d04de2b4456a80e703d500360038011001a2bac248804715aa005c4158f6e802f000c0048adf000a126c0008ac1007a00446ad8657017e07ac568400d800600140048adf00022b0401e86070c0a180c0068ad5002e2b240728157030e117c5638acf01e6020c7f8835a802f001c001800500122b7c0008ac1007a004401a80c9014a0494570831d064601e4567400d801e001c001800915be001424d8001158200f400881590226019c0318ac9017e2b4401a80a504162b840068784801f001c002800915be000456080110c0e180c300852b002e2adc00f8ac9006a032400786ad024a082c570805f09220c743c18785075a10fc57580790f321e3c2608ecd159e2b341ad823515aa0bfc284401f802e2adc1d48007000600140008ac1007a181c30280f301061cc43b784cd0362072c0e38ae91f522ae200bc52b000e0004560818f158e005c0cb8ac8800f154400340179ea601641d8400f89063b5400d4007800a002456f8001002e2b02001c00500122b7c0008ac1005a00bc015805100a6013455f8acd156e065c5648035000e2b94007852b0006154400bc5550aae2ba408e8ae0801f002456f8005005a2afc0178acd00562adc0038ae501c2136430188e9093600045608309004238d457080430dbe2bac2ab8ad50dde238a003c0e10936056c2a28021003100160048adf0c06001c572849d000a00b44748abf02b6151436f8588800b2b8c0028ac901a2) (ReplayFast.packedGroup 5 0x1c9c00f8a0b05261a744de82fb07420074365806d053e19f41c982d900021ef41148cf9149a009c014802307f6081c2a58247045a0a4429084c31939008e21b8023193500a61d78287041d009e00280a91929009600d823d0e4e01b415d801b047a03a4393806d0716007c50586770dba081a011c3e702e50086393801b047a007c50589bd00da1b7436c820715460d1c157401f8e4e006c11e89bd00da0ecc36c84e5154618e407483a7003d0076393801b047a26f454d801d0026006c11e806d0766139439386d9154618ec00f838b074a0a344ad401f80da006c1fc86dd000a081c1a085fe803b006c11e806d0dba006c11e8727153626f450582fb00da081c1a380e907c235ac15d401b861a01c439682e3062e353c2e6884b10920e2c1da8705134625244f18a2105f618ec2d886dd09e900462ec86f3032a1bf4008401790920aa2008c2fd07c6149c43e82010a4e1e9a007c205001b08f417140038006137a004cd4508ba1a3426f84e7094639e2003c07b001900162198435000a10b400386dd0ab6085c1dd4005800a001e10b842d07760812002c007063a10b4217842b042e06640b487090012069c0028701001e045c0b185d2801f10ac217800703320c7410b816900120014216870908561b640c1831d000e05a4216842f034e1c044c98aa3137a1a4430440098db20c7468c4007842e10ac216831d000e002414d842f0b560044007840b07060e0449d818910163efc0d38071002e2c445f98c6903fe31f200bc1a70dd6007c1918023181900260278382800f005c00d8011063a10bc2158007040a1b6468c8c7d04a2281421586d9085e10b465b8aa3072a00844db400780360044007831d085a10bc215840b05a60094003802705fa15d43ec87d70f6200a400e824d1a52351c00486a7137d007618e80e3034e05440278cf11bea30ac2a8801d01d602d45b0802b1996159c66781cf030500ae56e80010dda00ac29a852c805700e42bd8c6b08fa0a0400c4029863a1b6468c83c1034d009e18e82050db234646fe8a04804b003c01280210606267a012c31d004a33c436d8204804b0c740128d190db20812012c01b001e0044215840b004a0c8c00f8070804b0bf437c8303028a2b0c5ed82690046303437583530f961d8c2e481030216227c5e080f11ada063436185391815008e1348303028a01f460486ed06a61f2c3b1878f0b922f042df8b3100462f54118818915fd008e144854f053e0ad457f80c11cb9007e37586ed192201f4646401b80260044216842f0856345400f8007109239f412580090035007e008801e804310b42178314803f003c216842f0856))) (q (q (ReplayFast.packedGroup 4 0x4c7ef8f470bde149c546402397b6167475b8c8d0dda31f200bc6db0046005c038895511161ca450e402380461b7436c86db13aa01c453f8987004a0fb41668a80804b1cec0c140238db628740bc86db002d008612886a305c9007e54684a915010036259800c8027296c54f898f01562a02000c0010025007600082e6803700042ad401980022a9a00bc001150900360008a128017000417640078cc60dca000c2d7000a01c4000884b13710006000800d000e002c11e828f000a2792005c007001a000414789b2800f0014003823d1449001e00686db05ae1734382800105ae00341bb834b00160e4c17d86f9000e00143658a81152e149c2cf400b909200144ab400186fa17341ee823d06fa17340008a251092255c0c18a0707a61ee415b4007800e40740384007847a287a002c0710003006c11e83a100161c9c00d823d137a01b4012800106820d1c00283fb040d0006012801b047a0e8400e806d0e4e00044ad868f00420b4c00b8f11003e1b6421b8cf30432086c11c801908b6001c7408548803f006c11e872700421ac407489bd003e282c17d806d079a0fec1038e0d0575005e01086b10e4e006c11e800112b6009407489bd003e282c17d806d000a0f341fd82071c1a005c5514021803608f401080e88003009400d823d01d2) (ReplayFast.packedGroup 3 0x375a00ac6db00270d6400c400f803219fc2298003152d00364ed8071109a0062004c2fd0db2004a001cea3001212bc67c8d45050a172c08a80028013002467c8d45050a00340078650801b33e46a282850aba090c00a85bd00e2117400c84a30c8e172c270818f03423a5c00b800c8013043c67c82390011005e1cf8395072e2502004c0450b960614004401599f235143db86df033500360068a9f14b600644ab8a8d13721b1417d8014801f1b6400740018dba006c00e83b30db6009403883f9000a005c36e86d9023e2a7c000802107da09440138a5b13723d1c01183a30195009e1f680190d8a1bcc54f834705f2)) (q (ReplayFast.packedGroup 2 0xe0048a8103ae0a5c2c78003152e004c005801f000e281c1d9801c800f00240058a5b095a006436686010a4e075c14b800f0de601c436c8a9f0d42245442984b506c2001c43c40098026006c00b8a8d05ae0054006808903060024503401b85ae2a3403880190e52046c5124017951a0b5c038801906ee) (ReplayFast.packedGroup 1 0x140098001000e000c00480130dba276c00c8011140d001e00a8a80800700540c180191c0e00640048003149216d4540800b14b601c436c82eb153d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24017 : (runProg 6 (evenMask 217) (s24017,get4 s24017 0) p24017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h112 h120 h122 h123 h124
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z756,Z5564,Z756,Z756⟩,⟨Z1592,Z7253,Z1592,Z1592⟩,(R u57 (R u53 Z2512 53) 57)⟩,⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z7584,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2759 53)⟩,⟨⟨Z456,(R (R Z4672 u48 48) u112 112),Z456,Z456⟩,⟨Z1299,Z6762,Z1299,Z1299⟩,Z2012,(R u64 Z3174 64)⟩,⟨⟨Z637,(R (R (R Z5261 u48 48) u87 87) u112 112),Z637,Z637⟩,⟨(R (R Z1495 u89 89) u125 125),Z7056,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2270,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z5632 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1625 64),Z7334,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R Z2634 u59 59)⟩,⟨⟨(R u78 Z268 78),Z3882,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1082,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1082,Z1082⟩,⟨(R u68 Z1862 68),Z7650,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2818 53)⟩,⟨⟨Z514,(R (R Z4995 u48 48) u112 112),Z514,Z514⟩,⟨Z1347,Z6889,Z1347,Z1347⟩,(R (R Z2082 u112 112) u120 120),(R u64 Z3269 64)⟩,⟨⟨(R u78 Z695 78),(R Z5336 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1526 u14 14),Z7119,(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2321,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3753,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z908,(R (R Z5680 u48 48) u112 112),Z908,Z908⟩,⟨(R u65 Z1692 65),Z7427,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2689⟩,⟨⟨(R u4 Z335 4),(R (R Z4288 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1128,Z6193,Z1128,Z1128⟩,⟨Z1924,Z7703,Z1924,Z1924⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z555 4),(R Z5084 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z6934,Z1394,Z1394⟩,Z2173,Z3341⟩,⟨⟨Z713,(R Z5404 u120 120),Z713,Z713⟩,⟨(R u78 Z1542 78),Z7179,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u78 Z2381 78),Z3574⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3797,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z969 u87 87),(R (R Z5737 u48 48) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1761,Z7481,Z1761,Z1761⟩,(R u53 Z2732 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4596 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1197,Z6541,Z1197,Z1197⟩,⟨Z1972,Z7788,Z1972,Z1972⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u68 Z592 68),(R Z5189 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1443 u124 124),Z6992,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R Z2215 u59 59),Z3412⟩,⟨⟨Z736,(R (R Z5493 u48 48) u112 112),Z736,Z736⟩,⟨Z1564,Z7223,Z1564,Z1564⟩,Z2419,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u14 14),(R (R (R Z5569 u48 48) u112 112) u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1602,Z7260,Z1602,Z1602⟩,Z2560⟩,⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),(R (R Z5817 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z7598,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z465 u14 14),Z4907,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1310,Z6791,Z1310,Z1310⟩,Z2026,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u78 Z680 78),(R (R Z5281 u87 87) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7080,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R Z2292 u124 124),Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5636 u48 48) u112 112),Z864,Z864⟩,⟨Z1638,Z7351,Z1638,Z1638⟩,Z2646⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1090,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z7658,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2822 53)⟩,⟨⟨Z526,Z5019,Z526,Z526⟩,⟨(R Z1363 u59 59),Z6902,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u57 Z2102 57),(R u64 Z3277 64)⟩,⟨⟨(R u78 Z701 78),(R (R Z5366 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1530,Z7140,Z1530,Z1530⟩,(R Z2345 u125 125),Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z915,(R (R (R Z5689 u48 48) u112 112) u120 120),Z915,Z915⟩,⟨Z1723,Z7441,Z1723,Z1723⟩,Z2696⟩,⟨⟨(R u4 Z345 4),(R Z4356 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1146,Z6309,Z1146,Z1146⟩,⟨Z1939,Z7735,Z1939,Z1939⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5120 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1401,Z6941,Z1401,Z1401⟩,(R (R Z2183 u105 105) u122 122),Z3355⟩,⟨⟨Z717,(R (R Z5424 u48 48) u112 112),Z717,Z717⟩,⟨(R u78 Z1546 78),Z7191,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2391,Z3581⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R (R Z5769 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1770,Z7513,Z1770,Z1770⟩,(R u117 Z2740 117)⟩,⟨⟨Z384,(R (R Z4653 u48 48) u112 112),Z384,Z384⟩,⟨Z1219,Z6557,Z1219,Z1219⟩,Z1976,(R u64 Z3069 64)⟩,⟨⟨Z619,(R Z5209 u87 87),Z619,Z619⟩,⟨Z1447,Z7025,Z1447,Z1447⟩,Z2224,Z3418⟩,⟨⟨Z740,Z5519,Z740,Z740⟩,⟨Z1568,Z7229,Z1568,Z1568⟩,Z2438,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u48 48),(R Z5574 u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1612,Z7281,Z1612,Z1612⟩,Z2598⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u53 Z1032 53),(R (R Z5821 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z7603,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z476,(R (R Z4959 u48 48) u112 112),Z476,Z476⟩,⟨Z1328,Z6830,Z1328,Z1328⟩,(R Z2052 u48 48),(R u64 Z3221 64)⟩,⟨⟨(R u78 Z685 78),(R (R (R (R Z5295 u48 48) u87 87) u112 112) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1504,Z7097,Z1504,Z1504⟩,Z2299,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,(R Z5649 u120 120),Z885,Z885⟩,⟨Z1653,Z7395,Z1653,Z1653⟩,(R Z2662 u113 113)⟩,⟨⟨Z306,Z4116,Z306,Z306⟩,⟨Z1101,(R Z5859 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z7674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u64 Z2877 64)⟩,⟨⟨Z541,(R (R (R Z5039 u48 48) u112 112) u124 124),Z541,Z541⟩,⟨Z1373,Z6908,Z1373,Z1373⟩,Z2149,Z3319⟩,⟨⟨Z705,Z5381,Z705,Z705⟩,⟨(R u78 Z1534 78),Z7153,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2353,Z3540⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3784,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z935,Z5696,Z935,Z935⟩,⟨Z1737,Z7450,Z1737,Z1737⟩,(R (R Z2717 u120 120) u124 124)⟩,⟨⟨(R u4 Z352 4),(R (R Z4441 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1155,Z6453,Z1155,Z1155⟩,⟨Z1951,Z7739,Z1951,Z1951⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5150 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,Z6962,Z1418,Z1418⟩,Z2189,Z3373⟩,⟨⟨Z722,(R (R Z5447 u48 48) u112 112),Z722,Z722⟩,⟨Z1555,Z7198,Z1555,Z1555⟩,(R Z2395 u112 112),Z3586⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R (R Z5773 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,Z7555,Z1789,Z1789⟩,(R u117 Z2751 117)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1231 u87 87) u120 120),Z6716,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,Z1986,(R Z3076 u59 59)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1459,Z7039,Z1459,Z1459⟩,(R u123 Z2235 123),Z3425⟩,⟨⟨Z744,Z5530,Z744,Z744⟩,⟨Z1572,Z7238,Z1572,Z1572⟩,Z2442,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z796 78),(R (R Z5610 u48 48) u112 112),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u64 Z1621 64),Z7290,(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R (R Z2610 u113 113) u122 122)⟩,⟨⟨Z251,Z3877,Z251,Z251⟩,⟨(R u117 Z1059 117),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z7641,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2808 53)⟩,⟨⟨Z490,(R Z4975 u120 120),Z490,Z490⟩,⟨(R (R Z1339 u89 89) u122 122),Z6851,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R (R Z2077 u112 112) u120 120),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5307 u87 87) u120 120) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1511,Z7110,Z1511,Z1511⟩,Z2316,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z897,(R (R Z5665 u48 48) u112 112),Z897,Z897⟩,⟨(R Z1658 u128 128),Z7418,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2671⟩,⟨⟨(R Z330 u87 87),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1123,Z6061,Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z7692,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2917 57)⟩,⟨⟨Z546,(R (R (R Z5066 u48 48) u87 87) u112 112),Z546,Z546⟩,⟨Z1384,Z6915,Z1384,Z1384⟩,Z2155,Z3327⟩,⟨⟨Z709,(R (R (R Z5399 u48 48) u112 112) u120 120),Z709,Z709⟩,⟨(R u78 Z1538 78),Z7165,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R (R Z2370 u14 14) u48 48),Z3563⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3791,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z964 u87 87),(R (R Z5718 u48 48) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1749,Z7469,Z1749,Z1749⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z366 68),(R Z4456 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,Z6515,Z1186,Z1186⟩,⟨Z1963,Z7760,Z1963,Z1963⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1431,Z6980,Z1431,Z1431⟩,Z2207,Z3384⟩,⟨⟨Z732,(R (R Z5488 u48 48) u112 112),Z732,Z732⟩,⟨Z1559,Z7217,Z1559,Z1559⟩,Z2414,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),Z5788,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z7576,Z1814,Z1814⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z6736,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2004,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1471,Z7044,Z1471,Z1471⟩,(R Z2264 u48 48),Z3441⟩,⟨⟨Z749,(R Z5547 u120 120),Z749,Z749⟩,⟨Z1583,Z7244,Z1583,Z1583⟩,Z2447,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R Z5566 u48 48) u112 112),Z758,Z758⟩,⟨Z1595,Z7254,Z1595,Z1595⟩,(R u57 (R u53 Z2518 53) 57)⟩,⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z7586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z461 u14 14),(R Z4680 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1300,Z6781,Z1300,Z1300⟩,Z2021,Z3183⟩,⟨⟨Z639,(R (R (R Z5270 u48 48) u87 87) u112 112),Z639,Z639⟩,⟨(R (R Z1496 u89 89) u125 125),Z7057,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R (R Z2289 u112 112) u124 124),Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5633 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 Z1626 64),Z7337,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R Z2635 u59 59)⟩,⟨⟨(R u78 Z269 78),Z3883,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1084,(R (R Z5845 u48 48) u112 112),Z1084,Z1084⟩,⟨(R u68 Z1863 68),Z7654,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2819 53)⟩,⟨⟨Z515,Z5000,Z515,Z515⟩,⟨Z1349,Z6890,Z1349,Z1349⟩,(R u57 Z2086 57),(R u64 Z3271 64)⟩,⟨⟨(R u78 Z696 78),(R (R Z5345 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1527,Z7126,Z1527,Z1527⟩,Z2325,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z911,Z5685,Z911,Z911⟩,⟨(R u65 Z1698 65),Z7428,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2690⟩,⟨⟨(R u4 Z339 4),(R Z4300 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1134,Z6197,Z1134,Z1134⟩,⟨Z1928,Z7710,Z1928,Z1928⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u4 Z557 4),(R (R Z5095 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1395,Z6935,Z1395,Z1395⟩,Z2175,Z3351⟩,⟨⟨Z714,(R Z5414 u120 120),Z714,Z714⟩,⟨(R u78 Z1543 78),Z7182,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2382,Z3575⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z970,(R (R Z5754 u48 48) u112 112),Z970,Z970⟩,⟨Z1762,Z7483,Z1762,Z1762⟩,(R u53 Z2735 53)⟩,⟨⟨(R u68 Z377 68),(R Z4609 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1198,Z6545,Z1198,Z1198⟩,⟨Z1973,Z7789,Z1973,Z1973⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z599,(R Z5198 u87 87),Z599,Z599⟩,⟨(R Z1444 u124 124),Z6998,(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2220,Z3413⟩,⟨⟨Z737,(R (R Z5514 u48 48) u112 112),Z737,Z737⟩,⟨Z1565,Z7225,Z1565,Z1565⟩,Z2420,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R (R Z5570 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1606,Z7261,Z1606,Z1606⟩,Z2581⟩,⟨⟨(R u65 Z212 65),Z3862,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),(R (R Z5818 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z7599,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z466 u14 14),(R (R Z4914 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1311,Z6809,Z1311,Z1311⟩,Z2028,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1500,Z7086,Z1500,Z1500⟩,(R (R Z2293 u112 112) u124 124),Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z869,(R (R Z5637 u48 48) u112 112),Z869,Z869⟩,⟨Z1640,Z7353,Z1640,Z1640⟩,(R u123 Z2647 123)⟩,⟨⟨Z301,Z4100,Z301,Z301⟩,⟨Z1093,(R (R (R Z5850 u48 48) u112 112) u124 124),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z7661,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2846 117)⟩,⟨⟨Z531,(R (R Z5022 u48 48) u112 112),Z531,Z531⟩,⟨(R Z1364 u59 59),Z6905,(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2136,(R u64 Z3279 64)⟩,⟨⟨(R u78 Z702 78),(R (R Z5375 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1531,Z7143,Z1531,Z1531⟩,(R (R Z2346 u105 105) u125 125),Z3533⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z916,(R (R (R Z5690 u48 48) u112 112) u124 124),Z916,Z916⟩,⟨Z1729,Z7442,Z1729,Z1729⟩,(R (R Z2713 u120 120) u124 124)⟩,⟨⟨(R u4 Z346 4),(R Z4360 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1151,Z6333,Z1151,Z1151⟩,⟨Z1942,Z7736,Z1942,Z1942⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z564 4),Z5125,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1407,Z6942,Z1407,Z1407⟩,(R (R Z2185 u105 105) u122 122),Z3357⟩,⟨⟨Z718,Z5430,Z718,Z718⟩,⟨Z1548,Z7192,Z1548,Z1548⟩,(R u78 Z2392 78),Z3582⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3805,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z7522,Z1782,Z1782⟩,(R u117 Z2741 117)⟩,⟨⟨Z387,(R (R Z4656 u48 48) u112 112),Z387,Z387⟩,⟨Z1222,Z6561,Z1222,Z1222⟩,Z1977,(R u64 Z3070 64)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5215 u48 48) u87 87) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1448,Z7028,Z1448,Z1448⟩,(R u123 Z2225 123),Z3420⟩,⟨⟨Z741,Z5520,Z741,Z741⟩,⟨Z1569,Z7232,Z1569,Z1569⟩,Z2439,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z5582 u120 120),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1614,Z7284,Z1614,Z1614⟩,Z2602⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R u53 Z1038 53),(R (R Z5822 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z7621,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 Z478 78),Z4964,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6837,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R Z2055 u48 48),(R Z3237 u59 59)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,Z7098,Z1505,Z1505⟩,Z2302,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z887,(R Z5651 u124 124),Z887,Z887⟩,⟨(R Z1654 u128 128),Z7411,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2666⟩,⟨⟨Z316,(R (R Z4164 u48 48) u112 112),Z316,Z316⟩,⟨Z1103,(R Z5871 u120 120),Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z7676,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878⟩,⟨⟨Z543,(R (R Z5040 u48 48) u112 112),Z543,Z543⟩,⟨Z1375,Z6911,Z1375,Z1375⟩,Z2151,Z3321⟩,⟨⟨Z706,(R (R Z5383 u48 48) u112 112),Z706,Z706⟩,⟨Z1535,Z7156,Z1535,Z1535⟩,Z2354,Z3542⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3786,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z938,(R Z5704 u120 120),Z938,Z938⟩,⟨Z1740,Z7451,Z1740,Z1740⟩,(R (R Z2718 u120 120) u124 124)⟩,⟨⟨(R u4 Z353 4),(R (R Z4443 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1182,Z6457,Z1182,Z1182⟩,⟨Z1957,Z7744,Z1957,Z1957⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z580 68),(R Z5153 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1420,Z6972,Z1420,Z1420⟩,Z2194,Z3375⟩,⟨⟨Z723,(R (R Z5466 u48 48) u112 112),Z723,Z723⟩,⟨Z1556,Z7200,Z1556,Z1556⟩,Z2401,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R (R Z5783 u120 120) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,Z7567,Z1790,Z1790⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1232 u87 87) u120 120),Z6721,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,Z1995,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z5231 u87 87) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1464,Z7040,Z1464,Z1464⟩,Z2242,Z3427⟩,⟨⟨Z745,(R (R Z5535 u48 48) u112 112),Z745,Z745⟩,⟨Z1573,Z7239,Z1573,Z1573⟩,Z2443,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z798 78),Z5616,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u64 Z1622 64),Z7295,(R u64 Z1622 64),(R u64 Z1622 64)⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R Z253 u14 14),Z3879,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1067 117),(R (R Z5841 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z7643,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2809 53)⟩,⟨⟨Z493,Z4977,Z493,Z493⟩,⟨(R Z1340 u122 122),Z6852,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2078 u112 112),(R u64 Z3265 64)⟩,⟨⟨(R u78 Z692 78),(R (R Z5308 u87 87) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1513,Z7112,Z1513,Z1513⟩,Z2318,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,(R Z5668 u120 120),Z899,Z899⟩,⟨Z1659,Z7421,Z1659,Z1659⟩,Z2677⟩,⟨⟨(R Z332 u87 87),(R (R Z4240 u87 87) u120 120),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1124,Z6081,Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z7695,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5069 u87 87) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u123 Z1386 123),Z6920,(R u123 Z1386 123),(R u123 Z1386 123)⟩,Z2157,Z3331⟩,⟨⟨Z710,(R (R (R Z5400 u48 48) u112 112) u124 124),Z710,Z710⟩,⟨Z1539,Z7168,Z1539,Z1539⟩,(R (R Z2374 u14 14) u48 48),Z3566⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3793,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z966 u87 87),(R (R (R Z5734 u48 48) u112 112) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1752,Z7474,Z1752,Z1752⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z367 68),(R Z4460 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1189,Z6533,Z1189,Z1189⟩,⟨Z1965,Z7763,Z1965,Z1965⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u68 Z587 68),(R (R Z5176 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1432,Z6982,Z1432,Z1432⟩,(R Z2210 u59 59),Z3385⟩,⟨⟨Z733,(R (R (R Z5490 u48 48) u112 112) u120 120),Z733,Z733⟩,⟨Z1560,Z7218,Z1560,Z1560⟩,Z2416,Z3595⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,Z7578,Z1815,Z1815⟩,(R u53 Z2756 53)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z4664 u48 48) u112 112) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u57 Z1242 57),Z6739,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2008,Z3158⟩,⟨⟨(R u78 Z633 78),(R Z5245 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z7047,Z1472,Z1472⟩,Z2266,Z3443⟩,⟨⟨Z750,(R (R Z5552 u48 48) u112 112),Z750,Z750⟩,⟨Z1586,Z7245,Z1586,Z1586⟩,(R Z2449 u112 112),Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z764,(R (R Z5567 u48 48) u112 112),Z764,Z764⟩,⟨(R Z1600 u87 87),Z7255,(R Z1600 u87 87),(R Z1600 u87 87)⟩,(R u57 (R u53 Z2524 53) 57)⟩,⟨⟨(R u1 Z186 1),Z3859,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),(R (R Z5800 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z7588,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z462 u14 14),(R Z4696 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1302,Z6787,Z1302,Z1302⟩,Z2024,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z651,(R (R Z5273 u87 87) u120 120),Z651,Z651⟩,⟨(R Z1497 u125 125),Z7066,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2290 u112 112),Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5634 u48 48) u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,Z7338,Z1634,Z1634⟩,(R Z2639 u59 59)⟩,⟨⟨(R u78 Z274 78),Z3884,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1087,(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124),Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z7655,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2820 53)⟩,⟨⟨Z518,(R (R Z5005 u48 48) u112 112),Z518,Z518⟩,⟨Z1352,Z6895,Z1352,Z1352⟩,(R u57 Z2089 57),(R u64 Z3273 64)⟩,⟨⟨(R u78 Z699 78),Z5350,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1528,Z7128,Z1528,Z1528⟩,(R (R Z2342 u105 105) u125 125),Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,(R (R Z5687 u48 48) u112 112),Z913,Z913⟩,⟨(R (R Z1706 u105 105) u113 113),Z7432,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2691⟩,⟨⟨(R u4 Z340 4),Z4320,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1135,Z6213,Z1135,Z1135⟩,⟨Z1935,Z7721,Z1935,Z1935⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z5108 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z6936,Z1396,Z1396⟩,Z2177,Z3352⟩,⟨⟨Z715,(R Z5416 u124 124),Z715,Z715⟩,⟨Z1544,Z7186,Z1544,Z1544⟩,(R u78 Z2383 78),Z3577⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R Z5757 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1764,Z7486,Z1764,Z1764⟩,(R u53 Z2736 53)⟩,⟨⟨(R u68 Z378 68),(R (R Z4624 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1202,Z6549,Z1202,Z1202⟩,⟨Z1974,Z7791,Z1974,Z1974⟩,(R u64 Z3064 64)⟩,⟨⟨Z615,(R (R (R Z5201 u48 48) u87 87) u112 112),Z615,Z615⟩,⟨(R Z1445 u124 124),Z7005,(R Z1445 u124 124),(R Z1445 u124 124)⟩,(R u123 Z2221 123),Z3415⟩,⟨⟨Z738,(R Z5517 u120 120),Z738,Z738⟩,⟨Z1566,Z7227,Z1566,Z1566⟩,Z2421,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z5571 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1608,Z7263,Z1608,Z1608⟩,Z2582⟩,⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1023,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z7600,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u78 Z472 78),(R Z4923 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1313,Z6823,Z1313,Z1313⟩,Z2029,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1501,Z7093,Z1501,Z1501⟩,(R (R Z2294 u112 112) u124 124),Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3730,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z875,Z5642,Z875,Z875⟩,⟨Z1646,Z7368,Z1646,Z1646⟩,(R u123 Z2648 123)⟩,⟨⟨Z302,(R Z4108 u120 120),Z302,Z302⟩,⟨Z1098,(R (R (R Z5851 u48 48) u112 112) u124 124),Z1098,Z1098⟩,⟨(R u53 Z1885 53),Z7665,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2865⟩,⟨⟨Z538,(R (R Z5036 u48 48) u112 112),Z538,Z538⟩,⟨(R Z1367 u59 59),Z6906,(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2140,(R u64 Z3282 64)⟩,⟨⟨(R u78 Z703 78),(R Z5378 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1532 78),Z7150,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R (R Z2347 u105 105) u125 125),Z3538⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z917,(R (R Z5691 u48 48) u112 112),Z917,Z917⟩,⟨Z1735,Z7444,Z1735,Z1735⟩,(R (R Z2714 u120 120) u124 124)⟩,⟨⟨(R u4 Z347 4),Z4364,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1153,Z6361,Z1153,Z1153⟩,⟨Z1945,Z7737,Z1945,Z1945⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z566 4),Z5126,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1410,Z6944,Z1410,Z1410⟩,(R (R Z2186 u105 105) u122 122),Z3359⟩,⟨⟨Z719,(R (R Z5436 u48 48) u112 112),Z719,Z719⟩,⟨Z1553,Z7196,Z1553,Z1553⟩,(R u78 Z2393 78),Z3583⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5771 u48 48) u112 112) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z7535,Z1787,Z1787⟩,(R u117 Z2744 117)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u87 87),Z6581,(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z1982,(R u64 Z3071 64)⟩,⟨⟨(R Z622 u14 14),(R Z5221 u87 87),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1450,Z7031,Z1450,Z1450⟩,Z2233,Z3422⟩,⟨⟨Z742,(R (R Z5525 u48 48) u112 112),Z742,Z742⟩,⟨Z1570,Z7233,Z1570,Z1570⟩,Z2440,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z786 78),(R Z5584 u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1615 64),Z7285,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R (R Z2607 u113 113) u122 122)⟩,⟨⟨(R Z249 u14 14),Z3875,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1056 117),(R (R Z5838 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),Z7633,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u78 Z479 78),(R (R Z4972 u48 48) u112 112),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6839,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R Z2056 u48 48),(R u123 Z3255 123)⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1507,Z7101,Z1507,Z1507⟩,Z2304,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3737,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z888,Z5652,Z888,Z888⟩,⟨(R Z1655 u128 128),Z7412,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2667⟩,⟨⟨(R Z328 u87 87),(R Z4192 u87 87),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1114,(R Z5872 u124 124),Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z7683,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u64 Z2879 64)⟩,⟨⟨Z544,(R (R Z5041 u48 48) u112 112),Z544,Z544⟩,⟨(R u123 Z1376 123),Z6912,(R u123 Z1376 123),(R u123 Z1376 123)⟩,Z2152,Z3323⟩,⟨⟨Z707,(R Z5386 u120 120),Z707,Z707⟩,⟨(R u78 Z1536 78),Z7158,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2356,Z3543⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z940,(R (R Z5710 u48 48) u112 112),Z940,Z940⟩,⟨Z1743,Z7457,Z1743,Z1743⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4444 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1183,Z6493,Z1183,Z1183⟩,⟨Z1961,Z7750,Z1961,Z1961⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5158 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1421,Z6976,Z1421,Z1421⟩,Z2196,Z3376⟩,⟨⟨Z728,(R (R Z5474 u48 48) u112 112),Z728,Z728⟩,⟨Z1557,Z7206,Z1557,Z1557⟩,Z2412,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R Z5785 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1791,Z7568,Z1791,Z1791⟩,Z2753⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u87 87) u120 120),Z6725,(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,Z1998,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z629 78),(R Z5233 u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1469,Z7042,Z1469,Z1469⟩,Z2245,Z3428⟩,⟨⟨Z746,(R Z5538 u120 120),Z746,Z746⟩,⟨Z1580,Z7242,Z1580,Z1580⟩,Z2444,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z809 u112 112),(R (R Z5618 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1623,Z7301,Z1623,Z1623⟩,Z2613⟩,⟨⟨(R Z254 u14 14),Z3880,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1069 117),(R (R Z5842 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z7646,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2810 53)⟩,⟨⟨Z505,Z4978,Z505,Z505⟩,⟨Z1341,Z6854,Z1341,Z1341⟩,(R (R Z2080 u112 112) u120 120),(R u64 Z3266 64)⟩,⟨⟨(R u78 Z693 78),(R (R Z5320 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1515,Z7116,Z1515,Z1515⟩,Z2319,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3745,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z901,(R (R Z5673 u48 48) u112 112),Z901,Z901⟩,⟨(R u1 Z1663 1),Z7424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2680⟩,⟨⟨(R Z333 u87 87),(R (R Z4244 u87 87) u124 124),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1126,Z6085,Z1126,Z1126⟩,⟨(R u117 Z1914 117),Z7699,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z551 4),(R Z5071 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u123 Z1387 123),Z6926,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2160,Z3337⟩,⟨⟨Z711,(R (R Z5401 u48 48) u112 112),Z711,Z711⟩,⟨(R u78 Z1540 78),Z7170,(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2379,Z3568⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3794,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z967,(R (R (R Z5735 u48 48) u112 112) u124 124),Z967,Z967⟩,⟨Z1755,Z7477,Z1755,Z1755⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4528 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1191,Z6535,Z1191,Z1191⟩,⟨Z1968,Z7785,Z1968,Z1968⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u68 Z589 68),(R (R Z5177 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1441,Z6989,Z1441,Z1441⟩,(R Z2212 u59 59),Z3388⟩,⟨⟨Z734,(R (R (R Z5491 u48 48) u112 112) u124 124),Z734,Z734⟩,⟨Z1561,Z7221,Z1561,Z1561⟩,Z2417,Z3596⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R (R Z5796 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z7579,Z1818,Z1818⟩,(R u53 Z2757 53)⟩,⟨⟨Z440,(R (R Z4668 u48 48) u112 112),Z440,Z440⟩,⟨(R u57 Z1248 57),Z6746,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2009,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z634 78),(R Z5246 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z7051,Z1473,Z1473⟩,(R Z2267 u48 48),Z3445⟩,⟨⟨Z752,(R Z5555 u120 120),Z752,Z752⟩,⟨Z1589,Z7246,Z1589,Z1589⟩,(R Z2450 u112 112),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z766,(R (R (R Z5568 u48 48) u112 112) u120 120),Z766,Z766⟩,⟨(R Z1601 u87 87),Z7259,(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u57 (R u53 Z2525 53) 57)⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z7595,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2762 53)⟩,⟨⟨Z464,Z4704,Z464,Z464⟩,⟨Z1305,Z6788,Z1305,Z1305⟩,Z2025,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7076,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2291 u112 112) u124 124),Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5635 u48 48) u112 112) u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1637,Z7341,Z1637,Z1637⟩,Z2645⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1088,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1088,Z1088⟩,⟨Z1871,Z7656,Z1871,Z1871⟩,(R u53 Z2821 53)⟩,⟨⟨Z523,(R (R Z5014 u48 48) u112 112),Z523,Z523⟩,⟨Z1358,Z6899,Z1358,Z1358⟩,(R u57 Z2095 57),(R u64 Z3275 64)⟩,⟨⟨(R u78 Z700 78),Z5351,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1529 78),Z7135,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R (R Z2344 u105 105) u125 125),Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z914,(R (R Z5688 u48 48) u112 112),Z914,Z914⟩,⟨Z1712,Z7434,Z1712,Z1712⟩,Z2695⟩,⟨⟨(R u4 Z341 4),(R (R Z4344 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1137,Z6253,Z1137,Z1137⟩,⟨Z1937,Z7728,Z1937,Z1937⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z561 4),(R Z5111 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,Z6940,Z1398,Z1398⟩,Z2180,Z3353⟩,⟨⟨Z716,Z5418,Z716,Z716⟩,⟨(R u78 Z1545 78),Z7190,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u78 Z2384 78),Z3579⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R (R Z5761 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z7512,Z1765,Z1765⟩,(R u117 Z2737 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4652 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1207,Z6553,Z1207,Z1207⟩,⟨Z1975,Z7838,Z1975,Z1975⟩,Z3068⟩,⟨⟨Z618,(R Z5208 u87 87),Z618,Z618⟩,⟨(R Z1446 u124 124),Z7007,(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2222,Z3417⟩,⟨⟨Z739,(R Z5518 u124 124),Z739,Z739⟩,⟨Z1567,Z7228,Z1567,Z1567⟩,(R Z2426 u48 48),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z5573 u120 120),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1611,Z7266,Z1611,Z1611⟩,Z2585⟩,⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z7601,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 Z473 78),(R Z4924 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1325,Z6827,Z1325,Z1325⟩,Z2033,Z3211⟩,⟨⟨(R u78 Z683 78),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1502,Z7096,Z1502,Z1502⟩,Z2295,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,(R Z5648 u120 120),Z882,Z882⟩,⟨Z1649,Z7386,Z1649,Z1649⟩,Z2649⟩,⟨⟨Z303,(R Z4112 u124 124),Z303,Z303⟩,⟨Z1100,(R (R Z5852 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1900 117),Z7667,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u64 Z2876 64)⟩,⟨⟨Z540,(R (R (R Z5038 u48 48) u112 112) u120 120),Z540,Z540⟩,⟨Z1372,Z6907,Z1372,Z1372⟩,Z2147,Z3317⟩,⟨⟨(R u78 Z704 78),(R Z5379 u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1533,Z7152,Z1533,Z1533⟩,Z2348,Z3539⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3782,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z922,(R (R Z5692 u48 48) u112 112),Z922,Z922⟩,⟨Z1736,Z7448,Z1736,Z1736⟩,(R Z2716 u124 124)⟩,⟨⟨(R u4 Z351 4),(R (R Z4396 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1154,Z6409,Z1154,Z1154⟩,⟨Z1949,Z7738,Z1949,Z1949⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z574 68),(R Z5134 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1415,Z6960,Z1415,Z1415⟩,(R (R Z2187 u105 105) u122 122),Z3372⟩,⟨⟨Z720,Z5442,Z720,Z720⟩,⟨Z1554,Z7197,Z1554,Z1554⟩,(R u78 Z2394 78),Z3585⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R Z5772 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,Z7537,Z1788,Z1788⟩,(R u117 Z2745 117)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u87 87) u120 120),Z6677,(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,Z1984,Z3072⟩,⟨⟨(R Z623 u14 14),(R Z5222 u87 87),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1458,Z7034,Z1458,Z1458⟩,(R u123 Z2234 123),Z3424⟩,⟨⟨Z743,(R Z5528 u120 120),Z743,Z743⟩,⟨Z1571,Z7236,Z1571,Z1571⟩,Z2441,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z787 78),(R (R Z5591 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1618,Z7287,Z1618,Z1618⟩,(R (R Z2608 u113 113) u122 122)⟩,⟨⟨(R Z250 u14 14),Z3876,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1058 117),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),Z7637,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u78 Z485 78),Z4973,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6848,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2060,(R u123 Z3256 123)⟩,⟨⟨(R u78 Z689 78),(R (R Z5303 u87 87) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,Z7105,Z1509,Z1509⟩,Z2310,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3738,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z895,(R Z5659 u120 120),Z895,Z895⟩,⟨(R Z1656 u128 128),Z7417,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2668⟩,⟨⟨Z329,(R Z4216 u87 87),Z329,Z329⟩,⟨Z1115,Z5989,Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z7688,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57)⟩,⟨⟨Z545,(R Z5054 u124 124),Z545,Z545⟩,⟨(R u123 Z1377 123),Z6913,(R u123 Z1377 123),(R u123 Z1377 123)⟩,Z2154,Z3325⟩,⟨⟨Z708,(R (R Z5398 u48 48) u112 112),Z708,Z708⟩,⟨Z1537,Z7161,Z1537,Z1537⟩,Z2365,Z3550⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z941,(R Z5713 u120 120),Z941,Z941⟩,⟨Z1744,Z7468,Z1744,Z1744⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z365 68),Z4452,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1184,Z6513,Z1184,Z1184⟩,⟨Z1962,Z7757,Z1962,Z1962⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1423,Z6977,Z1423,Z1423⟩,Z2198,Z3382⟩,⟨⟨Z730,(R (R Z5481 u48 48) u112 112),Z730,Z730⟩,⟨Z1558,Z7216,Z1558,Z1558⟩,Z2413,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R Z5787 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,Z7572,Z1813,Z1813⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u120 120),Z6733,(R Z1234 u120 120),(R Z1234 u120 120)⟩,Z2003,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z631 78),(R Z5234 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z7043,Z1470,Z1470⟩,Z2256,Z3430⟩,⟨⟨Z748,(R (R Z5544 u48 48) u112 112),Z748,Z748⟩,⟨Z1582,Z7243,Z1582,Z1582⟩,Z2446,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R Z5625 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1624 64),Z7305,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2623⟩,⟨⟨(R u78 Z263 78),Z3881,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1076,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1076,Z1076⟩,⟨(R u68 Z1860 68),Z7647,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z512,(R (R Z4984 u48 48) u112 112),Z512,Z512⟩,⟨Z1346,Z6872,Z1346,Z1346⟩,(R (R Z2081 u112 112) u120 120),(R u64 Z3268 64)⟩,⟨⟨(R u78 Z694 78),(R (R Z5333 u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1518,Z7118,Z1518,Z1518⟩,Z2320,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3749,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z903,(R Z5676 u120 120),Z903,Z903⟩,⟨(R u65 Z1689 65),Z7426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2681⟩,⟨⟨Z334,(R Z4248 u87 87),Z334,Z334⟩,⟨Z1127,Z6129,Z1127,Z1127⟩,⟨(R u117 Z1917 117),Z7701,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z5081 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1388 u89 89),Z6933,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2161,Z3339⟩,⟨⟨Z712,(R (R Z5402 u48 48) u112 112),Z712,Z712⟩,⟨Z1541,Z7176,Z1541,Z1541⟩,Z2380,Z3570⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3795,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z968 u87 87),(R (R Z5736 u48 48) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1760,Z7480,Z1760,Z1760⟩,(R u53 Z2731 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4562 u48 48) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,Z6537,Z1195,Z1195⟩,⟨Z1971,Z7787,Z1971,Z1971⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u68 Z590 68),(R Z5188 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1442 u124 124),Z6990,(R Z1442 u124 124),(R Z1442 u124 124)⟩,(R Z2214 u59 59),Z3390⟩,⟨⟨Z735,(R (R Z5492 u48 48) u112 112),Z735,Z735⟩,⟨Z1562,Z7222,Z1562,Z1562⟩,Z2418,Z3601⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,⟨(R u68 Z1006 68),(R (R Z5797 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z7582,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2758 53)⟩,⟨⟨Z450,(R (R Z4670 u48 48) u112 112),Z450,Z450⟩,⟨Z1288,Z6755,Z1288,Z1288⟩,Z2010,(R u64 Z3171 64)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,Z7055,Z1476,Z1476⟩,(R Z2268 u48 48),Z3465⟩,⟨⟨Z754,(R (R Z5559 u48 48) u112 112),Z754,Z754⟩,⟨Z1591,Z7248,Z1591,Z1591⟩,(R Z2452 u112 112),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24017 ok24017)
