import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s30945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 8117360110635189665818) (lf 90117)) (node (lf 105014032031887) (lf 981884783251111990) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124077) (lf 927847081589604404) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1022438072027676698) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 7379454317793767374980) (lf 3506485) (lf 855787289199493180) (lf 7379454317793767374980)) (node (lf 10847144912192706764806) (lf 981896874993221637) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7121298999747529801888) (lf 8043645209526441345082) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9003074085041039229124) (lf 855787289937690684) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 1144039658604183652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107537483) (lf 981902380201885772) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 675616915825278988) (lf 2056363) (lf 2056363))) (node (node (lf 12550627467) (lf 1080950779503951877) (lf 12550627467) (lf 12550627467)) (node (lf 11363464594523139899412) (lf 8855464062964560855070) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8781650092566125297806) (lf 1022405085873045518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 6936651393026784149524) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597579) (lf 3211535) (lf 8191147090228696973344) (lf 1597579)) (node (lf 1297054836638023696) (lf 918836587491065914) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823350956063) (lf 119861129461812) (lf 69823350956063) (lf 69823350956063)) (node (lf 1576329145188204574) (lf 1022431475360464928) (lf 1576329145188204574) (lf 1576329145188204574))) (node (node (lf 1155085) (lf 3350935) (lf 8191237178713918963774) (lf 1155085)) (node (lf 3825606697) (lf 117661569687630) (lf 3825606697) (lf 3825606697)) (node (lf 6778560579) (lf 9371873833230728282170) (lf 6778560579) (lf 6778560579)) (node (lf 9076870068535266394278) (lf 1130524465366270012) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83572884127876) (lf 3359091) (lf 83572884127876) (lf 83572884127876)) (node (lf 855780697633505422) (lf 963864888860835870) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535388872717) (lf 9371927887421373104206) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7010609501709550452748) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832607387) (lf 117659287986220) (lf 14832607387) (lf 14832607387)) (node (lf 100617327796375) (lf 7084387488397454164012) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432137) (lf 1130491477332590612) (lf 14027432137) (lf 14027432137)) (node (lf 8523800631) (lf 7010609506107596963860) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 581639) (lf 3277083) (lf 990879885126467616) (lf 581639)) (node (lf 12953329817) (lf 1144016568389681159) (lf 12953329817) (lf 12953329817)) (node (lf 12819325087) (lf 9371783759039157452854) (lf 12819325087) (lf 12819325087)) (node (lf 140202699514015) (lf 1022421580024102948) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10671497359) (lf 3211601) (lf 10671497359) (lf 10671497359)) (node (lf 3959775267) (lf 125358687682565) (lf 3959775267) (lf 3959775267)) (node (lf 118211393167559) (lf 7600977398250670227520) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257865) (lf 1130512371275055172) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174686381) (lf 7527109338470707314718) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 9371981937213971415130) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 7674521152677973508110) (lf 1958119) (lf 1958119))) (node (node (lf 990895282853150860) (lf 102258474123269) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953526455) (lf 8412634126500250615852) (lf 12953526455) (lf 12953526455)) (node (lf 6241853509) (lf 1022438071625023508) (lf 6241853509) (lf 6241853509)) (node (lf 16510779576) (lf 6936696430122569564182) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 79791760605869320014184452) (lf 3227943) (lf 8117504231320823922724) (lf 79791760605869320014184452)) (node (lf 55528894341157) (lf 1035933474257108997) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010401) (lf 8855364996966898057270) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876195) (lf 1022439172344627238) (lf 1876195) (lf 1876195))) (node (node (lf 5436088337) (lf 3391835) (lf 5436088337) (lf 5436088337)) (node (lf 90671650296583557193433100) (lf 1035947767908483077) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 1080981571198910528) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1022439175163199568) (lf 811083) (lf 811083))) (node (node (lf 12416393367) (lf 774706006252159006) (lf 12416393367) (lf 12416393367)) (node (lf 3959857203) (lf 8043699237328807100446) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 1130500272888872972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789224625) (lf 8191075022739054264334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52228882915343) (lf 126450682724357) (lf 52228882915343) (lf 52228882915343)) (node (lf 11584834533905444192282) (lf 9371981911925203976236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1108007568553853078) (lf 124804636803094) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773386943) (lf 8117414151631694954518) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 8117450182627737239578) (lf 286731)) (node (lf 122606218043535) (lf 1080963973643681797) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074925) (lf 1035933474257109044) (lf 4094074925) (lf 4094074925)) (node (lf 761947) (lf 1022408385615937568) (lf 761947) (lf 761947))) (node (node (lf 2885787659) (lf 3424567) (lf 882808886963765308) (lf 2885787659)) (node (lf 15503515811) (lf 1026932874152804428) (lf 15503515811) (lf 15503515811)) (node (lf 869299194036617376) (lf 9371810782835944980538) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 1022424880169648188) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3228009) (lf 14161191059) (lf 14161191059)) (node (lf 11879669927) (lf 1144040757645852677) (lf 11879669927) (lf 11879669927)) (node (lf 13893214411) (lf 8412697194487219961932) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 8117288045344570212364) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776331) (lf 1144001175697211422) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 9372026940224896368670) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 1022420479036063758) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 8117261028144852451348) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 8117396142730743578656) (lf 7158066364012550996100)) (node (lf 1297071879269580816) (lf 117660227526714) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 69823216672799) (lf 1144034160575987764) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967070879) (lf 990879885596262432) (lf 14967070879) (lf 14967070879))) (node (node (lf 9887797121270128132100) (lf 3227975) (lf 8560226106682844512324) (lf 9887797121270128132100)) (node (lf 11879653543) (lf 1026933971449659397) (lf 11879653543) (lf 11879653543)) (node (lf 125907840311491) (lf 1080981570796257338) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1044959920737026108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256632912558071889926) (lf 3506547) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1071961176731336846) (lf 837756396002246686) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947140) (lf 1026940576170016858) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 8560136003903971360780) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684894349) (lf 1026915279751708677) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651925158) (lf 8855274919476792344620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948497) (lf 1130500273425743892) (lf 16174948497) (lf 16174948497)) (node (lf 2023639) (lf 8191201126827155750932) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1630343) (lf 3277089) (lf 7231916400593078714404) (lf 1630343)) (node (lf 2885984291) (lf 918839886160166976) (lf 2885984291) (lf 2885984291)) (node (lf 17114325175) (lf 8043645207327418089526) (lf 17114325175) (lf 17114325175)) (node (lf 14966988961) (lf 1022431475628900388) (lf 14966988961) (lf 14966988961))) (node (node (lf 13892706443) (lf 3375445) (lf 13892706443) (lf 13892706443)) (node (lf 11611234443) (lf 126458199580774) (lf 11611234443) (lf 11611234443)) (node (lf 127007486173379) (lf 8486421113790339317824) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241481) (lf 138001863344196) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3441023) (lf 1677910037) (lf 1677910037)) (node (lf 16174817457) (lf 8855274911780210950174) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132620) (lf 9372026979807314968678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 6936669404126758780942) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121435) (lf 105562042269748) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526425) (lf 963883581498310700) (lf 12953526425) (lf 12953526425)) (node (lf 1531274456747098180) (lf 1022405086409916438) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 2089211) (lf 720658409657204758) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384583) (lf 3375405) (lf 8117414160427787976742) (lf 1384583)) (node (lf 125905692565667) (lf 1080969471201902597) (lf 125905692565667) (lf 125905692565667)) (node (lf 35737953509409) (lf 1144031965311123510) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 1130506872374657072) (lf 1876069) (lf 1876069))) (node (node (lf 11879456911) (lf 3539291) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238057828838834188) (lf 1080983766262743130) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 8855419045659984740416) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 138003608223832) (lf 1958125) (lf 1958125))) (node (node (lf 828750302635278484) (lf 864777998799732766) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12282388627) (lf 963883580558786590) (lf 12282388627) (lf 12282388627)) (node (lf 114912858300559) (lf 1022424876948422668) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367650955440) (lf 8117360104038119899150) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030431767) (lf 139646432870405) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015911276699) (lf 1080963973643681844) (lf 105015911276699) (lf 105015911276699)) (node (lf 52233044189259) (lf 1044959918186889238) (lf 52233044189259) (lf 52233044189259)) (node (lf 1148555359906676926) (lf 8117423158830949711894) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 8117306070738196004896) (lf 1335429)) (node (lf 8191075032088930599054) (lf 1144014369366392837) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559213) (lf 117661435002932) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 846764697520144416) (lf 1810651) (lf 1810651))) (node (node (lf 10403029131) (lf 3309881) (lf 8117459208518689669180) (lf 10403029131)) (node (lf 1384489) (lf 1035940073541779532) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 8412634134196832010298) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 936852083230507068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (node (lf 11879637135) (lf 1144046255204073477) (lf 11879637135) (lf 11879637135)) (node (lf 13893198019) (lf 9371981929517390020684) (lf 13893198019) (lf 13893198019)) (node (lf 893029) (lf 8191093036038052151308) (lf 893029) (lf 893029))) (node (node (lf 10805797005) (lf 94567060111404) (lf 10805797005) (lf 10805797005)) (node (lf 93694038668630720082395158) (lf 981879282806980652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396716465226540187664) (lf 1022431474152505358) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056371) (lf 8117288049742616723476) (lf 2056371) (lf 2056371)))) (node (node (node (lf 565253) (lf 3326229) (lf 8191201133424225517600) (lf 565253)) (node (lf 1319071) (lf 1026922978682372154) (lf 1319071) (lf 1319071)) (node (lf 12953575607) (lf 1144046255204073524) (lf 12953575607) (lf 12953575607)) (node (lf 17114587343) (lf 1130525562998865952) (lf 17114587343) (lf 17114587343))) (node (node (lf 13758734477) (lf 3440973) (lf 990900775847395398) (lf 13758734477)) (node (lf 12416524453) (lf 1080977169192976462) (lf 12416524453) (lf 12416524453)) (node (lf 1026930679425286276) (lf 8855419042361449857082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282128667113555558440) (lf 1022431477373730878) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 1144001175226843166) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939107644646129676) (lf 1080989269256700004) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 5682263785514463297550) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832279693) (lf 1035922481221517356) (lf 14832279693) (lf 14832279693)) (node (lf 9076653868811560468630) (lf 963875884916801580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698602707) (lf 1022421578950361108) (lf 14698602707) (lf 14698602707)) (node (lf 17114783927) (lf 990873288056700948) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 204805) (lf 3424547) (lf 6936804524210208047140) (lf 204805)) (node (lf 12013838499) (lf 117660630163520) (lf 12013838499) (lf 12013838499)) (node (lf 35738356260897) (lf 9371810780636921724982) (lf 35738356260897) (lf 35738356260897)) (node (lf 14899970208) (lf 1130500274633703462) (lf 14899970208) (lf 14899970208))) (node (node (lf 1140973581) (lf 3539285) (lf 1140973581) (lf 1140973581)) (node (lf 12550758563) (lf 131955757736048) (lf 12550758563) (lf 12550758563)) (node (lf 8486430125394151096454) (lf 8043708263219759530048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 1044959921273897028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797333) (lf 3309953) (lf 2214797333) (lf 2214797333)) (node (lf 106114751766673) (lf 963875883977277470) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232238784583) (lf 1022398488668962828) (lf 52232238784583) (lf 52232238784583)) (node (lf 7583965233) (lf 6125039686479826386958) (lf 7583965233) (lf 7583965233))) (node (node (lf 52229017165847) (lf 113258623778868) (lf 52229017165847) (lf 52229017165847)) (node (lf 33539064422427) (lf 1026938374328188972) (lf 33539064422427) (lf 33539064422427)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 892989) (lf 6936723451720333836310) (lf 892989) (lf 892989)))) (node (node (node (lf 1384581) (lf 3211569) (lf 8117450194722365145136) (lf 1384581)) (node (lf 1026913085091496068) (lf 1144019867394883648) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691421881) (lf 8855464076158700388406) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422340206660) (lf 1022431476434206768) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511141) (lf 1144034161046044762) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 9371972915721065496640) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 6936615359831718608908) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707979) (lf 927828393583034398) (lf 50031738707979) (lf 50031738707979)) (node (lf 33538661834789) (lf 9371873817837565493278) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606508239) (lf 1022431474018287628) (lf 131406606508239) (lf 131406606508239)) (node (lf 974899) (lf 8191201123528620867598) (lf 974899) (lf 974899))) (node (node (lf 105014166282395) (lf 837769595174993974) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150619963546) (lf 927843783054671924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287955624935450) (lf 1130500273828397082) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8523751489) (lf 990874387568328726) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 6789194540624220913696) (lf 1335431)) (node (lf 8191210140077751713934) (lf 864793387331960837) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 1080976068271767604) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451407) (lf 1022424878290599968) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13624270987) (lf 3440955) (lf 990895278289256508) (lf 13624270987)) (node (lf 7046766631) (lf 1144026464464650316) (lf 7046766631) (lf 7046766631)) (node (lf 14161633475) (lf 963883582437834810) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 124807186939964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3556941843) (lf 3506539) (lf 3556941843) (lf 3556941843)) (node (lf 16040468623) (lf 774706000816341022) (lf 16040468623) (lf 16040468623)) (node (lf 14698504331) (lf 1144031966921736270) (lf 14698504331) (lf 14698504331)) (node (lf 892973) (lf 8191147079233580695564) (lf 892973) (lf 892973))) (node (node (lf 12684845205) (lf 864785695515344940) (lf 12684845205) (lf 12684845205)) (node (lf 105015777091751) (lf 963870387358580780) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027448521) (lf 1022438071222370318) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056518695862450) (lf 8117360107336654782484) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1613957) (lf 3277079) (lf 882793493800976416) (lf 1613957)) (node (lf 12953329823) (lf 1080966174076698682) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 963872587052957750) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612375) (lf 1130500274499485732) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370651179753903570950) (lf 3440975) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15637881001) (lf 1144027564110495822) (lf 15637881001) (lf 15637881001)) (node (lf 12027628456416746422278) (lf 9371972912422530613306) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638257893) (lf 1022438074443595838) (lf 15638257893) (lf 15638257893))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124835161333628944) (lf 8043600158137004769310) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 112713566560397) (lf 1144046261109768304) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 6124994650483552600078) (lf 16175194319) (lf 16175194319))) (node (node (lf 990879889287708812) (lf 1144008872278605868) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11511025036863824265240) (lf 9371810775139363586092) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14698569875) (lf 1022431474555158548) (lf 14698569875) (lf 14698569875)) (node (lf 16577798329) (lf 6936669408524805292054) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 335889) (lf 3260709) (lf 7231979450987862016036) (lf 335889)) (node (lf 1351717) (lf 981890280943468608) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 8486421108292781178934) (lf 4362592313) (lf 4362592313)) (node (lf 827491) (lf 1022424878693253158) (lf 827491) (lf 827491))) (node (node (lf 2214731789) (lf 3277145) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 139652339130494) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 9371873836529263165504) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022439174492110918) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 125353386082309) (lf 5972959257) (lf 5972959257)) (node (lf 132504104607889) (lf 8855301933377975222302) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232104534087) (lf 1130491476795719692) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191877809) (lf 7231844330904412749838) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 17044242358287) (lf 119855693643828) (lf 17044242358287) (lf 17044242358287)) (node (lf 11584834534455804051498) (lf 8855419034664868462636) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1108007568553951430) (lf 1022424877619511318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800639) (lf 7231970436092025864214) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1646737) (lf 3375413) (lf 8117450199120411656248) (lf 1646737)) (node (lf 56628540153895) (lf 927853682484691020) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557171377) (lf 9372026953419035902006) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 1130524464560963632) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7674638256168252850316) (lf 3506533) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915460010125) (lf 1035953267681312868) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 963883583645794380) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059))) (node (node (lf 12550660251) (lf 981871589111578654) (lf 12550660251) (lf 12550660251)) (node (lf 33538661720085) (lf 1144031963700510750) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 1022439170599796748) (lf 122609439662223) (lf 122609439662223)) (node (lf 1666396739890462770) (lf 8191345238716696985614) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 105014166282383) (lf 918834388602028086) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 1035930175722176564) (lf 35738222026805) (lf 35738222026805)) (node (lf 122610245001371) (lf 1022424877887946778) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 7010483408616565243930) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 7010609509406131847194) (lf 286725)) (node (lf 122606218076303) (lf 1026920777309929477) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977645) (lf 117660629598260) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956382669815962) (lf 1044959918455324698) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1138699) (lf 3522869) (lf 8117423179721670639676) (lf 1138699)) (node (lf 15503532199) (lf 981896877879017548) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 8412580091001303466042) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041039229092) (lf 1022421581634715708) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 1144039658738401380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107553867) (lf 1035945575730430028) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 8117243009348296425484) (lf 1663147) (lf 1663147))) (node (node (lf 14698111115) (lf 1080950780913909790) (lf 14698111115) (lf 14698111115)) (node (lf 1499191) (lf 9371972897029367824414) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125265038) (lf 1130491476929937422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 675621313871790100) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1335443) (lf 3244303) (lf 6936804522011184791584) (lf 1335443)) (node (lf 1297071879269629976) (lf 927843786745823290) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 34638576148511) (lf 131955757547572) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967070935) (lf 1130517866417356832) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 999903577189843006) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 117661569704014) (lf 7046832169) (lf 7046832169)) (node (lf 5167980613) (lf 981902378993926202) (lf 5167980613) (lf 5167980613)) (node (lf 9076843046387410583718) (lf 999902478013808700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 1071961176731369638) (lf 8412490003615593103390) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51132727140365) (lf 9371972923417646891086) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676909) (lf 7231970430594467725324) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805747853) (lf 117659288002604) (lf 10805747853) (lf 10805747853)) (node (lf 105015642742935) (lf 8043618180232095678508) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948557) (lf 1022407285298987028) (lf 16174948557) (lf 16174948557)) (node (lf 7986798647) (lf 7231970434992514236436) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1171591) (lf 3178785) (lf 8191345248612301635616) (lf 1171591)) (node (lf 12953329809) (lf 1144016568994218042) (lf 12953329809) (lf 12953329809)) (node (lf 17114325179) (lf 7527136373262611120182) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 1130507971080994852) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 13892722831) (lf 3244369) (lf 13892722831) (lf 13892722831)) (node (lf 1417387) (lf 125358687952996) (lf 1417387) (lf 1417387)) (node (lf 127007486189767) (lf 963882483328843840) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257833) (lf 1022431477776384068) (lf 15638257833) (lf 15638257833))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953460905) (lf 963872585442344990) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898132676) (lf 9372026973210245202010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718415) (lf 8117243010447808053262) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 102263507337268) (lf 1302559) (lf 1302559)) (node (lf 12416639145) (lf 8486421102795223040044) (lf 12416639145) (lf 12416639145)) (node (lf 6241853461) (lf 1022439171136667668) (lf 6241853461) (lf 6241853461)) (node (lf 135256306679992) (lf 7010483406417541988374) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1106053) (lf 3260711) (lf 990882084149723172) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1035933476337795136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 9371873831031705026614) (lf 4362575929) (lf 4362575929)) (node (lf 1892579) (lf 1130525563401519142) (lf 1892579) (lf 1892579))) (node (node (lf 5436219409) (lf 3440987) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 1035947769988956250) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 1144031965982212160) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1130525566220091472) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 86870344499230) (lf 10805780629) (lf 10805780629)) (node (lf 3959873587) (lf 8412634118803669221406) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644899552838074382) (lf 846753702403866636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587536) (lf 6936714440123032567822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 52231030431771) (lf 131948911951877) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559963) (lf 9372026947921477763116) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 137998776336406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443678942) (lf 8191201127926667378710) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 990876586591584282) (lf 77978150488493595035746308)) (node (lf 122608365592727) (lf 1080963975053443126) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115557187757) (lf 1080969471201902644) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241869901) (lf 1130494776672829472) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812062219) (lf 3211577) (lf 8117450201319434911804) (lf 1812062219)) (node (lf 127005875298467) (lf 1026932874287022156) (lf 127005875298467) (lf 127005875298467)) (node (lf 869298094524989600) (lf 7600977394952135344186) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 65428391796839) (lf 1130511271226540092) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10403111059) (lf 3260777) (lf 10403111059) (lf 10403111059)) (node (lf 12819243179) (lf 1144040758115811430) (lf 12819243179) (lf 12819243179)) (node (lf 13758980291) (lf 8855419052257054507084) (lf 13758980291) (lf 13758980291)) (node (lf 925805) (lf 6936714439023520940044) (lf 925805) (lf 925805))) (node (node (lf 120409073901723) (lf 1144001175226662919) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307680295) (lf 837764092583641132) (lf 34638307680295) (lf 34638307680295)) (node (lf 44535523155985) (lf 1130506870092955662) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 7231844334202947633172) (lf 2023603) (lf 2023603)))) (node (node (node (lf 106501) (lf 3195157) (lf 8191183119025716002848) (lf 106501)) (node (lf 10805829785) (lf 981886979388424197) (lf 10805829785) (lf 10805829785)) (node (lf 106115691405495) (lf 1080989262411497524) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967038159) (lf 1022438072430329888) (lf 14967038159) (lf 14967038159))) (node (node (lf 9887797121270329483268) (lf 3260743) (lf 990899676335767620) (lf 9887797121270329483268)) (node (lf 12416524455) (lf 1026933973664432206) (lf 12416524455) (lf 12416524455)) (node (lf 125907840344261) (lf 1144031965579558970) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 1130531062436134972) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10256632915856673923078) (lf 3539315) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1071961176328683662) (lf 864777994169122846) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344237589254090412032012) (lf 1080983771698561114) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523751535) (lf 8117423153333391573004) (lf 8523751535) (lf 8523751535))) (node (node (lf 14832377997) (lf 1026915281966759980) (lf 14832377997) (lf 14832377997)) (node (lf 9076653869361651925142) (lf 9371783753541599313964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855378520966094717072) (lf 846758100450377748) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023607) (lf 8191210134026410508308) (lf 2023607) (lf 2023607)))) (node (node (node (lf 139271) (lf 3293473) (lf 8117360116132747804708) (lf 139271)) (node (lf 87650737709102135901454371) (lf 927847081589604357) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325151) (lf 8412580088802280210486) (lf 17114325151) (lf 17114325151)) (node (lf 14832771233) (lf 124805576327204) (lf 14832771233) (lf 14832771233))) (node (node (lf 13892837519) (lf 3424597) (lf 13892837519) (lf 13892837519)) (node (lf 1400995) (lf 126458199597158) (lf 1400995) (lf 1400995)) (node (lf 127008023044291) (lf 8855355995265201438784) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241449) (lf 1022438074846249028) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214797335) (lf 3473791) (lf 2214797335) (lf 2214797335)) (node (lf 16174686353) (lf 9371783745845017919518) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 138001326563388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 7010456380421731205134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52229017165851) (lf 105562176487476) (lf 52229017165851) (lf 52229017165851)) (node (lf 864792845495894168) (lf 8855364991469339918380) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1531274456344330260) (lf 1130491477466808342) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2056411) (lf 8117288050842128351254) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646727) (lf 3440941) (lf 6936804530807277813808) (lf 1646727)) (node (lf 125905692598437) (lf 1080969472611582016) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543153) (lf 8855419040162426601526) (lf 4362543153) (lf 4362543153)) (node (lf 59930430971973) (lf 1130507971886301232) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 14026940559) (lf 3162463) (lf 14026940559) (lf 14026940559)) (node (lf 90673421238059478307602444) (lf 1080983764853276679) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047094345) (lf 9371927879724791709760) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 127558583386200) (lf 1941731) (lf 1941731))) (node (node (lf 1269787) (lf 918821190502694917) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 8043708244528061857822) (lf 12550824099) (lf 12550824099)) (node (lf 122609573945543) (lf 1130511268005314572) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085497268139327664) (lf 6936804512115580141582) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 52231030431759) (lf 139646903238708) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015911211163) (lf 1144014369366392884) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 1022405086678351898) (lf 51133398278171) (lf 51133398278171)) (node (lf 9408965512754617893054) (lf 8191210135125922136086) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 6936723457217891975200) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1144014369836744758) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565801365676) (lf 981896874993221684) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832853197) (lf 1022420480244023328) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476770955) (lf 3326265) (lf 936852082492309564) (lf 11476770955)) (node (lf 2751782949) (lf 1080976068271767557) (lf 2751782949) (lf 2751782949)) (node (lf 14161584323) (lf 8486421110491804434490) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (node (lf 16040468647) (lf 1144046255673950320) (lf 16040468647) (lf 16040468647)) (node (lf 14698537163) (lf 9372026965513663807564) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 7231871351402665394188) (lf 7315693645) (lf 7315693645))) (node (node (lf 12684894363) (lf 819749699107340332) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407855638) (lf 1026915279751774252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716465226405969936) (lf 1130517865209397262) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859795) (lf 7010501419716539875348) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1155205) (lf 3162391) (lf 7674701306558673305632) (lf 1155205)) (node (lf 106113677910169) (lf 1035930177802911802) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691372703) (lf 7084387493895012302902) (lf 106115691372703) (lf 106115691372703)) (node (lf 14966972575) (lf 1044959918857977888) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 1044949469739286608) (lf 7527046280383705464964)) (node (lf 15637749925) (lf 1080977169327194190) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878448541828) (lf 9371927876426256826426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960348811304) (lf 1130517868430622782) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215908654132547092496) (lf 6863008537417445982238) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344827939109294114897932) (lf 1144039664040001636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 5903624714399380570126) (lf 8523735119) (lf 8523735119))) (node (node (lf 14832607381) (lf 1080958476085460997) (lf 14832607381) (lf 14832607381)) (node (lf 1515577) (lf 8043645201829859950636) (lf 1515577) (lf 1515577)) (node (lf 14430134467) (lf 1130507970007253012) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 8191345242015231868948) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335877) (lf 3178789) (lf 7231970443788607258660) (lf 335877)) (node (lf 11476983971) (lf 117660630179904) (lf 11476983971) (lf 11476983971)) (node (lf 4362592317) (lf 7600977392753112088630) (lf 4362592317) (lf 4362592317)) (node (lf 122060556337312) (lf 846767996055027750) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 2214731791) (lf 3178841) (lf 2214731791) (lf 2214731791)) (node (lf 12550758539) (lf 139652339056645) (lf 12550758539) (lf 12550758539)) (node (lf 8486466154191170060422) (lf 8412643144694621651008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 1130517868967493702) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 9060122629) (lf 3825410069) (lf 3825410069)) (node (lf 132504104607917) (lf 8043645194133278556190) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523106831) (lf 1022399588180606988) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225344864161882050265136) (lf 6493974567954688507918) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 34636831121423) (lf 14362386484) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576115739) (lf 1080981569856733228) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976533143) (lf 846759199962005526) (lf 122609976533143) (lf 122609976533143)) (node (lf 761917) (lf 8117360108436166410262) (lf 761917) (lf 761917)))) (node (node (node (lf 1646725) (lf 3244337) (lf 990888681219489840) (lf 1646725)) (node (lf 1026915284114751620) (lf 1144019867529101376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691421873) (lf 9371972910223507357750) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206628) (lf 124806381633584) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 11879587985) (lf 3391845) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1144034161180262490) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 8855473088855513284672) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 7231763265011608305676) (lf 1958115) (lf 1958115))) (node (node (lf 10404224882845061103626) (lf 927828393717252126) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538661834773) (lf 981902377114877982) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609573945487) (lf 1130517865075179532) (lf 122609573945487) (lf 122609573945487)) (node (lf 811091) (lf 7674701296663068655630) (lf 811091) (lf 811091))) (node (node (lf 88521357582479) (lf 864791192939266102) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 117660226895924) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765561280206010400794) (lf 846761398985261082) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 925761) (lf 8191345243114743496726) (lf 925761) (lf 925761))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 6936768493214165762080) (lf 1597575)) (node (lf 1318945) (lf 864793391962521658) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 1144026463994478644) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909873183) (lf 1130511269347491872) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11476885643) (lf 3473723) (lf 999902477678215228) (lf 11476885643)) (node (lf 3288670245) (lf 1144026463994478599) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 8412643141396086767674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 138001326473276) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3556974613) (lf 3285391) (lf 3556974613) (lf 3556974613)) (node (lf 12819193999) (lf 6862963501421172195358) (lf 12819193999) (lf 12819193999)) (node (lf 8043708269824413548682) (lf 8412697195586731589710) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177957) (lf 7231952416195958210572) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832328853) (lf 918828890909671468) (lf 14832328853) (lf 14832328853)) (node (lf 105015777091735) (lf 8412535047308448284716) (lf 105015777091735) (lf 105015777091735)) (node (lf 16174948559) (lf 1022399588717477908) (lf 16174948559) (lf 16174948559)) (node (lf 2007269) (lf 7231952420594004721684) (lf 2007269) (lf 2007269)))) (node (node (node (lf 122887) (lf 3293463) (lf 8117450185926272122912) (lf 122887)) (node (lf 1319065) (lf 1080966174210916410) (lf 1319065) (lf 1319065)) (node (lf 12819325111) (lf 8043618185729653817398) (lf 12819325111) (lf 12819325111)) (node (lf 122610245099679) (lf 1022418281489170468) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9961593089371192508422) (lf 3457359) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400875) (lf 119861129461765) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8855473085556978401338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 1130525565012131902) (lf 16175145191) (lf 16175145191))) (node (node (lf 118209782210711) (lf 3441021) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494649641645356941328) (lf 8855256897381701435422) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510062301381) (lf 8486529214475047567450) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974511) (lf 6936651389728249266190) (lf 1974511) (lf 1974511))) (node (node (lf 990895282853200020) (lf 1144008871808172039) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11511056563710617518104) (lf 7600977387255553949740) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 981902380672499858) (lf 1130517865612050452) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443580601) (lf 7010456384819777716246) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 598033) (lf 3309861) (lf 855774095059959844) (lf 598033)) (node (lf 55528894275619) (lf 1026926274868150277) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 8855355989767643299894) (lf 35738356162593) (lf 35738356162593)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875))) (node (node (lf 3288473613) (lf 3293529) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 1026940568519524357) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 981902379396579392) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 124808529117264) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 126452897726469) (lf 5973155865) (lf 5973155865)) (node (lf 8855301943827363070096) (lf 9371810767442782191646) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856721) (lf 7674566188674247294990) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636696870935) (lf 125351036878853) (lf 34636696870935) (lf 34636696870935)) (node (lf 11584834534455804051482) (lf 9371927868729675431980) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 999917328870719638) (lf 1022425977131155478) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523604031) (lf 7305757412386998288406) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384601) (lf 3391797) (lf 990893079266000952) (lf 1384601)) (node (lf 10846928731713944436742) (lf 117661435002885) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115557171361) (lf 7527136375461634375738) (lf 106115557171361) (lf 106115557171361)) (node (lf 134705812644005) (lf 1022439173015715888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 1080989262411497477) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747652) (lf 8486430127586663841868) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859787) (lf 7674512144379207122956) (lf 1859787) (lf 1859787))) (node (node (lf 14698143899) (lf 981871589245796382) (lf 14698143899) (lf 14698143899)) (node (lf 11363464596172608782372) (lf 8855419026968287068190) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8781650092566125297862) (lf 1044959917515800588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 8560280120191559106574) (lf 2023669) (lf 2023669))) (node (node (lf 87421577519247) (lf 927841587722567734) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575931) (lf 1080966172666970164) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675210) (lf 1022431474957811738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 7231844337501482516506) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8191201130125690634266) (lf 548869)) (node (lf 122608365592731) (lf 1026920779524898870) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362575925) (lf 981890277923356724) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1022407286104293408) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3359031) (lf 8191210156016643063868) (lf 1006739467)) (node (lf 127005875314855) (lf 981896878013235276) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305118368) (lf 8486367067296275890234) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9003056068993060733092) (lf 1130507972691607612) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403094675) (lf 3178857) (lf 10403094675) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 1080990361923141637) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107521091) (lf 1080981572004216908) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 7231844329804901122060) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698373275) (lf 1080950781048127518) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930791) (lf 8855473070163815612446) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092016033906830) (lf 1022413881966198798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 8117243013746342936596) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3260687) (lf 7231952427191074488352) (lf 1597587)) (node (lf 1297071879269629968) (lf 117660226895877) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823216705591) (lf 139652339056692) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 124805307891744) (lf 14967070927) (lf 14967070927))) (node (node (lf 9887797105876965343236) (lf 3162439) (lf 8117459212916736180292) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 981897977390645326) (lf 7046897705) (lf 7046897705)) (node (lf 6778593349) (lf 1026938375267713082) (lf 6778593349) (lf 6778593349)) (node (lf 9076870067985174806694) (lf 1130525564877914172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3424627) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1071953479747289230) (lf 8855211861385427648542) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 51132458639373) (lf 9371981930616901648462) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906480301) (lf 846753701665669132) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684894357) (lf 981879285692973100) (lf 12684894357) (lf 12684894357)) (node (lf 135801968320663) (lf 8412553061706957799468) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432081) (lf 1022408384810631188) (lf 14027432081) (lf 14027432081)) (node (lf 2089207) (lf 846758099712180244) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1237127) (lf 3211553) (lf 8560280130087163756576) (lf 1237127)) (node (lf 1335331) (lf 918839882200645637) (lf 1335331) (lf 1335331)) (node (lf 140200551866527) (lf 7600923349557583544374) (lf 140200551866527) (lf 140200551866527)) (node (lf 14967087313) (lf 1022424878559035428) (lf 14967087313) (lf 14967087313))) (node (node (lf 10671480971) (lf 3260753) (lf 10671480971) (lf 10671480971)) (node (lf 11611234467) (lf 125358687969380) (lf 11611234467) (lf 11611234467)) (node (lf 127008023060679) (lf 8043699256020504772672) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 1130517868833275972) (lf 16175145189) (lf 16175145189))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16174686377) (lf 8412553054010376405022) (lf 16174686377) (lf 16174686377)) (node (lf 8117504253868195217548) (lf 9371981942711529554020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2089199) (lf 8191029986742780477454) (lf 2089199) (lf 2089199))) (node (node (lf 18144022454295) (lf 102263641554996) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416639129) (lf 8855355984270085161004) (lf 12416639129) (lf 12416639129)) (node (lf 5973254165) (lf 1044959918052671508) (lf 5973254165) (lf 5973254165)) (node (lf 16510681272) (lf 7231844335302459260950) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1187975) (lf 3309863) (lf 8117360117232259432486) (lf 1187975)) (node (lf 88255274378863047984037892) (lf 1035933474257108999) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575921) (lf 1035945574254034998) (lf 4362575921) (lf 4362575921)) (node (lf 1859779) (lf 846773493613166640) (lf 1859779) (lf 1859779))) (node (node (lf 9731956877) (lf 3473755) (lf 9731956877) (lf 9731956877)) (node (lf 90673421184014633310388236) (lf 1035947770123173978) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286981) (lf 8412697187890150195264) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 124809334456408) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 819742002525945886) (lf 12416393365) (lf 12416393365)) (node (lf 12550856883) (lf 8855355976573503766558) (lf 12550856883) (lf 12550856883)) (node (lf 114912858300615) (lf 1022420478901846028) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587504) (lf 6936723447322287325198) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 34636696838159) (lf 131950321729588) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399648939) (lf 927841584031383604) (lf 103916399648939) (lf 103916399648939)) (node (lf 189121973256216) (lf 1022438071759241238) (lf 189121973256216) (lf 189121973256216)) (node (lf 1148555360443678910) (lf 8560136009401529499670) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 8560280126788628873242) (lf 1138821)) (node (lf 122608365592719) (lf 1080963973643681799) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953559227) (lf 1144019866924613684) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 1022413883174158368) (lf 761933) (lf 761933))) (node (node (lf 2885902347) (lf 3227961) (lf 8191237177614407335996) (lf 2885902347)) (node (lf 15503646887) (lf 1035940071326973957) (lf 15503646887) (lf 15503646887)) (node (lf 4765294659) (lf 963882482926190650) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127207) (lf 891816086956720188) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 11879669903) (lf 1144040757645852679) (lf 11879669903) (lf 11879669903)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 7010501415318493364236) (lf 7584194637) (lf 7584194637))) (node (node (lf 8043618172539877081226) (lf 1144001175831429150) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307581975) (lf 864785690750517292) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396576851988690042896) (lf 1022424877082640398) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056419) (lf 7674566191972782178324) (lf 2056419) (lf 2056419)))) (node (node (node (lf 172037) (lf 3277077) (lf 7010609512704666730528) (lf 172037)) (node (lf 10805829777) (lf 1026922976333217797) (lf 10805829777) (lf 10805829777)) (node (lf 12953575611) (lf 1144039658134208564) (lf 12953575611) (lf 12953575611)) (node (lf 17114587351) (lf 1130524463487221792) (lf 17114587351) (lf 17114587351))) (node (node (lf 11610988683) (lf 3342663) (lf 1044942872669519940) (lf 11610988683)) (node (lf 15637749927) (lf 1035941170838618117) (lf 15637749927) (lf 15637749927)) (node (lf 918844288368394372) (lf 8412697184591615311930) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 1022424880303865918) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 918821190502875166) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1144034166481862746) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 8117450174931155845132) (lf 7584211023) (lf 7584211023))) (node (node (lf 14832607393) (lf 1026915282100977708) (lf 14832607393) (lf 14832607393)) (node (lf 9076626847213796245654) (lf 7527136367765052981292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 1022420479438716948) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 8117450179329202356244) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3326241) (lf 8191147092427720228900) (lf 598023)) (node (lf 11208532131) (lf 927847085280706624) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751548574) (lf 8486367065097252634678) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14899970256) (lf 1022438072698765348) (lf 14899970256) (lf 14899970256))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1532075) (lf 131955757547525) (lf 1532075) (lf 1532075)) (node (lf 127008023109831) (lf 9371864829330008408128) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 1130524465903140932) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410071) (lf 3506559) (lf 3825410071) (lf 3825410071)) (node (lf 106114751766697) (lf 7527136360068471586846) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898083468) (lf 1022395190134030348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 7231817309306648477710) (lf 7584161873) (lf 7584161873))) (node (node (lf 18144022421519) (lf 112155286732805) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 1531274456746983444) (lf 1022407285433204758) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 2056379) (lf 8191075027137100775446) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187973) (lf 3457325) (lf 8117396151526836600880) (lf 1187973)) (node (lf 774711505958748292) (lf 1080969472745799744) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362543137) (lf 9371927874227233570870) (lf 4362543137) (lf 4362543137)) (node (lf 59930430971941) (lf 1022424879364341808) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10805715085) (lf 3318163) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 1080983766396960858) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 8486529200181396406336) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1022439175968505948) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 918821194328277022) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 8412643126002923978782) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967751) (lf 1022425976460066828) (lf 131405666967751) (lf 131405666967751)) (node (lf 974947) (lf 7010609502809062080526) (lf 974947) (lf 974947))) (node (node (lf 88521357615255) (lf 139646432870407) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029098) (lf 864793387331960884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765570287955625001034) (lf 1130491477735243802) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1040497) (lf 8117450180428713984022) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 7231871362397781671968) (lf 1138823)) (node (lf 8191210140627843104910) (lf 1144014369366392839) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 1026932871938015284) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1130506871300915232) (lf 1810637) (lf 1810637))) (node (node (lf 13624254603) (lf 3359035) (lf 8117504244514963456060) (lf 13624254603)) (node (lf 3288670247) (lf 1080976069681348684) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 8855355991966666555450) (lf 13624729795) (lf 13624729795)) (node (lf 108202919607636519910162470) (lf 1130517868296405052) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 7748434236364146507923) (lf 3441003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243151) (lf 1144046255204073479) (lf 12819243151) (lf 12819243151)) (node (lf 13893197963) (lf 981902380336103502) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 747674509863337996) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832378011) (lf 837764097616855084) (lf 14832378011) (lf 14832378011)) (node (lf 101717107957927) (lf 1080958476085526572) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448525) (lf 124804099932174) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 8117306064141126238228) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1220741) (lf 3211543) (lf 8117423164328507850784) (lf 1220741)) (node (lf 106113677910161) (lf 1035930177937129530) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 7527109351664846848054) (lf 12953575583) (lf 12953575583)) (node (lf 17114587295) (lf 1022408385884373028) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3490125) (lf 999920069864292440) (lf 1171471)) (node (lf 12416589993) (lf 1144027563506122757) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878649892996) (lf 8486529196882861523002) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282160193960214593576) (lf 124807321157694) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 11216124835161333661736) (lf 7084369466302363254814) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114912724082885) (lf 1080990368768327782) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 5682272792713718054926) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832607373) (lf 1080958477495304236) (lf 14832607373) (lf 14832607373)) (node (lf 35737953558581) (lf 8412580083304722071596) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134419) (lf 1022424877485293588) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8560280123490093989908) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598021) (lf 3195173) (lf 7674692301558441803812) (lf 598021)) (node (lf 12013887651) (lf 981890277923356677) (lf 12013887651) (lf 12013887651)) (node (lf 35738356228145) (lf 963882482657755190) (lf 35738356228145) (lf 35738356228145)) (node (lf 14899871904) (lf 1022420480646676518) (lf 14899871904) (lf 14899871904))) (node (node (lf 3288473615) (lf 3211609) (lf 3288473615) (lf 3288473615)) (node (lf 1417261) (lf 139652339114110) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 8486430120989594075200) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893027) (lf 124807858028614) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 105562176487429) (lf 5972893717) (lf 5972893717)) (node (lf 132503030833297) (lf 8412580075608140677150) (lf 132503030833297) (lf 132503030833297)) (node (lf 61029271347279) (lf 1022401787203895308) (lf 61029271347279) (lf 61029271347279)) (node (lf 132507192074449) (lf 6936696425724523053070) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52229017165839) (lf 14362402868) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638576050203) (lf 1144031964640034860) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 1022420479572934678) (lf 135804653068439) (lf 135804653068439)) (node (lf 208914457788476) (lf 6936804516513626652694) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1253521) (lf 3260721) (lf 8560280138883256778800) (lf 1253521)) (node (lf 1026915284316102788) (lf 927853678659469317) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691421857) (lf 8855473083357955145782) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134568224772871192612) (lf 138000521166896) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 14027071633) (lf 3424613) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577765) (lf 1035953265466703877) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 9371981922920320254016) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 639588118806249484) (lf 2056431) (lf 2056431))) (node (node (lf 10671579283) (lf 117658348462110) (lf 10671579283) (lf 10671579283)) (node (lf 29140480991253) (lf 1026938373388664862) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 124803965714444) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 8117423154432903200782) (lf 811059) (lf 811059))) (node (node (lf 105014166282391) (lf 918834384642424837) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227823600260169882) (lf 981886979388424244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765570287405265141786) (lf 1022420479841370138) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 211114689167424) (lf 8560280124589605617686) (lf 211114689167424) (lf 211114689167424))))) (node (node (node (node (lf 1204363) (lf 3326221) (lf 7674638256163890004000) (lf 1204363)) (node (lf 35736342749201) (lf 864793392096739386) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356211743) (lf 1080977167783411764) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451359) (lf 1022425977802244128) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13624369291) (lf 3506491) (lf 8191345264005464424508) (lf 13624369291)) (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 8486430117691059191866) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 990895278759051324) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819161231) (lf 7084324430306089467934) (lf 12819161231) (lf 12819161231)) (node (lf 1679437) (lf 8486484171881704013902) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 828739303156154380) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684845197) (lf 927836086473162757) (lf 12684845197) (lf 12684845197)) (node (lf 101717107859607) (lf 8855256905078282829868) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448465) (lf 1022401787740766228) (lf 14027448465) (lf 14027448465)) (node (lf 2023543) (lf 828743701202665492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3326231) (lf 8191246169420499304480) (lf 188423)) (node (lf 1319057) (lf 1144016568389681157) (lf 1319057) (lf 1319057)) (node (lf 105015911309471) (lf 8486340043499488362550) (lf 105015911309471) (lf 105015911309471)) (node (lf 122609976598687) (lf 846766896543399972) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9961593097067841052678) (lf 3490127) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3020251171) (lf 119861129814106) (lf 3020251171) (lf 3020251171)) (node (lf 12027736542807803314182) (lf 9371981919621785370682) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404873) (lf 1044959920871243838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460909) (lf 9371765731446508404766) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323589) (lf 8855464095949909688410) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 7010438366023221690382) (lf 17114718439) (lf 17114718439))) (node (node (lf 990895282853200012) (lf 1144008872412823596) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115288719529) (lf 963882481986666540) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973368853) (lf 124804502585364) (lf 5973368853) (lf 5973368853)) (node (lf 16510779624) (lf 7231817313704694988822) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 335897) (lf 3162407) (lf 8117423166527531106340) (lf 335897)) (node (lf 55528357437477) (lf 1026926277083037760) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592305) (lf 9371864823832450269238) (lf 4362592305) (lf 4362592305)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075))) (node (node (lf 5435957261) (lf 3342681) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350157) (lf 1026940570734198874) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 1026938375670366272) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 138002668650576) (lf 909387) (lf 909387))) (node (node (lf 10268893333) (lf 131950455947269) (lf 10268893333) (lf 10268893333)) (node (lf 1466419) (lf 7600977379558972555294) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1022408384273760268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856689) (lf 720654011610693646) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52228882915351) (lf 125353251864628) (lf 52228882915351) (lf 52228882915351)) (node (lf 11584834534455803985946) (lf 8855464070661142249516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1108007568553951382) (lf 1022431474689376278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884494345342271550) (lf 7674692293861860409366) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1646745) (lf 3424565) (lf 7231979464182001549372) (lf 1646745)) (node (lf 10847144904496058220550) (lf 117661435469900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115557105825) (lf 7600923351756606799930) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 846777891659677752) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1543675923) (lf 3359079) (lf 1543675923) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 1080989263820882020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 6936651388628737638412) (lf 1859755) (lf 1859755))) (node (node (lf 12550627475) (lf 1026907583170199557) (lf 12550627475) (lf 12550627475)) (node (lf 11363464596172608782356) (lf 9371927861033094037534) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191291231262545068174) (lf 1022399588314824718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056437) (lf 5682272796012252938260) (lf 2056437) (lf 2056437))) (node (node (lf 105014032031895) (lf 117659959091254) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064504365) (lf 1144016568389681204) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 124804905238554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 8117288053041151606810) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 8117423161029972967450) (lf 155659)) (node (lf 105014031999119) (lf 1035927978779656246) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 1026926274868150324) (lf 4362575917) (lf 4362575917)) (node (lf 6241869901) (lf 1130493677161185312) (lf 6241869901) (lf 6241869901))) (node (node (lf 1812045835) (lf 3408183) (lf 7674728343549600366652) (lf 1812045835)) (node (lf 12282290339) (lf 1026932871938015237) (lf 12282290339) (lf 12282290339)) (node (lf 869299194305052832) (lf 8855301948771138011194) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003074083391570215076) (lf 882808887701962812) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 1080990363332509798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521035) (lf 1144031966787518540) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 720652912099065868) (lf 1941613) (lf 1941613))) (node (node (lf 102815008776339) (lf 1144001175226662917) (lf 102815008776339) (lf 102815008776339)) (node (lf 65425170178103) (lf 9371981904228622581790) (lf 65425170178103) (lf 65425170178103)) (node (lf 1712209) (lf 846754801915494414) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 5903651739295679725588) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 3326223) (lf 828750298272432160) (lf 1597603)) (node (lf 10625612834976808763408) (lf 117660227510330) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216705567) (lf 1080983764853276724) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114587355) (lf 137999447425056) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 936856480538820676) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 981897977524863054) (lf 11342766245) (lf 11342766245)) (node (lf 6778626117) (lf 1035945574522470458) (lf 6778626117) (lf 6778626117)) (node (lf 1908841) (lf 1044938474623098940) (lf 1908841) (lf 1908841))) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1071961176731369614) (lf 9371720695450234617886) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 59929625468941) (lf 9372026966613175435342) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994217999302828) (lf 8117414146134136815628) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14832378005) (lf 981879285827190828) (lf 14832378005) (lf 14832378005)) (node (lf 7010591510958326464662) (lf 8486340038001930223660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 1022413882368851988) (lf 16174948553) (lf 16174948553)) (node (lf 2023655) (lf 8117414150532183326740) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1368199) (lf 3244321) (lf 6936723459416915230756) (lf 1368199)) (node (lf 2617548835) (lf 918839886025949248) (lf 2617548835) (lf 2617548835)) (node (lf 12819292319) (lf 963875885587890230) (lf 12819292319) (lf 12819292319)) (node (lf 14967087265) (lf 1130511269615927332) (lf 14967087265) (lf 14967087265))) (node (node (lf 113810124955787) (lf 3342673) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550774955) (lf 126458199326725) (lf 12550774955) (lf 12550774955)) (node (lf 118211393151171) (lf 8412634137495366893632) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388489) (lf 124807723810884) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 12953460881) (lf 8486340030305348829214) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 9372026978707803340900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958095) (lf 5903651735997144842254) (lf 1958095) (lf 1958095))) (node (node (lf 18144022454287) (lf 105557411659781) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526441) (lf 9371864818334892130348) (lf 12953526441) (lf 12953526441)) (node (lf 6241689621) (lf 1022401787874983958) (lf 6241689621) (lf 6241689621)) (node (lf 16376463544) (lf 7674566193072293806102) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1253511) (lf 3326247) (lf 846767995316830246) (lf 1253511)) (node (lf 88255274414891845003001860) (lf 1035933476472012864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575905) (lf 1080981570527821878) (lf 4362575905) (lf 4362575905)) (node (lf 1859747) (lf 1022420481317765168) (lf 1859747) (lf 1859747))) (node (node (lf 10805715087) (lf 3490139) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238059478307651596) (lf 1080983764853276677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 8486484164185122619456) (lf 7047028805) (lf 7047028805)) (node (lf 13355938164704931299370) (lf 124809468690520) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12416458905) (lf 837756401035460638) (lf 12416458905) (lf 12416458905)) (node (lf 12282388643) (lf 9371864810638310735902) (lf 12282388643) (lf 12282388643)) (node (lf 122609573945547) (lf 1022421578413490188) (lf 122609573945547) (lf 122609573945547)) (node (lf 1085498367919390896) (lf 7674638246268285353998) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52228882882575) (lf 131950455947316) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399583387) (lf 981884780365135924) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 1148555360443547838) (lf 7674701301061115166742) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 6936714450018637217824) (lf 1204357)) (node (lf 7010483411371519295630) (lf 1080963975187660854) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 927853678659469364) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1130500274231050272) (lf 14832853197) (lf 14832853197))) (node (node (lf 9597722763) (lf 3277113) (lf 8560172059089269456956) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1035940073407561804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13356277955) (lf 8043699252721969889338) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1130512370738184252) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 12819243175) (lf 1144040758250029158) (lf 12819243175) (lf 12819243175)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 8117306059743079727116) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805797013) (lf 94566925893676) (lf 10805797013) (lf 10805797013)) (node (lf 65425170161703) (lf 927836086473228332) (lf 65425170161703) (lf 65425170161703)) (node (lf 12396716465226540220432) (lf 1130511268139532302) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056403) (lf 720657310145576980) (lf 2056403) (lf 2056403)))) (node (node (node (lf 303109) (lf 3293461) (lf 8117414157129253093408) (lf 303109)) (node (lf 12953329823) (lf 1026922978548154426) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 1144040757645852724) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967038111) (lf 1022439171941974048) (lf 14967038111) (lf 14967038111))) (node (node (lf 11611021453) (lf 3375437) (lf 8191345268403510935620) (lf 11611021453)) (node (lf 11879653541) (lf 1080977167783411717) (lf 11879653541) (lf 11879653541)) (node (lf 8412634141899923931268) (lf 8486484160886587736122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 1130512370872401982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 1080950779504132126) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827939109294114947084) (lf 1035953272982913124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 5534689832924518449166) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684796045) (lf 1035922479140667397) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 7600923344060025405484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745555) (lf 1130506870495608852) (lf 745555) (lf 745555)) (node (lf 17114783959) (lf 8191237155624174780436) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 139269) (lf 3359011) (lf 8560081973902582349860) (lf 139269)) (node (lf 11476967587) (lf 117660629598213) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 122060556337312) (lf 1044959919126413348) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 1400971) (lf 131955757719664) (lf 1400971) (lf 1400971)) (node (lf 7896134315035445444742) (lf 963883582840488000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145129) (lf 1022439174357893188) (lf 16175145129) (lf 16175145129))) (node (node (lf 5972893719) (lf 3539327) (lf 5972893719) (lf 5972893719)) (node (lf 132503030833321) (lf 7600923336363444011038) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695823) (lf 1130481581190922252) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 8117261024846317568014) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636831121431) (lf 112159112134708) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638710399003) (lf 981902378054402092) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631447) (lf 1022408384944848918) (lf 122609976631447) (lf 122609976631447)) (node (lf 893021) (lf 6936714444521079078934) (lf 893021) (lf 893021)))) (node (node (node (lf 1253509) (lf 3522861) (lf 8191183127821809025072) (lf 1253509)) (node (lf 8412490009117514285188) (lf 1144019866924613637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362477601) (lf 8486529194683838267446) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 1130511270421233712) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (node (lf 103915460059277) (lf 1144034160575987717) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 8855464081656258527296) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 5534662810227242549260) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707987) (lf 918821194462494750) (lf 50031738707987) (lf 50031738707987)) (node (lf 837769598262853778) (lf 8855364983772758523934) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858267791) (lf 1130512367516958732) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 8117414147233648443406) (lf 974931) (lf 974931))) (node (node (lf 88521357615247) (lf 139647037456436) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 918836583665713204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765570287955625000986) (lf 1022413882771505178) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1040449) (lf 8117459187627968741398) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 747685504979615776) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1144014369970962486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356244535) (lf 1035940071326974004) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 1130507970812559392) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3391803) (lf 8560226102284798001212) (lf 10403045515)) (node (lf 3825541159) (lf 1144026463994478597) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 9371864826031473524794) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 103360737509436) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (node (lf 16040583345) (lf 1144046255808168048) (lf 16040583345) (lf 16040583345)) (node (lf 14698504387) (lf 1080981572138434638) (lf 14698504387) (lf 14698504387)) (node (lf 893005) (lf 8117315066942334484492) (lf 893005) (lf 893005))) (node (node (lf 10403094669) (lf 864785695381127212) (lf 10403094669) (lf 10403094669)) (node (lf 101717107957911) (lf 1144008871808237612) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 137998239465486) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 6936723450620822208532) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1351813) (lf 3227927) (lf 8191210140623480274976) (lf 1351813)) (node (lf 10805829777) (lf 1080966172666970117) (lf 10805829777) (lf 10805829777)) (node (lf 17114341567) (lf 7600896327959819272246) (lf 17114341567) (lf 17114341567)) (node (lf 122610245099727) (lf 1022413883442593828) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9961376916589078724614) (lf 3408207) (lf 1044956066809086040) (lf 9961376916589078724614)) (node (lf 15637815465) (lf 1144027563976278094) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 8855464078357723643962) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 138001460691006) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914660876304) (lf 7527091324072197799966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912724082829) (lf 1144040763551629414) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 5903633721598635327502) (lf 17114734831) (lf 17114734831))) (node (node (lf 846764701211852940) (lf 1144008871808172037) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94298575369917379513745432) (lf 8855301941074556616748) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569923) (lf 1130511268542185492) (lf 14698569923) (lf 14698569923)) (node (lf 16577650871) (lf 5903651740395191353366) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 204817) (lf 3227941) (lf 8117414159328276348964) (lf 204817)) (node (lf 8338730055520019054755) (lf 981890280809250880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228129) (lf 8412634131997808754742) (lf 35738356228129) (lf 35738356228129)) (node (lf 14765654176) (lf 1130506871703568422) (lf 14765654176) (lf 14765654176))) (node (node (lf 5435957263) (lf 3227993) (lf 5435957263) (lf 5435957263)) (node (lf 24741897609229) (lf 139652339056647) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 8855365002464456196160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 138001997561926) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 112159246352389) (lf 3825475609) (lf 3825475609)) (node (lf 132504104607913) (lf 8486367051903113101342) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232238784527) (lf 1022405085738827788) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507192074417) (lf 7010483402019495477262) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52231030448159) (lf 119852807651333) (lf 52231030448159) (lf 52231030448159)) (node (lf 32439015923739) (lf 8412697176895033917484) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 1130506870629826582) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 7010609507207108591638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384593) (lf 3309873) (lf 882806687940509752) (lf 1384593)) (node (lf 1368103) (lf 927853682350473292) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 9371981917422762115126) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 1022438073504071728) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (node (lf 103915728511117) (lf 1035953267547095140) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 9372026958916594040896) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 8117206980551277395980) (lf 1958091) (lf 1958091))) (node (node (lf 10671579275) (lf 117658348478494) (lf 10671579275) (lf 10671579275)) (node (lf 31339638464533) (lf 1080981568917209118) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439694991) (lf 1022438071088152588) (lf 122609439694991) (lf 122609439694991)) (node (lf 679987) (lf 8191210130727875624974) (lf 679987) (lf 679987))) (node (node (lf 122606352326807) (lf 918834388467810358) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 1026922976333217844) (lf 1548349) (lf 1548349)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 6936696432321592819738) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 8117360113933724549152) (lf 1335435)) (node (lf 10625612834976808763408) (lf 918836583665713157) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956087) (lf 1144027563506122804) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364353055) (lf 1130512368859136032) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 8560280145480326545468) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 117661569236997) (lf 7046766629) (lf 7046766629)) (node (lf 5167947843) (lf 8855364999165921312826) (lf 5167947843) (lf 5167947843)) (node (lf 9076870068535266394310) (lf 1022438074309378108) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268876947) (lf 3482023) (lf 10268876947) (lf 10268876947)) (node (lf 16040583311) (lf 7527046288075924013086) (lf 16040583311) (lf 16040583311)) (node (lf 51132458688525) (lf 8855419053356566134862) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 8117396131735627300876) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832328845) (lf 927836090164428844) (lf 14832328845) (lf 14832328845)) (node (lf 135802102669463) (lf 9371765739143089799212) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178595473) (lf 1022405086275698708) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800679) (lf 8117396136133673811988) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 319495) (lf 3162395) (lf 8191291205416773091360) (lf 319495)) (node (lf 1581217) (lf 1144016568860000314) (lf 1581217) (lf 1581217)) (node (lf 140200551866551) (lf 8855274924974350483510) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579551) (lf 1022420480512458788) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9731956875) (lf 3178833) (lf 9731956875) (lf 9731956875)) (node (lf 3959791659) (lf 119861129830490) (lf 3959791659) (lf 3959791659)) (node (lf 12027736546106405347334) (lf 9372026955618059157562) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132506789404841) (lf 1022425980218163268) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686289) (lf 7084387480700872769566) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 9371972930014716657754) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 7231799294908138962958) (lf 16040911055) (lf 16040911055))) (node (node (lf 990895282450497676) (lf 100064484048948) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115288719513) (lf 8043699245025388494892) (lf 106115288719513) (lf 106115288719513)) (node (lf 5570600981) (lf 137998642118676) (lf 5570600981) (lf 5570600981)) (node (lf 135256306679992) (lf 8117261029244364079126) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 598057) (lf 3211559) (lf 8117450188125295378468) (lf 598057)) (node (lf 55528894308389) (lf 1026926277217255488) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592289) (lf 8412643139197063512118) (lf 4362592289) (lf 4362592289)) (node (lf 811043) (lf 124805710544934) (lf 811043) (lf 811043))) (node (node (lf 3288604689) (lf 3359067) (lf 3288604689) (lf 3288604689)) (node (lf 33538124849165) (lf 1026940570868416602) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286983) (lf 1035945574925123648) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1022438075651555408) (lf 909355) (lf 909355))) (node (node (lf 10805780631) (lf 139647037456389) (lf 10805780631) (lf 10805780631)) (node (lf 3691421747) (lf 963882481047142430) (lf 3691421747) (lf 3691421747)) (node (lf 100949364581849158054887438) (lf 1022413881831981068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 8117288046444081840142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 34636696870927) (lf 125353386082356) (lf 34636696870927) (lf 34636696870927)) (node (lf 11584825526706189451290) (lf 9371972904725949218860) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1108003719927611542) (lf 1130517865746268182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310257855) (lf 846759199223808022) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1646761) (lf 3473717) (lf 7674701321951836094524) (lf 1646761)) (node (lf 88859811120682653817520134) (lf 117661435486284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115288670369) (lf 963875885856325690) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705543946405) (lf 1022424879901212728) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 1144039658134208517) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 9371873843126332932172) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 7231799293808627335180) (lf 2056395) (lf 2056395))) (node (node (lf 14698111123) (lf 1026907585519583262) (lf 14698111123) (lf 14698111123)) (node (lf 11363446580124630417428) (lf 8486529181489698734110) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8781587041621250719886) (lf 1022401787338113038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 5903633724897170210836) (lf 2007267) (lf 2007267))) (node (node (lf 122606218076311) (lf 981884780365135877) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094124085) (lf 918839882200645684) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 990876587061379098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 8191075029336124031002) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p30945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc42b8d611c2d215e06f846f06760cde43b822911da212a19ad1d523ba0ae435d805d00ce051c1e483c50f9a104c1a08df102ce47b416a816500de1d246d991d303860cd43e587c90e021bd4705832508de08340658ce519e2398c30c8cd2866b0a3c89b831d048a0cd44398877125a23b442b884b066e381c23782269c0f3684703802d04c90cde06a80df1b050cd619a833708de03546c14db38e021bd41918e171b660a3c89b80df005a09147218337222209926f8c7cd0792104c1e2816102ca059c033806f23aa1f243c787850e021bd48f68e511cd609dc6b0d1d3064a08342ee8d330fde337202ed1dd0d761b3415c91d50e021bd43e6805900ba479c3b391e900de019c0b383c9078a104c16a91ed1cf209dc14982951c7239ac70782f923a635840e18325044208044228df11266205c8954e7985721b3435d91e902ca059c1fb8e51053639e42378e07226e382a73cc3c90d761a9c1d987c90f9a320c6788ced221e196c397879f06c20dec34991bb10fd39463808da91cea394489b8301036a170c73c51eda3d6117422f8e0ea3d71f243e68c8319e2109462551e98f92478423887c923c216a41e0910b8e021bd48858322a3c347a43f78a5d0b5247828f4c5a923ad479e3e6847923cb0d0420951e394ba0d2c8f0d1d701021fbc52f51df901a24b446151dd8f0a1df43de51db80860caa8ecc92d10ad475e5808b03010147563c687850dea1f343be86c50eca1efc341847905e2104a8e9c7c90e021bd43e6844d07860f141cc841306821d9c3b283250d9a03ac04051d18f0a1df43e051cf8b5202028e6c3490911472e38c8bb486af0d641ab8080a3930afc20083dca38f0d048e2c73b064d470e0bc90d3881e434a8e0c36d06d6143a8bac7c90e8a45d286dc36302da436c2f791bf913e228c474519da33a1f9245ec8ef117946f6451889ea377247c48144398c6a10e28a4c425229146e61b1842307b146de266869ea36b43a449a51b3882e452287dc41902da46c41ed86e521f546c620c90c6a35f10340c2916aa35b03a406651ab8df61e4c30051a98b2e15fa8d3c5090a85469627b8080a2cb1a9c3b150c18f9a244c1f990c106d60db48b2483f926220fa85fc849101f203c03049138f9a1c0c16882d3217d2236496888c916f244c49c88b6912323b444851a3847e19428d0c7cd08861fa28cfc71d0ec546763c583eca3371cec3b35199922e1b9a8cbc7370fc5465638f851322f9464e39d8322a2c71f343cb836b06da458c30149378f9a18440c285ff0bfa1c0c3cb83f49007200c49b516b8f9a0b348b55191859a1c128c7c0cb0b0146060bc9180a31b1f3416684430e8a0fb43c587eaa3170b1c20780b1060546264a288dea30f133485d51858e72447a8c1c10b028946063e68365087a0fba8bfc7cd0fc517863db813b0761176e2f087890bb545f639c8704a2f714542888028a2f3198c39f84cd0f661a928aec50922b945de3d787e2a2eb110c3f2517388921f928b8c2ad054e1a0a8b7c8df122217b43b986e6900f201c48886e6a2db18bc32a516b885a0fc2861c349090d239e47390c321e9201640288e6a2d302c41825167927223828b2c51922c7145c014450f8a1e142c01450e7a1ce23828b0c6650cce00a28afc93d1167247c459515d8e4a447a8adc5af0c0e17b28acc7210e09455e0bc83f4a2ab032c1668441064d454e3308723223d45463db813b075545168a28942a29f10341f6514d8f2e178a480c92f1201452e37388e5123e245a8a4c36307b122be4a18945115d451e46f9145928a24d28a1c741051d45060818120a27f1d04886513d88aa0eda89dc3bb00c2223c407c91b101d44e624784d0a26f00dc153824d04e144d61cd83caa267054407f811d044620ac898c933108944be2d885fca25b036410f41078212041c3cc512b80b2014c04380a2a1771ed485d512989e215b42d551278f161e5c2ec5125806a05940405123849a09b2890c24d04dd447e3e682c70e09447602382ab0101446e3a2844ca23317e438251178a1a1c1288ac04909e60202889c47905ee0d6a888c87110ab24cc42a5109808e4422886c2a72219443e3628c06a21b011c126828ea217011c1559109851e004404048a59262229287ec7c90f4a43f2883c6510c9a08ec11e91058b4202022f8c5f12207237c880c807126a1f5287fc895113a201c402893511ce17c436b87d4a1fb1d1421b87e4a1f71ddc2f950f9878e0f2404050f7878210c424250f58f4210a43ee50f389f20202878d0f10faa24d4403889512420f643718778a1e31b5436c877907b224944978898a1cb10bc87250d98f96189486c50ef916a1b9c4028918a1db1d1c2c250eb8b621f2c86786030a2e1342874c9451129439e4018946a17b04ec10c507fa17a180a790d07d1e42148483f50e58f9a0b1c20583f0a1ab196438a90d4a1c704ec2ee50e184260c5410850df8cc21a0286ec7cb0a1a180286dc16d07c118de3e585b10c6e436628985faa1af1f2c2d886370a26180a44bc939112d43561308674a1a70b1c1f850d1903e24c445f50cf8a2616c430144398f9210e43f450cd86c60f7a865c36506d60a3a864c5af0c1217b2863c16d07b943164a28942a18720144a650c18c021e5c1f950bf8c0242f62db85b9005142ee3318741051a1a9285cc7b10fd5) (ReplayFast.packedGroup 6 0x1f34604831503860d041138413171a210c6eb8d8b126200f440f80bc9adf1f243e6874908ce117c1a58341010205842098e951d36375c74280e109d200f460483150b22070c6c588c7017a2284413480d925a20340304d4f8b22477c0304ce791ea24bc49d455b91ae156a639c1610101235e2de89990dea1d9c42b87850efa1e3e1ac90f90f81156e42b854f23ba1aec2de89990ab6134401084d50dea1d9c367878f0f0a235c07491ad010204c431785dc91af215c8ee86cf0b7a1bd43b389990ab6153c35d84d1004e1df43c287c90e021f3446b87c118120d2c04083c5051e0caa604c44d06960f1404048d790ae47742de86f50ece26642ad854f0d761354317877d0f0a1b3c32a881793be1f022adc54f00ba47742de89990dea1d9c36788570f961f243c2877d181201043e089df11ae156c26e85530aa2205c7138d831c6203a43218081224a070c10481471b42372c07e85e5024e234c5fbc9311065205e3c2877d0f82156c2a8855309ba277c3a480e1102e03bc0748c72902f1e143be87c10082153c3e587c9010244940a38161078a205c5fb8de31b2e3ba46df8643041a3adc22f8227108624c44198e7897ef02040a38bf6902f1f2c3e487cd0386190c2268de7039e3aea2adc9df0082153c3e587c90f9a3b7471184df02b2156c040912502c20f146dd8ddf0bca234c49888331cf2070c0e781d10c86113475d455b82b2153c33487cb0f92033c07780e91ae6364c01580850ab63b8c32181c3044221144998817014a147425384b51d89235e42b91dd0d9e1bd42de876700ba26643c2877d18121f044ef878f0e92177c0b08081019e03bc0748c731dba388c26f81590bca235c49688470b7a215c8ee86cf0dea1d9c4cc89df1c4608a4110846708be070c74a91d31d6531ce33484dd0aa6365c6c18d4f02b2179446b892d1186164c28e8521096a363a604c5bd1da601748ee89990dea1d9c367866910ae1e3c3c2877d0e921f0476b84e913be387c07081591812177c2f2816111ae020449680ef118635bc2c985210a3a12d47604c099dae215c8ee86cf0dea16f43b389990f0a1df43e089df1c3e056476980e109d2153c3e587c90caa190c0e18bf798e617924efc16713bd266637a87670f921e3c3c28045009226648e884790bbe2fb2491c93912461de25f6cad90fde294a4ccc7c90f9a0d245f6899914861fbc50e499987f610041a0899897db1e3c02280490f0a177c37f80430dea15fc74a8d8b1d1e154c55145bd80ba477442b85a90b792e3641b8ba107fe2e3241bc40108122fb23fac22117ee20da2dec7610d9e16f438086f51d161e143be87c10cd2020489281670fea168c25a47f59b42389c2e28e1a8b7b1e143be87c10ec21aec36786a70cd21f2c3e687490b4612d47289111010244940a38161078a36a43fa85bd19ce32146048c4d0c1216bc4a8c36107fe1094425c7a121e116f63cf87cb0f9a16f42538bff1886331463d835f07fe109430485af21e116f638886590f1e1e143388ec91b6e23c447a85c30b7a25144978ecd124224ec32287790faa17741b98c028feb1f243fa8ccd12a2129c4768e6f109639d606f82289b5311bc73a8e6f0b8a36a2415c9331055444638086f51d15394638086f507923942296c4ff0a59443e5cb910b87fe2eaa755c06101463a96518880a9d43211c1144e8b8086011c1924e7981fa049a734c339077622344394e63a262205a728ce5121f1222649788889ca344747284e57925e24943bc487b927221ea703c92d11ad37c64218daf9262207a639c22111ae2fde496884694cf185c32a4a319266205a4efc0f301010cd620083ff131d017642b878d0f0a1bd43e6877d00ba31cc19a86c50eca1d8c34087bf0d060ad407b80390102447400c80490d4228c45fb8a1d14ce277c4e5c3ff13952fde37a878d0f0a1a8402487c90f9a2fdc4ef87ef161d2fde20283fb138928c615a835304d9277e7558e570d1e3a3a19ac8570dea474419a82b50d9e1d9242bc7850efa1b343de433598e6215c4ef83490669277e42b91d118e6017438086f50f9a1d9c3b286bb1b5e277c07883031462381c5fb4a3187fe37c24efc9df14ba297c04049df93be43e451783ff13b9277e51883ff13bd36be3e487010dea47841e085a9221236bc728c043064936be74d90f9224a00e46d785c51d15215e63986f510ae1d9c22787c923c138e607a808090af31cc3e488569be3277c4ee8c07080202041ab8b93015e0c0a639d1dd0d8a31ca6b0c40507f62fda639c05d0f921bd43e68df10ece1d8c8e88167078a195432b86170c0a0d046b087ef197230b45ef8c7307fe0d8415f8719082e383e1ec8e0ba36a1f526b0c3c507921aec3e487cd221e33c46418ced23d6472c1ff872f0f3e3582703c409174937c63e687c91be232e43c2877d0f7a1f043b08167079230b467883ff1cd211bc70a4df18f961f343f791d10792301c6728c830b46166c1ff8cc719a6182c30c8ea10c8a3a9202ec7850efa01743e04db38b521d9a56ecadf15ba02026b0c7d5228a1f7202ed1d50f921bd48ee82b90d9a1aec02e8d610dea11c423c83c10ece16a48854d61a3c21d9c19a88578fde0d2c8eb43358f92478a02ec05d23aa1f243c787850e021bd43e6874900de019c0a38167079205841e2841305aa0d048f68df1066a)) (q (ReplayFast.packedGroup 6 0x24944a188d70ef21f7425b85ad0c2e26843d485d89c2b00e405d8e15135539361e08431047e1222711c3490e760b3421683232196453a3c2c7ab0f09277601c80bb13ba1c447114e478472122271dc033006e0fdc7188335138610244ca4e3186a60c1a716c1532275389e3c087c09c471f54302860d1b96273a70fc3b30f7d386e388865911e221e449a86750702171c3ea4e158e221f54302860d1b96266a526c6631b6d27ce4f98a4d139137b63d2878e949b1fbc4f9805d1499362e20383fb132929364f587a5232e18b44e949f39ad61cec01c80bb006a00cc02e8d8b14ba265c388840904c229342098a1b06c20afc4f98a711b52251444a83d907be109c0b58969046206da6d4c65911e221a433982e30d4e0cb43b249f3806e38fc39d806f00da003c031807100e61e948b9878f1bda27cc1e5844b221204f470a4a4d9b1629345388a638f4a45d2526cd8b14c635ac02e8d8b132e00e405d8a5d04c236a44f98a4d006a00dc70d896908523e4c82c85c520b5386e037807107960b3402e91571bcf1e0c3e04a4d80de01c402e8d8b007202ec52e8d6b132e09846d483cb13e601b40078063006e01cc220813d14c629343318e3b1b9a44241c48e3494c71ea45284a4d9b1611044b4805d007202ec52e8d6b132e09846d4800f00de018c09e8071079627cc20487110cb201b401b80731bda298c884872f1c2a0f8c52690f5128625144788de70ce538568288fcf0712411a6d4c2cd0e7600dc1b2843b07da0fd40c281a114ae372c6d48a470e0a377e3058e4c9b53295c019800d002600dc01c8dcb0a36291c2cd860b20be41842908f0e9b1710146b58039017601746c584130fde36a43d28b010e22377a6d4c4051b521fbc6b58039017638548cb878f0896386c70f82610c5a2b0a70fc06f00e20f2c01a8033001e003401b905108da403c3138647031a06fa70dc62d134138566b58039017638545804da99ad61cec01c80bb0f5645cc6d48e15880a1c443f78ddf947e26e46ef836104c20afc22c845d06f60b8c6f1c87f10db247c4364ddf947e26e41b08261057e0f6444a894510d221e4171846b06f5362e6b58039017601bc038805d059a378c1e58e151b161e2c3d28dde9b1700e405d91751b5245d46b587ef00de01c41e58d8a9c2b110c70a87a90fde2b5270acd6b007202ec6d487ef1b1537b639d86bb0d420c3c6cb4d8b942626e46c58de78d4e1f126f1c2cd1ad61cec01c80bb00ba1eac8b983650876377e1f683f5030a064c0d08da91bbe1fbc01b89b915e209846e58a990c16117c8084dcb806600e46e54ddf8fde00cc01b803913720984786905920ba149454c8dcb8b4615326dfc503219136ee39c859b0b0536de35d87a70d0136a63f78b009b431ce42cd87669b2f1aec39a87649b2710fc3c74a4d8c2e187430f8a57149a433c52848bb923e22ea6c5c2611b15363e1b787989b171c5432c840306be0ed43398d8386f623dc48f887e9adf1e2c3e04d6b806600dc1a082c30601356647a892f10d530263158654951f1dfc3c387bc9443098471f4999862a3ab246fcea500c1215e0308ea5015520ce2d187628f1f1cdc3f24785878210cc1d4477d878210cc24446ff928a22541ec46818e6a1a822dec7390b361d8a2c7c7a90f79156e39d83490ec902ee330879b0d8a1a0202ec55b017600cc01c91dd0d4e01743e587c90dfe1f342c785470fde1c4432c8af1147e2a6430583fb094e1f5467386708b1f017405d8033006e4774380858e8ab702ec019803723ba0174380855b0b1f1d8418085a30d761f2c3e487cd0b7a1a9c2c746f5923e23da2deca99151e28844cd8a830e5e0afc38884010b3629dc30c85030c1244048b7455b817600cc01c91dd0d761a9c02e86ff0dea1d9c2a383490ab5163e3888035006600dc01c8659094e18343388d6b1b6e391c47a892f12761f5416f8379131d156e38886590f961f243e68a5714e2286c5318a470e5e140430584a70b5e19c447888f5128a24bc46f8911127617cc37383d10fa902ee42b87850dea1df42de876713321e3c2de877d0f0a215c8ee86cf0dea1d9c02e8999102e20cc2ad86690176163c1a087cd171a104c70a458f8efa1e1436788171c461f342c7845323ca385240fc6330ca9163e0e1877d0f0a1b3c40b87491c2e474440f808102c2372c18a803d1b06035c05e90d10b1d207e06780ef01d2163c6ac8d83117e021401d8931103e02e205dc8330ab61df43c2885723ba1b3c37a85bd0ece01744cc88170cd21f243e680bb1ade385c60487c09adf1df43c286cf102e114c70a87cd23c902ee3be878510ae1bd43b388170f921f3405d80e901020c5470b8d6f19122d6c2118c51078a1f026b7c7850f9a1df43e083c51ade2cfc6b9c429186535be2138425166902ee42b86f50ece1df43c288171c461d246c180d70b1e22fc498881f017602140458d591bda067c0ce8e2d0fa6385205dc03b0175235e39786909067235c2ad877d0f0a215c8ee86cf0dea16f43b3805d133219a43e0834b010205840a391251ade362c6dd8ddf01fa35cc0698d93062a3acc0e78223007a20ca6b9c1611bbe00f40a38d731d66073c1138833908624c441981269b1702040a3874901c2163c462891b109208a22c7c5910b1e13a426e84e30a3a3b5c764848f095d35ce0b081470f92) (ReplayFast.packedGroup 6 0x436a49cc7cb20fd24ce01b912292631f248ce492f854244f2496c04921d524ae3db89f2906f101c41b49298f12389a493c7c91b25248601e8e7891af196c46b491f8e3e38c248ec2b513bd246e3d485de9233058489a490b8e4a45a2484c0ef22251a5e32d86968d2b196c34a46718cb219c208ec02d02391a4632d869084cb00bc1324267805e099a131c02f04c5029e01580a6815300ac05440a38056028a052c02b014902ae01580aa825300f40944127807a049a095c03d0255049601e8124816f00ec05b40b9807602e205ec03b017909f601f827c84ff00fc13f427b807e09ea140c03f050112ee02084ba897b010425e44b9808212e225fc041097d1a4e32d869291e724e4479484f928a213a408c945102123f64a288fc910b251444247fd92361ff2431c91b10c5216648d88589037246c40d48ef9236242a43ac91b10e9209648d8824918b246c46248ab923622aa3fdc92d0ff522a6496890890c324b443048a3925a22a2441c8a3110521be451886e919f23bc46748b591de22d2487c91f2331243648f891c849724bc125487d925e21f2465c92f119523d649788f49143228448748dd91422372463c8a1118d22b645088ac91db23b4486487791da21da432c8ed10c9216e476885a8ff324cc3fc47f792621fda475c93111d52176498885c8ef324ac3bc491592521de2428c9270ef1213e49087788dcf24643734813922a1b9a125c85104952046427824a80c3204c030480b90220182404c80b00c1200640480608017200400547fd8ffa002a3ffc7ff00151fee3fd800a8ff31fe400550b9894e1c4c29880a1060a096433a489f913e228c4a787dc91c31874213816d07b61ddc1ee86e50ee21b7c3ee8947127223842fa46738cb219ca33ac6590ce939be0248e6e9d0b01247424e4d808639322acc71f0ab137b63e48dec8f1f1f243c7506b808646b2340c6630d01167e38e859ea0c31c948c54dcb8e3a372a82fc7cd21a5416e3e691c2a0b30b0c8e350518f92465a823c745234140ae3e49176a037011c8a150118cc245c27fdc03522813e4e02491389eb31d1c8aa4f0f808a460a786c7cb225d3ba61539120851f011c14744d38092134a26bc04909ad134602484d0899f012426744d5809213523f3c7c90fcd1f963e487e48fd31f243f447e38f921f8a3f5c7c90fd53b8e3e490b884df00dc13745ff8f9617fa2fec7cb0bf90fd63e683f48c071f2c30145fb8f9617ea300c7cb0c01095e33382568937199424d46a58cc61a9209fc045027d05060228140828b01140a24143808a050a066c043019902ce01980b2824300d4090413d808a04f2341c6610d051a1633086848d47198c35146a18cc61a8234fc6630d3d09b601b826c84eb00dc13a4271806e09c2139c03704e512be01c84ae895b00e425644b3807212ca258c039096112d601c84b487db1f341f643ef8f9a0fba1f8c7cd07e10fce3e683f28d0f19843434569808615a205dc71b017535ae38f8d6a9dbb1f2c8d548b788023b5a2b1c563116e1b9a76bc16d21fe431a766c7c91d991fde3fb800a9da71f243d28ecd8c621f8a764c0990e09125e2698665092e1e62762c799022a3aca760c6fd05a60b443cc8ebb8b6616d40144eb38dfa1bec04f91609d4b3a94811846b20353a96236846f20d53a6e012801d0a353a5624c851b003a16ea747c1c103760244059456981d615a47264e858aca39be24a84d09ca3159c3214e4d813203326dbc663051a36da71dc79b0d8a1ef2711c71504c20b8a70ac7a90e72198c35d91b6924b249402485da9b53199c37e82710601284e236901e8ab30d542ac4a0788d611bc8154a0583f2083432a49f38c5e438a47bc3c511ed27c63cd87bc93bb04cc2ed49b18f52389c2ee49438262250a492c7a90bb624942ee49438f52176c2ee84f1124b125c26847c7892a145c2ef86428f8b1f143bd87c6922f1454063809e922305843e049038f161e0c3de48f78786020244ac045008e0ec237fcf591f8a07647fd45eb9ffa3f2c0ec8f5e8b3f1ce42cb87668ab31ce42cf876680c70174038806313e6156c35d8e231c760174038806313e60d2439d87670ab61aec71186a721fa00e405d89250e3226c42f58a2f140a2bdc58082bf084a1e8c8a4865b0e5e226c44f891f1146240c48b894f11ae1b9c3ee859b0ab22aaa2f5c06d00e201bc2ad86bb00e6442403183490e761d9c71186a721fa3934194832305761c0c47b89110bd626fc4ee91488bd7196438c826106c21bfc3398da9084a23d44a28a07125e2254490879f12760f7c3bc87d502d617ac2d686050c022802488c6590e32284c4f58b0b06be1e8c13086731b5223d44a2892f112a248449d90cd0ef21f540b585eb0b5a18143008af091ef196438c873b138628cc51f89f11c2a09843cf872f06be032c3398da9144623dc4a2891f11fa24444a1887f11ae1a4c373837b0ab20e143ee4e4d8e32156c35d86a706921cec3b390fd082a10d470a82bf0dfe258c4df91b913bb22544a2893513b9385632c8719138628cc51f896713e20984397859b0ce6288c478861f128a250c87a49b193e626561a48e4c8dff0afc13083610dfe36a2492c05d00e2018c4f983490ab61aec71186a721fa35ac4c789b1132a26e432d83610f3e1cbc7268993084a385449e893b126a247c49789451206))) (q (q (ReplayFast.packedGroup 6 0x2d243d08733084a482c3ee52098c0a185467e9209241a327c1b185af23e64322906d1fd2417251c8b39110a41332fc689816d0e2e48162f883ff18610d3631590fd0c8e181405f920513062e244c28b6f0f421ccc3d48b2f06be10342d7911111c6201490491ed129a10245c287dd164a10541a652098c0a238c402893f0faa1b54903c5af1cad481631590fd0c8e181430a840d0be9480e19e842d090d17d667e80bf0bea349c86d8c1c8beb16bc3d480bf0bda238c402893f129a47f45898b171862480468987170faa10245f1842d069b0b1c242848707da0f241a687830be948066188d4923ff0d7c8f651fd8e6643d28fdc79b113d47e638b87d4a3c30d8c8f051f782ba04f28fac6df21e9436e2d787a106be47cc2f686dd0dc2436c87a51f38f42238c4028e57129a1b6c87a51f18e322f128f7c4090fa947b632d87a31cad47ae2118cbe99fb140c2808cfca3d30afc20091b8a3bf05b41b191dea3cf02c439282c3067a0c0a85fd0bf043d478e1ff8b2ea3c30d7c5fd51df928a17bc3718914a38f0d8c1ed51a3a1fe0f6a3bcc8830ef124c63a282cd1261462e207918a98b7057c09e4c4f8e8e1c125f4c3e308992cee16383ec8e87143430986008ac70b341f940bf8e8602fc39e8c791676316c2b1861f17d1158e05f8c5b0e86158c635873d18f21fbc62791218c22468a638c50d2241158e39e8c790fde313c2b18be998c21eb463345638c121e6c63887110cb22fa43c187330a06444447288050ac5316e3a180bf0e7a31e459d8c5b0c3a187c6358c61238e319a62dc743017e1cf463c87ef18b547762ca860f0ca5316e6278c5b18d61d0c3d385f5017e283c50587c1233246ae30886509d6f1e9c75b4c5b8e861e9c2fa80bf141e282c62d8c6123561f0280dc7a7099a1f041e490d298b7182488888e50dea1e9c2fa8a0f14161ef43e0901b233243e462d85a50ca94756266857a8f5b1e043bd87aca38f1ecc8e3501b8d72406c3898c70a38f16c43d6c4cd0bb11cf63d6873d0fc546b62169170a2df1c9405885489147228c46150c1881a45aa05fd1ad017d406e35386b920fe31c275bc6b91cd53abe0c290c09cd71d0434f40bf817e188c6334e43830a10348604e17919e24fa506c7a7113f1ae43de40bf817e319a351c23d0cad17d636087bc817f1d0c3d980bf00fa01fc26286c10f7a1a8c34f87812036177c011813c817f31843168c790e6631ac2818617017e1e0c3cd8be918e2432430487ef0e2219644728805189e158e487893f05761f541fb83ff187e10b41f640bf98c218b463c8c6b0c2e17d43a187410f661ef435c8c710cb21f043998503141e28245068a0b16761fbc3888c4f21f246641e49143019e121c44f87d9017e385c25b869d06460ca415d80b50ac5385e3a087b30cc61a9414491371d76471c70b8eb71d5e39ac72184df02b20a6c43b40bf859e02fc19345f58c5a31e439985030c2e2cec3f78c4f085a2fa461f916f02da0ffc3b785f5237e23828e9c1650795471e3cc85df021a24b263ac23f0ca91d0e633874318ea01fc03e87a921a613c427986550f8a08fc1e551c389e61ef28dbc6c913e146b63158c6689571c8425590dea33b05ac8b54c7598ea319a86dc923128d31d68ce8c7518f21cbc3cf865b1676188c63586170fde313c44f8be90c4631ac30b90db0b5e238c4028e57129a0d741b087dd187e10548b8519d8c5a319a48ac805122944262539108a28b042c496c16102791d0e6339145125a283c505919d0e8631e43f78c4f235743e48cc91a18b3a19528cec7a9124a058409e90d3004a13428ccc24321f1465e15c86d0a3170b1c1f95145925a2cec8a28c66a3070ad41e551779016219413d5173864e0ca4165828ea28b185c315862d0c46318463c914518d545c616683eca28b1fbc62783c918ea283c50590f917d2090c3cf8731113e283c505914322de121a44fc3f7228a109c44f88e0a2df105421687dd187e251c1ff889711c121de4058877067145a6389907ea213181c8848d92a197251c8b38d92925b24b48658c66a2b71c643ea51578c2a195a8aac2cd081a0fb2865c7a900f61f1486587c0a27b025c8355101812e0332496d13d220231ac63387a91362434c09e810b1259440689e910118cd453e3a2913b8f4a1f8a880cc750cb644043d48c790f8a434c3e0879f0b5e1a9c25b879b11ae2fa463888ff0c121c4447988032276248a89ed13d18cd452611f8656a28b103461f5143868e0d0c04051418d4e1f1289ec61718ea196c88086230f5231e463587c50f821e7c2d786a70f362fa463890db0c121c4447288e3100a1bd472b893f227719cc1b887d4a2731d148155135886e1d143f451318ce244be2e4912b919e23e22b0c5030ac243223a1c7432055448e28085eca243183c2fd4ecd8e863b322b0c8e511761582889c2b70da144462d783518a0617b21a6c351069a0202884c5c9220f232c47151018f5e18b43f190d313621d0c26890eb804a04f2871c10b0279436e315862318c236fc63550d38bb617642da813ca19f188c2d885faa19b0adc865c79b0da141fe25386709da71c443ea4e798e861f8a718c7ef189d389e3a18ed28afb1bdc2be4da98fee20026c9c50122b51f1e28887c690af00ac42b49f38c2a441a45bc2bf116d277e3308da89287019c4a149458846) (ReplayFast.packedGroup 6 0xdac16883eca53f1a1c15990dea53b1c94182529b8ebe1d643824219808a010c10c5163831624e48b152998a1a183c2ff516383160b4c1fa49398f2e458a169c70305a20b4c49c52978caa090412192930d9a4a563b4847f0f894a4e87c80810d9e1f12948c4a724e51de63d487790b52169c87c87c10f8a1e0435d8e850bb11de637b86ef0caa1d9c3b182410ef14a3e1588274a51b008c138528b8e6a1aec3b147798d9a0d5a3b5c2610ef11da63b586e90ed120ce38e8832a513057c09f528782c2050a8b1c6030a32458a942c5b10bb13a864068ea0a507188c78652818c4631c293fc63d0276176a93ec33105c549ee1b283eca4f31cdc8154851921e214293bc23723411de6925835f0ef149d637a88e4a4e719c42949271916a23e2937c6270fc549b627b84b4a4d70afc1ec51a78b2a469a76cc6651db149a6367806301013b6626c86611db212c426d8ecea4cf0ddc1315225821e04343cc48278a121d1c912454d897222b441345458a9a1bbc2a2526586d60b441f944bf8d1e09f425f88ad10cd498e42e827a8cef00ac06e88008a7b19dc29e84aea4c31d6c3aa8704a4bf119c1144583915a20f22bec57d0b05497692488528fd31d1422587e8a4b71ba437b8548a44b1c94912514d8f6e04ec8a685e0a4b31ed43a0828d0d410ebe377870305fd0e9e1d7878b074d04a60aa80fd0251492642e827c81cb039492452578cfa12c2088c1110f31495633d8270873f0e7c1cb8798a3b3476440c80a290b715ac2e984ce800f001c052482f90b620ba929c389048e09fa928c08f01ca0332927c2af04e14936158826ea4970d7c1da837aa34b00e48d25249811e02ca923c61522dd49162d885dca03b0354069901ca487022c05c4f5381c2035c7a94eeb9daa397c3478eeaa4830e6c0a1523f901623b435a523d9d76177291dc7970bb948e608a8028971b091c1314b8b85e609ba41bcb8d106e0fec2028b8a869b18441a652378fde332a902c365240948d614783248f5b057c0a1434d869a298c6a187ad24671fbc67447ad881a070c3d6922d085606549114f5783b23d5a918c87d06f946e622191b8a2eb110c16691750f160fd2916c36508560fba910c71323e9485e1b083f907b5481621d9201859a0fd28d8c5010a6124c6221893098330d9421d91a291c30a341d8434d869a18149008c1911d220148de893f11c21fbc8d88cbe91cf05b447351b187f648ac8d848e1a4020d3430281c30c5a48844708ca8a4030d3430292050c2a1fbc900520d821604fa902d209069a179c0e187ef2409468e166921691c310740b688e0a0ff0b1c20783ec91cf0fec20c91a291c30fec47345f5884e321a1a6c34d0bea33dc83f8c87183223a48de88e107fe302a83fc5f5069a181430a8ccb0e2e364c402893f0faa0fdc67b920d20fd48561ae8562a41b0d9460591ef176e0b1c21d83eca0ff070c05f90db181532de1b2842b07d930ae39f87b3099a1a7a3e8c2610ce517d63e885f5183316bc30285ef0bda05b4280920c8beb070c2f385f508560d94302840d07de05ac8c647d1a45a201449f88e9237a239437a81c30bce17d430287ab07821f043e2879b0d4e185465b816d242a1f441ff8c1920fe30aa3b8c7710fb948be1fb90f6996f32548b48cb6a45b070c2f385f522ab0d9421591549677102c59d5223878212121a6d223069a18b4670434d8706070c2f3834ca42b1f5490a871706c23062915c6d90fa948a61618302a44f0b0c193522585861c12911c1c3244302fc90fc7b108921d143f2521d81b202aa90cc16d07bd48563ea86d90e2e0f7c64a520f84c20dea904c43f06ca1ec490c87e4a3e31c5c8f8517f8e8a45fa902c5f50c0a298c67b86152403344c38b8d93100a24fc3ea8405186147d62538674a3730b348ba89310f1606841fa518d8b5e17ba2fac5f50f5a485405f8d430c0a2dec65886151a161c5c8c683ff184d46363ea893521d243148fa91b8928b45ec38247ad8bea0d3411f80bf16f610348c68d430852309c2169203210a10245ec45f58c0a17d43d68945169202fc1b184250f4216bc8efd1e321e1475619e848a928b1eb405f85f50f4218142d7840d0c2a08fc5b287171b26238c402893f129a1f544a287dd082a121c19e8b2508122cba4a2c6db1cae0d748d648e786c6468a3d6c9450bea0d3405f86050c2a1f5c8ef92090f5a16bc4734ec19d820fca4a2c40d0bea181405f86150b5e483a2fac34d0bea44d45c445f58c0a02fc90a85f5197e05b42d789450db21b94902501b8b2a142439f91d48beb485405f834d0c0a16bc30a823f081a344c6c988e3240234e42fa87ad8f5a406a90dc6e10bd947be38c91eea4331be490bc3f503420fb290ac34d2269484e0478028a41b185464a434d869a483469552118e5e47b44a490f4a41b43f41a680bf1a721e8430a85af241a2d946c988e324220d7c5975211817e47b472b8b850cb22e04506c79b1419483630285af2422477e2d787a123be32a2473d20d02da325465d8d930e5e239a908c605081a483e90785ed0a02436c60c520f885a47cc1ae9170a41b17bc402894d21ea1b7c397894519750d3687e86470c0a02fc315834d16f6350c68f91fd128e200c30a8d0b0e2e1f541fb8c2707fe1024658920317b1482e19e8486869b18ac87e8605017e0d349048b8916de)) (q (ReplayFast.packedGroup 6 0x4e9e0c5862905a624e41fa53a58c66032c10a529f8d0e4a7c1365071a0e63e642e29070a7470d9421e83f4a31f1d1c8c753a1859a11041fa539f8e3e1d9a09fc103027d44e6316913884af0b2c14382568ce71c44339539d8c524e6e30893998b6e4aa42fe85ff0b72146401445b78b6e145c2fd53978f261c12882c5a522094e5639c86250b014e4e38f9391858e0bfa9c7c7a50fc949f613082bf24f94e362d8892aa7170b0c38f8704a71342ec92c84f3099d4a762ca8509248d3abe3088eaea30b1c7c2899184a50316c4940524f8e4a4a749278302a39f169c8e75387847210d4243538586c20ff4935530f82964c3a934c6cd24d13b063e68ec08f8f12643e352fb80824bea24bc049092d4c7e080931ea673052c99c49df8dd6277a899c02d22654dfe1b1937e9c73011471c530582a64c12175c0db05d54e0e0a78126971b0a4c5c652bd8e3e4af2933c29d24cd49de3199276869b185c1a651dd8c4a4772901c40b2405092e32f824a9023197c408532f85664cba29ec4f90a7915b6279856ca4ab0acc92a525789ee495a995c2ad26554b8e37592e2a5fb080c97e52a582ca048242dc4f110b52e2e1578b8aa03b035c80e4f5381c63d4a920c161248147c638591f0a3cf10448f351fd8c3e47f2490c1491241235e3cf88d692130ad448449278f62249a742c4ef25491bb62788e8480bb1bb402e4f9389de3e4a774c0371dd14e063a380cb06554dfe15f842507b14df621f927aa6f7143c8e0817d07e548a61a09228845b1e94828422b845a08ac04044ab8d8e12aa9bcd1bf07bd4dde157826ca6eb13a4071880089ab13c42b584d4a6e700f40a7880ca6e301fc03c873b06b54bfe1238264a1a31e6c3414fe581d615cc10191009fbf1d1c2bf458da1a216327ecc6f90e06161234cc6991fb213947ef4fdd803612c27edc46f04513f460e392f68d331a647ed84df1fbd3e0623682289dfb1ba437c82fe90eb21d4424469989b2123c7ee84ad0a763f8477e8fb90d323e042e18fde9dfb136402d8fdd091e12b429f8efd010e147405288151b5e4bfc7c98689103221849b88fcf00be3f7c2768fd11fc94d2e078934a9fa31a747e8824704f94bfe2a7856b0ade3f8c9ba8f3aa1e70adc8794dd7813a026c382469989b2123c7ee8dd51bae3f7c2768fe50a7a15b40828049007214d4382809b059600a22b6c6990ada134292ec24724ba4bfa7eed3731fb94dc6247893326e14dd60f080b8a6e713a47ef53719fbe13b47f252f9891e4be29b7c7390a121c74382536d8e2e140430585289c73057c71c536b8e8a112c3f25369a316447c9b3c18102fa45829b2c4ff0a514d8e3d489290bb14d8633286630f261e1c2ec935f89e21342194cb791a32186c696432186521be4190535d8d7249629adc6bb0f892cee1b2842b16754d661b29170a6af039c880520d9c9a48343005355869247129a9c7830755027e164809ea6a31e243c087bca69f05841cd813ca69b1c6c341534b8a7e02ca25fc0cd0a9e12fa088c11302214d160429344a693049c41e934791ba17929a2c0d101494d0e123827a9cc7398c05252c184124b029a0c4f10ade133a99fc80f267b23642f2533b901e21241105339838a088299bc08726454cd64218220860f0b0c17f42fd85fa1bc41835333847605a2998c7b90f314cbe33e8270a65b160c25e532b8d3a0a3a994c4f709614c9e27984d2801f005c00784f51c714c9624784ef09594c8e06e852101494c8604380a4a63f052c0e287f5024d224615c80809077224441d531d85560f2a98dc6c50e361d9298cd225027d4c5e24684b8a62b0acc88a498d931a26240405313801e005c0405311801a0054040530f807a071485f530d892212ba985c73f0d414c2604980950e09495e33e84ae926713dc92b42a7854e24ca983c07700fe02cc01084ac86ab1c7c1aa4319892612ca186c30d06321c12906c1ff241914de0788537012a02ca982c0ff06ee0472175c2db014d0b8617086d905d519ee33d9136a607009c01184b100fa0482980c14b020207143fa81249c9b173c087813e8aef15dc72652ff8526091c13352fd8af2440297dc8ab101e001425c50f381ee43ca97cc4f50a7612b297bc08b016d23ce47988fea5eb025c8b052e38dfa4b8a979c0d31b214b8e18292e306054bc66cf81551c494bbe0a480fd02494bb608a9160971b0de45c652eb82b205446de52e9806e00cc18252e781b24b9604380a2a5c71984333924ea5c300c40178e449ae303640708d70a5bf00b40188db4a5bb1d848cb52d781b2021c96b52db921e226c1ef4dc38b8a370a96ccdb10b8a3ab2603cc07094e2ffa96bc0a31cc7398c11052d58ea238da969c4dd10114b46330866725694b3e8748878a59b052c0934ddb808200f46ed52cb8f0e1e4c33186650bbe17742b584d0a5931b942f952c78cc2199c1598270a2631c4c2539130a58b3864961c5c51c494b062b9925086ab0d543b352bf91da202a95ec34f05721d92956c03525594aee330866300d601a436852b98f0e1dfc95bc4f90f79470e3c3877f23854ad61588270a56719bc1bd52b186821d92957c2b907954ab6082809122c14aae330866300fa01ec36852a9830605fc014492f9016224449752a78dd21bc419352a5891e12c22ebc5d10bae1e62951c2ab051d3fee0ae8ffaa543) (ReplayFast.packedGroup 6 0xd0419154b18b4652c2a5fc73b064952de30894b6a33f1ce48cf54bd8cb609f2a5dc7330c321f72a5cc0e3101152de3128652a96b0b0c19254b38dde1bdc3b246a18f661d0435054b18e3a51fa176c2ed05ea1c12890c623224152be16182fd0e3e1ceca3f855b05fe3a2ca5554ad867a4e1aa55c2b3239d52a62d187688d7b0d4c24544c58d7a1ecc39a84c50d3d529e30a85a30ca552961a49386a9470d24245463b8c2218eaa50c72b0e662dba80dc62b2035525e0bb80c50429523e32781bd0b0e523a9d2c435274905060ae8140a7731ecc73546e1802e525a1f0c36302da4ee437083e0a93f1c7c3b2549d8802382c8f452c98e6a4b22a4dc12100f609c22dcc1451e1e16e2a4cc87d06f5525e0338120a92b0ad48925493898e126aa48c0450086083a918d231127539ae86f93251cd5523e050852e844b05bc0b88224a91b0b7c8d852bd85623bf495e42258ffa089290dc93b126a395c8c4921a844b2124111c22300ae0892a45c71b0ab5467e2cb919ea8f3225c401922b07b145ce19082ad22e54b2638d947887c34b241f053b988460d8c0b693b8a9130d4c2cf4d599ab2388aa1bc7b5286d521e1b08380a90b0cb41d98488a907037c75052cf86c20afc13083df259e0e02a40c427270951fe1a4919aa8fb395c47185ec90a3196c3978850a8f743a447854798d6e1d92a3ac2611c3546d620091b522b5431e0b68609218e22748de8805128251d2a3bc41106a6121aa3ac7d50dae4eaaa39c3490641180e06582168307060c28c8602a8e31c0c37b828720d551be38f8302a7cf196c9f35445881a5112916c185081a48b2497c2a1125d51b67fd81b6a8d7451ca1754698e12243aa33c4b309f551968749218a8c706ec0e080910319518607380cca8bf06148c553e386ce4f8a9e8d251064918ee0bd863aa5d31c0c28b851925d200a28e4c18b0c7718ec78651b5a36a472209fc15d027d42e645986f50cb21c4c9e890b8a8bb1adc61550bd888e42f29fcc41927f1516e30c9110a8b3459c90d4923912e248a873c7b50d010d468738350a8af0b0c20951918e764642053c08501a2029a9c5c73b271551562ee85db0b661342a29c65b0a064f9aa28c7c90e8a4642a19c7af0c721f9a815c63920550f9e1f38704924750cc491544f82f24812a26c16b285d40d67ba8fe9039a40d2a25c5970a12151aa24c4f5096943be0b690768c7f43bc9b2444b8f5e1d1431f844aa7a716bc9e95447807200dc343544582f20fba225c44b0fd5510e0ee8392a21316bc88445b98b721d0aa20c24d060150fe2868548a87b1434923543b8cb61cc4281890ea87304e42da8114a86308547fd80e5036d50862cd918ea7ab012475d85d702294e7630686091a19095e2ca864e818305ec30886290bfa1e5c94c8231286216ec10993d5273a3fec0dc81bb05f2095c06053b38c664eca870c1171ff60e048709420a86f1cfc34f54358d7230aaa19c6e30eea0f62922c7a924890306314939d0c2205ec118802325064a649d28215042603040a0864f00fa16aaa18c033006a06e2a17c60923194eae30493aaa85b1e6c94f542b894e4d9233cc6790e4d50a60c593a2a84f4b6475a542589ca4cfa9d9c5952765508e22083f0a8430964180541f8f4e1a7aa0ec44127494fd625393f48f871e0c3c587c2a8371c84868541990c209faa0bc86310915056874918907f6182487d5413808e012435254118c12503e30d9110a79b16bc9e6540d881e3abaa05c611030a4a0a05cc0b9281337c41104e63810e0364731540781fe0472a02c02d0062172aa01c62111d622faa00c8650ffd4ffe0b593faa7fb0d9c12b53fb8a2618942ff53f982da41dc8df92169b1f00940138d8ea7ef16249b2512ba25619d29fac5cb2362045c05081b6a7e7129c32c85010c0e1c3437a88b3121e45a43a5852891c3111c47053f18b8a41029f7c0c101f14fb638a8670a4e349c48d853eb8cb61cc448753e98c464a129f3c731100d46c630391b0a7cb18bc09d8212a7c70da4014507982d60f7a165c7470a2618949cc82cb20f14f862f993df8dca0f729eec8b511014f6e37283dea7b312c42a253d7851a0ea29eac2310c5205ec10982151ff603940dc46e1913217cc3708e56a7a74ee483b53d18576243a9e7c10502414ee647188e91cae46f437183e0a0ef181c9dc4f9f82aa4cfa7cdd0771f363e7a9e6c5030be524e62848938a75349440de4ee3a752063217ec03700660bf2224c74508923b8a9e5c62725314f2624984f709594f1e012818ca78b0a249e251178e3a445a9dac60727694f163d98680a78713fc29853c181de02ca818cf551f82079c81853bf82164d3a248c4910a3541de7cf85c30b8e41da821cf5f1f96079c8214f9d9f3a3f8c0ea8f3a9f3b07440e68f709f373e6c2e08f9ca77b185405881c0a777186c6c949398b2a1602169c2d312720fca9dac4a7276a4ee62d785010be54ede42788f0a76b49d433a53b38a12463a9d8c6b9275f1e9c35053ad838203bc747502f9ede40bc0e68fe0a6b310ec9ac5397892212b283dc1c5203d3ade30892828d071e6c35c8eb70d061a14277848f0e4212b2265c049099600a2470c7b511c141e69cb85fa9f3f41ec7cf85c520f14eae2d785f28b7701140218216893312642dd506b864641ac1955011a0220a3a9d4c0210b75)))) (q (q (q (ReplayFast.packedGroup 6 0xe2413f51f7820647da734c2a11cd154a68458fa70b8a42629efd3df0be1549e2ca864caa4b0d3432b54ff89e216aa1d5c43307551fa6313939a8c8319043f45469847e06f27cfd4ff12951dd61b08e0e8b0b1e7c3ee40c78a2a031c2c247738cb251a23b6c0dd1f3d14ce3b9876d0eea43c2295c5330dae14aaa91c93d0dea1f42a90c40126fd547e389951d8c161f52373c6590e2613fc3734fd5856609ba168c36b05a20fd27b5cf6b039a3f52a8dc17921814866217905aa113109c30f87dc9f4b3e942e390888bdf05b490c87770bdd546627984d0a4531c7c91446138a8606d42a3450d8a1a184aa8bc50d0e3a168c30953578c22433a0f7c1ef26ad54561fb83eeaa271ce42bd550d85d2036c171550b8c5e1762a7fc6f522d14e562899394a9df10d4a7754ed833e150aa69c61b27e952be39d834129cd42e6280873328b642e447242d78dca0b5a7d0c5c51f4115d63818575065518fe253863ea7eb36fc3049102a7af168c8ab53658f421f7294bc5af094e181c2e552718c6615f2309c6130a8549be30886368ee31ccc27f890f1136252c3b883d8a4b7140430385af0e26129c32c95051b26442447288e30dea22cc48788cb22d214c4294872f0b960a7c27580dd02aa4afa86cc4a724e2488273cc7a106a132f635490a89977184486c4cb582da32be83b88e50dea22cc6424ca78c1a45a467387d4993b16bc9fa4c85894e45a43a6936c987b1e0c3bd93d697f31d743824ba7805a00c42e64b47847e121251ac61501621c9492d4a338e6e49ba3f3c7810ef6189ca76926e8c6b1c748c84445888a18d43f3444b889632ec3f987ed29fe3212225cca7089632d435ec7a91c75112e2258b472a1632f435e861f1466166c64e46bdaa1632f43f78c850e22534c30286bd0faa54341fb8ba706a62fe2519c7ef190a28cc51a8617252d2fe651a8a3329a6542c65e87ef190a324c302848b07660f241e08c3d17f252bc1af9499174d324e323864b252d1af6388950b197a1af461e8caf0fde3214a698605127a22cc9b294b10692324c73c8768aa1b534c30291ef17f132bea69844b168e23c48c490c521ea1b748648611195d1af6a858cbd0fde321438894d30c0a0f04a89950d0c8e1f143538bf92a2a23d449d87d523de0fdc35e55158fde3214a6986050fa245a45d38c9306a6183c2cf8caf22223272a86d50b197a1fbc64283c10e22534c3028a33146a4a5c3e285a326ca1a9c649950d1161544ea858cbd0fde321438894d30c0a28cc51a88e511664d9494b94d30c0a1c44402893f0faa0fdc47286f52a1632f43f78c850782191c3e2848b0d4e0d4c5fc87d1174d542e87e950aaa231cdca87c7a524dd534ea69950b990a1fcc65d87ef197a49e465354d3847e195c5198a3529a632eca8585a30b52169c64990f90c1a1f149b286a70d8a22c465a950d91ea45a2a69c7ed29fd4d962c3859b0b46327464994d326c9542e38b87190e22324c5d38cb50b460d4ca84c6c50ed10b5e16b8530aa0f1e9471d52bfa57e1acaa82cd9324ea4882a81c0f306b554060858097031953fe87e8cbc912313e444854fd8a265372a69c49d094e02ec65a527f8c6a08b2225c44b194d30e61e087ab0f810eae09783bf07551af635e8ba688971ea493f8c39089632f43178a33146a1fbc64282390f7a1f0432a86cf0792473a93fcc39089632f43178a33146a1e042ec85dd02621fbc642929709e216a4949425584aa0dba8a6c13b0f6e18f43a380cb088e42f410b914d050e48f493f85dd013613043cb8327123a0eaa8a6c4470c7a45342f09381098e0b3c9f14e798d4e45a261cc44b197a1fb465d47af8f5e39e4a694c37986e30ac61c54fb810a02daa7cc143027a1ea491253398f560f2a6f8c1cd01a64ce46f892f6a9ef103ca1154d9a2d2129c93848418b8a53623fec7fd108205caa11c2cd02f2508a8e0c71d27421e548e09190a9eb06149fd5499a3de10241309499127553ce67a8c2b19c5313e1668c4e91bf237c97354e78e3a539aa78c501121d4af61ff83fb18190d3e1a792bca4bb0a4c92e51918f9a464288bc7cb222d4e562cd9394a88b10bca2252458c464912a25c71d28951f4638a87d0a56b094495a44bf853212fa8eac41123a90c1e19e8306a9df08bc2404d838e2a1f441308d82902747b440950518c6a414204cc0990921482e208920a88731d1421c502b8c12183468546398b6218e481594ed8c221bdc2fd54eb882252b236ac5af0c12486c3ea86d50dae395c47190c887c316bc30483e0a4b7168c2a4854524b6142c9948832a9d31cec41954e78b461d9aa72c62d0f5e446aa4ec7192939538e3138c70a9c318d43f4511b8fc6446c3f354db80fa536aa6fc5c50a51537606590ec8c7f13fc31f54db80ea16aa3ffc8ed0ffd536629485870ca90f8621183e0a9af43a41ef548f8c2e523a12bc62b04ad53560bd8210a9571c7c9c582c31ad60d0474587650ece52ac1d752798c5a49e2a69c6550f5e176c2789454a91f05aca4754d1891e12ba958c71f0e764ac2a67c7390afd251639c8944a99b1bdc2a5470f857e1c3c48754bb8ad24162865d0cb0fb90d46a5d861906a14b269288325226e4b2488654cb8b361952a64c59b296d531e315864ca98b032c21a833d0e8e489a9d2c2392749530e1a48e47886a391aa60c2c30e76) (ReplayFast.packedGroup 6 0x371c1924de98cc2198c27c92dc9bbf0ae43c386610cc61dfc8cb88172aa137163e8947b270936ce6b48cb79aea17146a84ca78cc2199c71b43c59ad2148c761433f9bbe54ec5388a73194e54e419f86f30dd60f14a19834b1b65329ea9c9439067e1bf46538dc52ac23aa465b910e9b8b329c6ef9539287219846788bb925a2550a653cddf2a720cfc37986fb0f2a1bac6e28a7314e24da46534dc58dfa1bac1a9956125a20bfa653cddf191229cca9c9439067e1bf437592d1257a3aa46538e03033a5522653d4391bbe322495e8ea92a724b44539833f0dfa1bac6538e3303525522653d4391c9e371407f8ea92a724b443308ddf19e21c445388a7305aa0e0c0a88ebd16b6442c6f49555024a475c65388351af628c490e510b9bbe04ec6714ebd8392071475e839b1bd1393e6ef953928720cfc330910b25a2393cab08cf1181a0984aaf8bb8aac31bcc37584790ec9557ea9c910b25a2377c19f86fd0dd629cc0d79549aa920c02885cddf2a7250e419f86fd0f2a3aa4968910b032e0fcc8879561257a3222887d55f221d558637e86eb06a60bfaaafc40908022ff2885d4392a724b447278ea91bbe1bf43758d7b060a0b7c5dc8b97196e442a6efcddf151d475e17b819d240a104a6efd1d726b2475c6ef819d2409475ea9c82b91bbe00cc1d9833f0cc20f14366955f065a03bc47b91d7068227bc4de8a432ab654f2aafd5391bbe00cc19f86f30dfa1bac3b380f11d1623daaaecd651d121484749555b87f6101c5d541f18f0e1e4c3ca878d0efe281476281f1040a195296ac711194d377e6ef844f2a7250e419f86610dd64b441e183c52ab64b5416a8413080e3aa471f86cd2aae475c13089eea5ab0cfca9c8ddf25a2556c22786fd0dd64b54aae55498dd6018caa4555daa7250e419f86eb137a104caab88371d51556e22786f30dfa1bac1a58301082620dc733876708de03d47094ddf867e1e1c3ca843b240a22546ef93672ab335ac4dc4ddf8f0e1e5421d8895240a54e419f8661183206149b38dcb25a227ac5808af1153209846ef5557878a49a26e3c0eb0ecd35fe6e38d7f039a37aaaaac7930dfa1e5437586670cca0c040d780ad033a48e2aa9d36707e5554637986eb0ecd0cee15080df0675553e9b383f4aa9b468c20955498de61bac3b192b901ee23da96ac34106014aa6081808f22c10cfea9d833ea48f00bc14e8ea09d07199c33292a8867f0cfc3f98a8f067e54e496a866119e230343848e830df6198c8cb84f92a9232241ff9247194e3332aa5ce931d32384c0708159267d5526a9c833f25aa29cc53886f30df61e543759368aa8f0d841ff837aa5ab30349688e830cc233c43318bb904c2393c8cb82b92a3e13e41ad92d51c91550eaa18c0caa8b369c2e28e6caa87098472755418356150aa9fc7f3199907c63c387930f2a1e343bf81f503e23b12a8fc6610cc601e403b86d0aa33198c3329518a5534aa476e4e838cc2198c67886a919e90bc6330866705e238de157826e867f0cfc6184a2184c22f8a19fd53916260cfc65f8b170de61bec3ca86610dd6198c1e18a8f0da201e49b4953925a20cfc65f953b19ee19846a38be306b6098471b845d0876390219fd539186219846a3953b19ee0fec1d98a21065a54f45f1833f25c64b4415a8b1716261e4c37e87950cce199448580ad1a2600a4a9f8605033e37d4a8f81b1022a0f5448c8e82aa3f19846a3871106c254ec67b83fb0f261e54a8f837d022e1dd408a8419026a2e22a9fce9f0c16350c0bf8edcaa3f19846a387110df61e4c43c887d21d224ec1ef87d52a3e05ac30286011a850cfe510953b25a20f1419f553d86c20afc1308e231bc60dea19fc33f28731a9c54748df9c3235a46fc80d902a2237a19fcc310cc2351c48482b5076633dc1fd8b1716261bec3758711067e020426c943909f213dc3098ca71a2550e63308d4706c20ecc67b83fb1b061c4458a86fb0f261bac6bd8e4f04be54f471994391b8a48c41be81b3033221fc30086f51a8619c4305849d0a96344aa9ec6fb0f2606b40c986011c06350c0b68231171150e6388815101b2329c42b433f8cc2351c1b083fb1b060cfc5f14a2194420ecca9d8cf707f619846a38b1716261bcc3c986fd0f2a199c33292d118620d84a1c8be3057e098471b837b10f243a49c283df082a106422d816b06460c9c5c48e05073a03140d29238a8732c5c58986fd0f2a1bac33386650602067405681af005250e469c4a21aa7633dc3308d470dfa1bac9688c3105fe0fe45108be2aa770f04a9c52f582164bd2a9cc7870efe1f02962c6610cca38cc99492c4aa6f1bc437c8764aa6b03640a8821eaa6714042818cc0a74705e49d155318fde1fb45355231a4621f52a19c6cd0d9e02028d4c7390092010c28491a8a7f71e9ca0953158d76507a8e4c037262918e65598ab10051149e293940b2865149e2938639286606148e4952f0c224feaa97cb770c3e345aa96c7a90f814726a058d38926f183c2ca85448a4f50cc31c8617038624dc2208526926f50cc30b87ef126e10bc30891c919c150ce3088639197e50cc64f861f169218ec65454338c6e32a2894c7ef190d18e68948639195144a622191290c2e24da894d4331951149e65f8b89162e2c4c8b1451f8a4e147c48740b9810a02e22b2c4f1225216ac2b28704aa57)) (q (ReplayFast.packedGroup 6 0x6a45c58ed91d12391422ec2d5171904a642d8ec30252038c06b8e6d06223632094c129067e0e746ec814907323ab48e4802d101a203c4398839258a11747364129867e0e64756839d1bb219843338129107220944388e6d062236340f294fb017a35a42a7855317163afc7229519053e3b42438c29b0ae74b44722426f906a09bc094c33f073a0e0c6ec81291d8d09be1378d69006639642b98dd902922644016803f106a21c440480fd022e1e4c3ca8ec702524e0c1c68ead221639b406f80d51c323634021808f03224bb2438c85b104313643c387950f1a198c3bf88711d8d09be72c85731bb205244c8803f005a1e1c3ca878d0cc61dfc410826f00fa059c7638e1901b2202442d887189be4b2c73d48219042033c404885b01d603d46c68e19039a53ea42dd2fd1d8509be72c85731bb205244c880fd007e00b41378e6d106a049c06d887123ae3b3c0ee81d11bf238640c98e8905ba1194199426f8ae63764410826f1b1a0344a7d81e522163ab2137c9991cb215cc6ec8149132200fc42f8835005a0e3413d92ef048e076c0f48e451bf23b3c1378fe5247220222b9c85b1d5a15cc73682b502c24b7c23b83ca8ae7216c756816125be396401f802d0de61bf43318665065a0a541928207028604f400e8573287201e406180e701d6134470c8ec31d7e0544969543982c24b7c42d8ead0dfa1bcc1968325040e04f400e80cd028615cc72c8295007e00b43c3862b1d8e434c0aa856f101213a476145738f0e033c07180cd1d8615cc2b790d2a5fb13a4763445d81c611743a8833890b7216c37986fd082a0c8a42dc4150f0e1bcc42d87e503e1216e20a8e5910be211437e87950cc619943ed8ecf287211fc23c8e191d120fb40a8899128f637a442d92fd1da151ee76180e124bd50e615a816125be0f2a9b4cde9151d4bf675f868f0502109422552df9cb24b7c970c1551d8d4b7e96f89918cc2199c02c8293052a0a647228e6d1da20bc45c589911ad14b7e1c1885f25a24d0c72251d7a3ae4b7c6c681cd1c31475e96f8e1901be07144048df91fca3b0c97e91d6a5bf19247638ec309d252e2885d10b039a076470c8df925bb065496ccecb0b863b1a962c2b50cc6199c147830f073a0c441c18ead1bb236340f292eea39300fc01e8e59073a37624c8ce89056a211405086eb24be38640b3847f01e64b449718e4506b60b7c1bc899124d109be3338661056209bc379866309b236247688de9232e0d5476191c923ad48e606e8ec2a2ef00fc72292e1048e45da8edc3b32a71475e26e8ebea2170c546c64fd583523a2276cc6fb0dd655040724ebd82a20472754cca705aa028a73dc4971d7d399e14b838904f538fe1958e3f064d38de0bb91609b0b034c06f8d849ba30f0419f4d7d9c6e07140e38d7c9b4f37440818da69cc3010c023832a9c9f107420b8b4a9c7f198c33382a9051d06260c480470de61bf422091db03131e540c44e379b9207646c04097806a199c3328097020a00a2719c3631c5f0afc7074e1d8cc6199c701c2ad051d36be97b821f9b5e210c10f41f183e254e243bc6f30dfa11e443b4df18c5e47da6e3c07d00fe0f2a6cdcd9b1c39215e16d88569b3738243478e329b13139c2768ec6867f198c33392a2831306249d0420188ca119c7064189830e06248b041f1951e0cfc15c81f1255608041e54a218fe6344a257d5451ce50806331833f0cce0ae414786f30dfa0804257887788e20c8a257c201258e198433181f1232e13e495d86fd0dd60bfc257910f1cce3a4c71f8751102f351c5108c30895f01cc1c5c6fd0f2a554a100c1f12576547c15c92ab234a4b1c97086610cc6465c27c84d9067e199c14783b30dfa1e5423b847f08f20fb4100838b1ca909e65f583ff188108063ca86fd07da0cfc01f820117d631041ff8e3f0526552a100c6610cc609e41008d4484f3195c30284af040309e410044af8cc630bc1af9499067a2f82100c7950dfa0fb4100838b867a443a100c03f2a9507c63758201071607c41e4835924d10e2e3c38793008a01242ef8ad883e3198c19f866705720a3c0f88e5f23a619843328da52652171472c41f1867e0ae46c488770cc2199c10083411faa07c4331833f05720a3c40b8dc70d4e0ecc3c3877f095e117c6288cf114e22ee41c6838b286624446068dcd1b360de46c148178cc2199475a932925b107c615c82011bd21b343c386f30df61e4c3bf831503e219542c088172a32176456a41f1867e07c415c8d8982ce0f2a0f8c2b9067e07c403783ca83e321dc1008de90cae0c5433383410cc60cfc15c828f1b8e1e1c3bf9433122237c422681f1036a443c6c48e129be31e1c3c987950f1a1dfc6f893671d8937c637e8795033e06d41f94d89840a07c40da8d891baa37c46fa487784021b3415c834b224912be9628d9e84031bcc37587670b521bf47458201079249a2100c2b9067e0f2c33086650d9a1bcca7384af0f260ae437587670b521bf474591250cc60cfc333828f06460c946d095190e921e1c3ca877f00de051c488816712364b1c6ed8e0310ee38bc2268201018a48e2717c6fd0f2a110488083f290ef1bf4379832501ca4b7c37986fd0646104c22083e30372184432283291b6638bc7308e7b1db20364237829510ed380e37e86f31d161bacaaa82fe9b8f1bcc37e86eb0696) (ReplayFast.packedGroup 6 0x2a3a041c11d0cc207745ba84a716bd015e02b8cb70239015e0258d57034e04746bb85c11ae9012e02d811d01b2034c65380571ae2353422e83111af635746d38d6d091a1a3c0258d530106355408081c5097a160c9664083823a369c6b6848d012e3f946a88d7903a24cb4490404b81b2015c6538d7108ba35ec0698d4d062235746d38d6d0d1e020c02192f50095020e08e86610cc600dc0418af68097015c06c8ca701a635341888d5d1ae211746bd8da71ada1a3c37e87950cc635540258d6507e6112c1e783151acd020e3378d5a8097012c01a83c500ae036465380d31a9a0c446ae8d7108ba35ec6d38d6d0d1e0474330866305e2356c3378083040e11cc5bf821d19d9020e6aa86610cc6359c0e480c516fd012e06c80571aaa329c0698d4d062235746b8845d1af6369c6b6868f008604743c386f30dfa1e54330866304460bc46ad866f00962bdc18a91611ace0fd40e4844b16fe082409a87eb10c631ba025c05701b2329c0698d4d062235746ad8247023a35c422e8d7b1aa203fc6d38d6d0d1e1234025805b0062020c00588ad0979088e10d81b680af329c07080cf023a1274330866700662e2c6ec887313223924021808f06223a4c72e8999044637ec02b83c5062a36e4758837908a2072489942238cce19845c58e49023a127437d86eb255a36e45c682d529da02ca02bc0e11bb23774653811d10e612744c88e931bf6071402b8bf710860c541118eb080af03846ec8ca710e6010c019808f22c203ec1888e5d00ae04941c6888e933303846ec811d0cce329c3308b8b1c9221cc1888e5d048e010c019808f22c203ec24e899100ae214c42c882d133237746ed888e93333a4c01983c5133236e26edc059071a498a6eccca71b6b11745474da78ade3616331866526bd117627c845c844711441114ca781be1e4c3ca8d85194e010c047803322c2369c0918db51cee067c0d881149b6b037c08e85c11ce5369e0218033011e45846d38117023a363624e84ae911f0c54758433f911e0cfc6ed4d89857246921e2c045078935a62348ea0994f037c06c8d5e91bf05640a58de0911f010401f8e5a90e70384979487185724492431c42503e105d60ba8e3690b71bf419348218f0e1984331877f0b46465c3e0445d8cc2198c3b09112867f0e7419f411d823a2a3c330866526510cce20087d4823b3b1c4318e1902b2216c1998df910e2117408e8dd9104204049a4411d823a3fec6da4871823a36d44318e191ad203644388ffb1bb121c61998df910c64c7c70c43339d8e218c70c8159023a36d404b8199032e36347448d6901a60ccc04280a31462211492f445d823a36d401a845c90b7218c42d865690c7216c765811d1b6a06943e98e8888bb11740e38dd91b1a0114954485b823a36d40d38e1910b60564763485b823a36d40d38e19036235a40cd8df903663a2419992e71462211406c925e90571e1c3c98825808a01242ef45738086484a22ec11d1b6a07140e68df9012e36321e2c10322c10ce60a683891cce0eec431888e812f010c04b433794624b92199c2d505be0b747228ca71cd9047608e91db1cfd09be38992728253037c7ed411d84de39b419c8e1901be054408e846f066d04761378339023a0ccc094864525b10cce70c8e6d08de0ccc6b4819f0ca10cce06f887125a2391414d833286734b7408e426fa6d204a208ec12904de28c46fc811d1ad20f1406d887125c904766fc845d025204749688e450ae60ce414d829f1cda37a47684573825203c40198ec71b12208426f8ed102c23afc15c911488bb00fc8e4833f1cb104769708fd501fe09bc415811d06f215ca19cc12906720f169b48e6c867338640a88df9005a037c406882306723f446c64339805a38640a880df1bf200cc09481170f261e5433386650086023c014811525823b3c0e5846f217d04a61378855005a04a472c803f104a11747368295078a38640a88ec30ea2216c406887308de0ce21e2c45d1cda09bc42a81291cb2209451883c51ad206a40d58e890fa63b2a1e2c0a110e24b940558df9078a065476548718cc2199c16a82db249a391222ec26f10aa04a472c8825146211746c688df1ad2021473d8e1901460b5465388711c8939ee22e8d8d11be35a4042826f10aa04a472c8825007e216c518802d02a23aa47228293101a211c11081d31d5a070c88581c71bb24efc6fc48df88ba3634137885502523964412803f10b600b433086671716391414988df033a37e404581a91c3205440e3880d104602da46fc6670cc22e2c722845d056a04a472c826f10aa20ac37986fd1d120de45c682d511be02446fc80ff023a05440a48e191bb211fc48c832a91bf1bec37593c10a86067c0d58df91c3203fc75e445d84de20ac02192d11c8a117470c815111be00cc047916101f62644744899986f204724c8c6fb0dd60bdc0da854301c9237e01681291cb209bc42a882525a23914149885b007e117470c8151101a211c5188d6913223a2423c899905aa237c90e83c503423b2a4ccce45052603a415a831506b63ab48bb8ded03e210a420f912c88bb09bc42a81291cb2391422e8d6910e321c4744899185be2e32438cd6904de21540948e59104a28c40c981ad1bf23b2c1e2932088bb06a476c845d1d11209676186610cce038c06b80dd01c239b46c68d691c32))) (q (q (ReplayFast.packedGroup 6 0x1b40068011002601c4039873b0692018ca6486ef0de203349ab92a7064a133c2189315051d2486253860d12e500de01b879b124115d64c88afd0aea2a524c8c0390176018c38e8a8893131fb434249798bfe25c22dfc7a106be213c2df838092e325c434280392a6235ac05d8063132e297438e8a470c1a129c4b989c892eb10942008e3292e747bc67390d492e31fbc3424687885a10342434037806e00e449080bb0d0e1c8c4da496d945e2bf4555842d06924c5435d83270ade1da24b4c7a70d761ef2490c9211355259e95990d4926f196472b42dd85ba4132490cd6b15f907860f081d91f9923867b081dd1e6d21ce7fc8f571f851a164398684911f1d14a8748738e8a543ca70887311c2223c89c8abc911f1e943a287e5082a298c01c91391d9a223c4b38a39144635ac05d8d8b0af6534a447c97507f6182444748e190e61e943a287e5082a298ca7090fd12d2295c5358a1b1ad605b430491b5132d21ce87e91390fe62942431d03b27e23e42342c9eb10c61a14580887315e21844470928315a92386130840902d6061451f8361057e535c70d487390c6098438c84090c121f5449e86f521aa47d454c8035006e18547ca85c520c51a164f588630e32102416a8011006e00e405d879b285a1a1458986ef0e421ae454c8b0b0c1a196c3f987290faa29c449e8935231221cc578850120ee1c3c0b590c1147d21ce9ab8ad490c7556458989b90bfe1fcc53845ff88220bf22bdc7110e3226aa269c7191c5d12362ff848d0af6185c269482f93a218644ec457b8bfe123409d84470c2e032c2bd46538c2a372a269c7b702761774a2a879711c11236246808109a6185c224865314f91e163e883fd1ab1194e3298acf0fda2b52329c0330072512c3299517157915d6390857489a7123404084d30072185c2248ad50fda02ec56746538f0a2b522bac79b288d134e2ff848d0102004c30b857509a6194c41780cb29ba13f430b857d0b0e2af45618ac90c0e129c38992730d5236ec567482f8ca6185c224848d01022b5455e87858c322a82329c617091a02042ff85750026134ca7e8aa115862b2427f84a70e26194c6b589a10f0a4f9c47890d513a51e1615d82bf2852289a329cac915862a8428e80390b561b445678589197915d622380130c2e1ed492c874121760a349c4857501964e048c7832105861d841ad87850782379a2ffc48d0102185c22486530bfe26344ba940b12ea4a044b689671d6e05ac4b187db0d1d17fe329848d0102185c22493110bfe03344319281105e29dc30f8a9890c72a8430f8ad4905f185c417861f281618445118f0d084e05ac4e8868f86c2183438b868e905f185c22489eb26ae502c30887030dee28fc786836102d6183438b83ff0faa24d487483df07b60afc20a841913720c9c19e8a708bff194c2899357105e194c24680810bfe185c2248ad4905f1234040865310c620bc53e4863806600e449b45ff8a26185c30885ff29ea05ac513842710c6268430691b490c735ac3f68ace905f49bc32947eb894e43523f1c3c109111a3e1ff8e0b07b50bf619e82fc8ca71234040861708924c44989868f0fd620bc431861d0c2e112430d8ab70c12194c9028a3f02da21cc3f18a7108320fec447d415218e24d491547e38892461c58587e316261ca42248a3f0cb608fc30a8a9921de140490588e50e1e26e2439c035007240247c485c52015194e304844902d6063460c82cd24f60fdc20781931372456c32989350b2a462483b8a9890c7185c224848d01021fac4c6861912e21fbc4b487e30fda260a417c9750c3a2b523f5c61708922bc44bc861f154a112457887ef0fda295c57487e38b3631d2347c48d0102185c22484310fc610c424680810d1e185c22489890c362adc224843b147e10c45388033007227ac9fc8a990b2a18542a247e395e21fbc52b468f8c3a1fbc4b4448d8c2e11240228049091a176c56c457b8462085a2a3c04700861c0c37b832a891b011c02180450c2e112424685470ae6111c19083a7042e11fc5f6457392ee187c55145478092011c02286170f6e178c3cb85b10762111c2a3861d0c3e2a9a2a3c9730c3225ea246c049008e010c02286170e8e43b42898fd90656111c2ed848c8a4b012402285da891b25dc30e8abe879f03ac1e7445189de53420c3c18706da4e821e7c4f10ade16aa1e2d267105e4c12178c1df25ed088e0dc81bb05f602ca10ec7132521020e3c386f30fc607c408e849d284e1f6c6e18ee680af015c041804b034606bc0d88e130fa638aa041c057043a06ac08e80831b7a171c7724083823a020c2e08dc0843b012c0fcce250106367a04bc0330cce19942b940838b8a047202bc7870f26198c33280570bbe177431591c309a1015e02b80db01a2012c08e821d0446025c0fc80831b92192c2e08de483f304743318e251b2a39cc325845d06223b9477585251a05025e08e849d0df61bac2a5864b1b6a3832041c0db01a2012c08e86610cc6020c6c08e0d08ba0c446cd8d03094e34ba041c11d0f0e1bcc324864b0fc607c42e08eed0fb63ae46cc81f9023a020c2e280971b81020e08e80830b823802111c21d00ae034406e804b023a127437986fb0dd6151c7108ddd1b2208c417886471dc215ec11142f19db604742e08ede8447033c04191011bf508763318665264e) (ReplayFast.packedGroup 6 0x1b1458487ef0ab62982165c02b00622af45828597151a1c5c1658ae10c16140429888b111ea2b2457a82e58e361b142de42cb8b2e2a3438b82e5005e00c401682cb0faa24ec465887d0b961ddc1c089e08b2f2af4582859715862b845638719287a26ba563cacf157a2c1439c8031023a2b0c570911705760b94015802f005a1f5449e893b126a21b446590e905d2172c4d78777158e461486b907908952b3e56182cb15c12b0e1728abd160a18242d79405119624ec7698af50d8a467a172cabd160a1ce4018811d15862b8417289af0b3e2a348ae8ace8b3f18242d79405119a22cc01580310e2e46c2172cac315c218242d79405119a21b44598abd160a00c408e802b005e1c6420091b108962a343e6859f26de0cb415d82e4959f112c1ff89e0959300bc0188674859718143e58abd160a256c3068a8d0e3a0b2a561cac9158626ba564cabd160a00c408e91850e3e112c1fd8a6106a62af46d08b0495870fdc4ad840114ae112a55ec7ed1c4e2c220bac175080a0fec5f7417598f60ffc5ff400d801a05d20c4c00d03112ade0069366871700341c54ab1801a377a555c00d1d052a9e00694328fd300343f4422b801a08aa552c00d22992a8600691c0953300346494945801a251254ac00d22c50b4e00682d2951300349ea4a83801a503253ec00d2735132e00684ca94ef00349d34a71801a4eb2535c00d22090b2e00682ca94bb00349cc4a57801a3aba528c00d239d291e0068e38947f00349bd4a39801a390a517c00d21e5289e00692928ef300343bc4a23801a3b0250dc00d2479282e0069142940300348cc49df801a277a4fdc00d1d1d27de0068ec493e7003475948f7801a23da48ec00d1239244e006891286af00341ab49eb801a45ea287c00d0a1d2796006916093b3003488e49d3801a44524e8c00d13e500a600680288103003404049cf801a43e204ec09d0a35272638c8bac938701fc29f930704d612d24dfc62b2995099614d826492eb1c644ba4339852e0ce23bac3ff0ee926e6389942a8f5f055c7c042d78db20b5a386c62d0f5d18f638a870c818f18f406349b58f9a313a3c2c2bf0f0926ae1fe953c867711a419d43338e320cca4d2c41f1c9d208627c882093431ccc844499f8e2653624cdc71321b126661fe92ce932f1c4c9da47e383ae1f8a09bc0eb026d264e26d931693230a4c9a144458f4a11124c7c5b32925262606894fa93071844a7a497986a6102c9c944bf89c212fa428c79f10a11c361fc927c8a6f1bbc97444978e1a4fda1adc69d092d024e07893c10a6e0d6c049929a8aeb14842ba497192e20fec2038b1a92e32cfc2008b1c92db0cf4a774965801a1bf4aa746e38dca1b8c2d7947c92c7071c7a149618e7651fc1a486f11d1522460e981e51f8d20ee3bd87810bbd20be02480450b62246a3f1c043008a074c0e78f448f670124021903f1ec2154c81e46a59b2649d48b446858b2e1c742848543093a04748c845d5a21a1e9c35d92b11c763ba21e2c24707890e7e0b08e4d073e04f40a185d52449178600693e30bc11a0e006889085d703a406685090619099616d82eb00120992329c1c5024d178e07e9382876f054c1bb83b68b7f00ac06e880a8adf0ac494692a4826f15bc06640c7801a1d1c3d984cd0d4a5374063828922f63aec09b85e28af7187c5b9457581b24c82246c29707120eec41d812a866b0cf49138321227e3bf217ec161079501ce8c490e921f501c6006910522dd01be3a093b1054e1a0a036c71b0d8a434201cc00d008a31ca01bc60922064eaa01ac00d275a121a019c7352629004e30c93f4801b00cc3298685001a25e43f689b4801b00344b88685006a00dc3ce87a10f3e00e4500801315c500e6342860923de24d48c4945b13121a143cf80330ca62b3c583901b156100de01a84090066194c28e800d0d0a01bc036807100e6262457485750b5e182432c897304c247bc49d893510fa24dc8c485bf06c2282c51c848d289a481201ac0330ca61a143f689e480671a1401a80330fda15ec031803708120cd44f24037806a00cc2bd806307ee25c417e8d9311c61a1401c87a10fda16bc01b898f0bff0d7c49b4335806a00cc2bd806307ee25c417e8349066a10244e1823f0d0d15ee3428035006600e43d087ed152a35ac4cd89cf06be102436a401388620f040094039806600d434287ed007227dc50589bf00c635ac2048992807300cc01a89710072018c4ca8a9480c7182438b91031b2500e64b883c108620fdc17e935909060cd41a48a388067003434280330fda2ba201ac6850fda01c4037806d00e6123400689710d0a00d45748a95141640ac30e86190e2e260c55894c5274a26d44ba8179147100d6038806f00da01cc246861712e21a1401c873b1ad602ec1a480630af61bbc01985af0c12187430c85ff006a27eca1089648bff018c3778d6b12c250844cf40358d0a1e84378897112ea00d41af91ef127624dc8f6896d15ed00d64e1800d12e21a1421692a7105e032c4b140339ad600e405d800d00de01b403880731506269456e860d094e25cc4ec400d8d0a1fb40064013987a1f02008c34908621f8a006c9710d0a00d401985ff235e08fc30881b9038205ac0bd83f7001a27944da8a3913060d8415f842707be1a3c87494750ae900364b8823f006a00cc30881b902f6)) (q (ReplayFast.packedGroup 6 0x23cc001800507ee0fec34889d6800b001449d88cb280a16b43f78051157644e457740518c2232ec2de81af1f260b8453d84b9153d00163ea87f30fde1c5c4eb86c90d25000e028805500a600bc018802d080a14b444c893b1da61f543f986d911fe0e0443f88812376233c2e694050bca1dbc46d88d310ca23b445286b5000a000c48a895310f5000e202800300a646cc13d48ff880a14b449d87d50e2e1fbc3f991ef06ba0d841af88ff122914b6017802d0a59254e2028983030a502c54f84b914f64f2c3f78ad2922b28ac512861105c24a0499281ae91ff23fc4ff8ae7124e2bba47fc693030a517c9e589b691e7255452a89c711fe28644c18a5714960fdc25c88f291ff0ffc4d7887d12763b4c3ea8a4f14b61c2c3d48e3b14d11a5e34b8a550c1a23ce5229281149d1a5e34b887b8fe61fbc5738aef24f22aea34bc87b0fde1fcc34b487b8fde1b2694087f30d92544456946c9911e2c4234bc60d0d272a5ca888a928d23254c52b89c089731c5c4ad915f0fa9001600280550d261a5c39884b88b7b4a04a718ad28ab318242cb8e1722b506be01881af2115107e71d82e52a0e1e743d58a75152e27d420f83508a271c7c2ac8aa70b79125e47988d687a7462c88f836d13d50dfe3d2862722fd013e027803107a6144c348823908722bfc4af879b0d921b2c56987a90c5e1f044f4860f0ca219544ac83c9156a18145088a6b06be2a5c1bf93dd092d1b2621c86c88d231a4487e8aff0f361b262c78ad28d23144c34890fd15fd1a4635382cb0e521e6c87e89870d922ad434888ff10f6245461c8a10922b24541bf896a8d232b4c3d487c1078228443d189150d220dfc25b887905c24624a088aee8d9343f4364895686ff00bc01683b306fe27a24abc79b12ae25ae3e087a915a5255e4af8a01139e167432a862b15a524561af89e891f71e8c1f04513a1fa2bfc4c08b1087a70b2c027891511f60f4c30b85130c1e0b944b5460f8f361ea43de87c10d921b2c1e083c90c1e01244ab89d28c1f1ea42ed90d324ee00e2289ca9f0f5238ec30743d38596013c48a88fb07a6144a307c7ed155d144e3f68981155d0f4e165804f122a23ec17283d30fda2a4c2cf8ae70a264d5c56643d385ca0b2c397879f0cb61c843f6860f15ce16bc24186091192232c8c490c5109e24ec864942f0fba0d7436b816b07a610543ea9515146d183e2ca862523ba183c94c8191287d25ae3f68acc92af28048d048fb95521cbc4ab896b140625f44a488cb11f6120c25b8adb05c22b024bec7ed21ea2bec4be859b0472207a4b5c9db13522b6c312896a9353167c24186090fda2a1c4658afb291224ec8f789a892d70f045608031005a4d8c4d88e851ff63eba4acc7ab07821f043c187c504721df41d58a2f0ca9255e30b895715b618744be82390caa16542cf8a8692af144c9ab8ac0922b013c165896b122a187c30c8ac112fa18ec56d4915922a2824501872f0f3e255c56d895911f625224acc9590fba47f4212897d0a5628b247dc72f0f3e00bc016887d12021a4435387c5076623ec4ed49159412280c3cf865b096e2b0417089db15b60d7c30c85af122a36fa504ca1f141212dc56082e112ae2b6a50fc61f0c322b044be938d15b528261e0872f0f3e1f1435389db0d2223fc8b3887b1b7e26bc56d922d145925ae4b582ca93c3089c450884c92d725ac3f68acd13031b14a45496b8f361ea43e08e3b0f7a0ecc1e086a70fda1cbc3cf865b005e00b450489e306be0dfc43f887923764314427869123fa16b425b950b1301255e24191071b7d14ae2178a7685c31ea49f4404f85c20b2c3898ac911f222d446788f111fa00ac018860d0a6214ac4ad86dd009e014402a8053006200b45d385cb0bca1dbc46c88c525f61644354869091f70d7c1bf486f87920f1c5008a6b0cad120e304859685c31c4456488f5127623c486282cb21fa0b844ab8a970f3e1cbc4378a8109060fdc769860511f61f744f0896b084e28e450f49e18c52278247dd0fd152e185c47d896b13c308e4328448390de2a0487e8a970e5e1e7c4ab8711159223c486287ed15260d24a52896b0906187c47d8a7b14ea2a644df48fb8c3e29ec31b8a7490df43f454b872f0f3e1c4456488f1218a21bc1fb88fb0fda2a4a47dd0fd152e0d24a52896b0c3a120e87a87dd13ea10541e0848290df1c4456488f51276182476942e1a1fa278417091e7136e10244f442e18e222b2447d886f005600bc8f3823f136e0b84174832d057e1a1c51e49e1a9621c4456488f512761fb44f08ed314c218245734a61a5022b324f0c9e123ce26ca4f0c40913c526be017802d07fe521a0d7c02b006200b479681af1f59165e2d794048ab70e046f182e88a5b232c43e94050eee0e02165c2cb160a1fcc3f68a6121fa2c22165c52d0b2e2af429687d30ab60b2c556895b29622a324adc02b00624f0a2adcabd0ab622c22cbca61080a2782296cabd0b2e256c2968a610fde2c2439b950f0c122b82296c02b005e14b44d782e9057e112ca588a8d0c1646bc570495b90d6156e47a855a8a5b0b2c556895b0e3e2b0c57a8ac911f222d4a3f802b0062161c2d1852d15192b0e1a9806d0d8a09ac3b48a5107921f1255ec7110e321c5c57a89af151a541c36294a916120d4c3f78a608b2f1f5449e86f50ab72b2457a871b2a0e) (q (ReplayFast.packedGroup 6 0x71c0e28f2e94233dfc0ec8f32891b078424681d3039e3cd2504cf5b112240ca501d01d1ea63d9a500cb3f084a2d6a4d9c4f5136527fe3f687f314e527d611d823d010126ce07889b28187030c07c446588ca3a924f1c741282505260a8814893b73cc47c381cd1ef90b3e1678ec90649275e06a8f5a939b14fc92b49c7809213bc040414982aa05247e449c1829605647c149b3a6224d2a4d8c1fd1e1d26be391879b21bd19fe33f84b491c3055c92347d9839e073479583151ded1e161b083fd0f0a52146c147359eaa3fdc0ec8fc0891b3eec7fc81cd1e9507860f081df0392076c79b41e190e6071c0e28f3c839712340f081c503963d12246c48d03c22382246cf471f6e079c7ff414d829a1232369c6510c9a1a4e0b380f50d0514b616186610e461c1225cc61d0c12018c3ec84b9100a24fc4a687d51da6114436987dd0f3a14b43498cdf0d7a33b2296c7ed0a5a47ec677452d8a5a330c35e8cc68a5b1cd435d8832897318743ec87ed00c616bc3049111231a17b40b5816d0dae1b743ea8935218a114487a852d0972335a296c7ed136226bc3498cc90a5a112a4d8cc7f19c214b466149afa036385466544b9897231146238e15189912e6902844b097231f23ecc7d90cd21fb421384290c3a070c4d980bf190e4d64902816b135a26ba3ecc61d0fb21b541ae87ed084e10a420a80630c12070c4e089b1127a24d437a9189222246340b589c7240230ca4e3c73b240a31ec6418c7d0e3a20cc30a8a35234e1a9c5d0849d27d926c63ea8ed31361270630480bf19de321c9028ed302d651aa4d9c79b0852187403186090b5e01b43628259256226cc38c915b127a24d443691890bda1b943de82e30f560cb4a548c42936753a45d649b18e0e331c8e58cef0b460d048cd49af935e103c5da8bb70d7a2ec24d7cc8718fe1af464149ad8c1250bc8a3915a9353093c136457f8df61bcc2bf46a38cfa4ad43518798933b03dc3b084f90b55143e1268313008e13dc33e8ee905da143c9864989a44a4a220f0c1c703c10dbe00f836e930f048c2f581c5039a3d3a4c1c36106c62faa4bec7a10f3e31924b5c96b1df6038477c496b81ba03647c64967808a011c1d3436f803a0dba307c62b0c1d257e281914a92bb011c156808084a3094413942dd8b3a166404042d985ba0b6416f8f1885bb0b74788491387fa244a4adc61916d1255e8468fa90b8a426a4aacd0f084a315a4a9c379172d24de0fd81b692471bc43748e60922f0a9c13a83430645244e1b08dc5270a1a9c44d88990f8a1bd443e83b312cd23ce39987dd08a21e8463248818cde139c91f4779986a0d7c5f7452b97ea0d7c61d433998820d7c5fe431b848e0ce2121c31b0ad21c1211ac52b046a2e942168242846b23cc4408bdf0fde2ed411a82430ef210c45cd4779848610543bc423597ba22043f68bde846708cc11a8aa6910718440c2891307e9090e121888117be14ac11f87ed00222f72295c88117be1fbc5da424391022f7c12187ed17b9090e4418bb5173622045ef89ad0482090c21287db08522e9459194b10a5652945e08bd711ff0fdc031424391062ed48e68b9b11062ed447f8ba5135a0f1c1e48b9314a20d7c1218b9b11062ed44408bdf0f4226b42068a5717ae299c36a424391062ed41fb90c28483090c1208a27154e169c94a49158b52169c4e787c50ec2122247fcb9b11062ed4479877891a305ac347477991a2185c1b1888117be1e844d6823f294e2f0430690f117a216bc3bc935717ad23ce1ff8b9291a30d8c4408bdf0f421b545eb88d1128e1f7436f86d32962383c3068bc091a30d8c4408bdf0f42225ca3c8923238e181430685ad02d643745e0488391021fbc5ef4881a29e18b45e8487b854235a21fcc36107f20f623dfc27722f11dde03a83ca8edf1aa43e84751894e44bc91046db8c4a29f2164c411036d05de05682c902ed1b261b0893686af0d5c3be46bf8c12183466246a389ee124c25841098c02042409040db8056036c40745938ea2038c2c9469b829e4d2234bc6dd0db651f2349c7ef0fda33ca348c6610f361e62342c72321a11736016815101be200205ec557017916f606894091311165e3d386b90f361efa2c2c77707b5156621a822f090912e62a786bb1b6e30da228c72f0b090dce32c837906e64edc33a431988a20c642ec44ab8c12140c01b93cd0db24de220fd30901650a1614286bf21cd05de0bb891686af0eac1ab41af8d364432027c6c50ec5000e0278003035e167c5228483119a1bd420f8a5b149e1e6c4aa86bd14d21fb4537858f0c5a1b2c4e8441f805e00c43888674835f1fcc0d784ab0d4e107c3f784b88a5b185434244b98b3e156451a85970972389c29645978a0600bc30485af0b2e233446486f5231219cc2f68aff0c2e08b225cc4b91339156654b927914f5107e3f981af083d12ae3f981af0956107e20f8afa89571fcc0d794e9095514b64db84b9880e1562255c59f150e107e3888ac911f2233c24141af8b3e06bc20289e30d8a53a44e641af8b3e1e6c0d78615083e14b425586c5097114b601586090ab2165c4d988d10162220c4f18f27135e103c51b44b9a7ae52a448e87c4883f01a4033895d0d8a38ec99c87c4835f2a4c30485af083d015607885aa80a7536c327405185620f2a002c5a90d45000e165804f0d2e) (ReplayFast.packedGroup 6 0x1fb43f7857c99df1ef436987c099cf1dfc3c387c108e2020a66fce25029e3722664c03f007a373a656c29b052a38d25fcc20b027d2b869538ae08eaf1d5c5fc4a698f964462516c7cd07d629a2451c71b253d137626e84bb114616420e4ccad039228b47e04cbd9ed6408a65bcfb9039a3d220e4c1cf03923ee2656d02d1fae071480144db89b6139476a4ca79352456413a4593918e164a64ec0eb29fd324e22082cd238931ce29f932498cb166c3264c579962186464f4c4f8f5224a42ef453984a65102248c5390921311e2ee8c3d0f2e288a4e0c7970bbd0f9e3e683e6829327040a442fb85de0bec3824c458b6a0db408a4a1b8bb6012450d4c3d8ef61e042ee4c3b8042134261bc11d1b8217147724c3389b6137c85545f7827604c41e54149829217dc0a78f7e97eb30cc5fa90b309ce429a619c4e918652fae3db8bea9867138c27590ac97eb139427690a897df00f401d8f3a97d704ec91d915097cf4ad41f94bdf93a6177a3bbc4e90bc90d5e03b87768317062c1ab47b5857e4f9a027c71b009d132666d8619199d0866220821885171ed4a1b930b09920a2a5eec7ef17b91b0e5538768843318a410c46c18f4e1ae4735463f8cb218fa261c73f09861b04a0f428385061b0c9d74bdd8fda33825ebce070bc92f463f78cc497831fbc6404bb58fde31225d6c4a7174f1cec38f834125621d9c353858704dd2e963f78cc097471fbc6614ba18fe63222550c7ed24652a5624a809c8b0b16149f049678b1a02ec3628027095a18d66e387c48313062422086350a8e2a822c6c6c500da09b43e243578312061c220919105a20d5a28cc0d70b1a490a28bc949128e516490343578a32145c2a380288433062c10c8a9484671eac21983c10f821f144b387830d9a08cc1ab4b9b8e760d049cf4a13842a2464108446b88d6284a290cf0b0a42414a530c36314c11bde37786f70ec52a6654c90969727486c8f74b8da54e466a2fbc9c102923e3a089c1130bed077e0ef8f751fd2076480341df83be3d3c0ed8f42971731fc1ff8c0296332c641fd840516512dfe58e840916552dd627a9396950f15a43af830c946f28dc5434b73811e0a1c0144b6389ee2572599c7bb26612c8e0e381c51e752c6659583ff167d28de2048a3696170d243434add9eee3fac0e69036959b2c2ca94452b959a14aa53acadd14ea40d2589c55321212c464e7848a96173e942e085c31f45138627684e121612c2658280bf23d62e22582c0bf084a2c12583cba908122fea582c42916910d9e1b383ac812303c40484b0187821f12560c2cd085a4d521dfc719158103e605780f8877b0efc1de808095ff08d42538bac95fb0afc3b843d787ae395a57dcaa70f79220614f888095ef1f2c8ca4af581e2107a578c7ab1c752af63668abc95df1c7c8be4ae9885e084a573c737273d077e0ef81e51f7d2b8e27084e721492b8639d91730ec92b7656e81cf039a3dd256ecfe903a63d0a2beccef094e332a1f2c043009215f2145c28b00510d2e1b683e512890d161a2834b0101281e503906f08da408256dc36109552b566868bdb18522b3e4908d3e935f1ae44d74acd86c60d845f34ac9991e2e8c656892117e92b1e0318b5d16c62b0e38893f495831c4411a4abd8d8a3f74553450b8a1615221b7c36f0a35131e263802895771e0caa6450b8a164f62395c30b062e1c120ead04303aa3fcc0e68f788ca71cac3948b86824f229425e4007908621145fb8a31000e049a0a8c1010ca502e60a880b894b73e7481849838842296a0e5c16b03950bd63ae82f48673260c19c40bd81ae02f24b6c41112d9194e0a586528af718642bd43b7853a0eda55ac29324a52abe0fd950094df1bcc53749c182a22702556c29325fd09b6158826c92cb1e544b2426b8d9609aa4c7c511131d2aa63898c9c9083170c4204a8980462a2254fc73b295502e606c80b8947f1c0c51f41d583a207547a14a73808229ca342c0d301be3da228ac0d301b23bc204fc515013d09ae135868488cb00b4716446388ca118a54cd08f0a423ca23efc501006d118e2318ea487d31f7c1f44a9388ce3daa2fbc5f71dc52a3620881c0950f2c642008b2893ef1dfc3ca879313ed2a066be8d7e93af06ec0dc80b108251ba637494cc90e721cc4eb4a7b8802112a231c46708c64062534c7e10e09280e3a2938e8dff1bfc50181c7038a3cfa4c3c60d0c122d824b1cfd320f640022f5ca69130e258c2f54a7798862eb4a4e8c7a94eb3f2c0f28f5e812302440594a73807a3fba2a1c6eb0df6150a537c6fd1c7d28d63ca879314690506081814094d3261c7df43c59f32412c800906d078a4192182c6eb0dfa0c12533d10d075d298615f92da84e7196432d8d44849f093c139441b934a2ccc20d8b3c94b7109c6b94a55a6264c440c64a4f8e8a0c92525d055212e19bc8434a3787fe2c6a17bc1b905ee06ea42dc01f146d0e561ca885b0f3129160e781cd1ee5123601093c687d30fa43cc41e1891a078251bc023031928d608a89e48ccb19946c74a2d83b63fda512c03d1449280e7a681cd1f7922467a088911fcd21ce06f8a0283c321cc0f08f4703ca3eda4ebca0301c6275a515c1810051289601f803b1e71287e42a82668cf300f433c4a19808e0aa40404a1180763d0a4edca1113b519e601d8f3685eb0bd433c4a119422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe364bc835308160b1c5f3848a871734342c48d20867f2d643f78b88860b32842c48c9686071e0c6b74301a5aa32e2127c24f16cd0a4e5c482838fe62d6a127d2d51705080600487bb073d07e60e481f18fde1fb466541c9944233320cfc04316e506761208914826b025424841258e820a0a08ec53516e9045630390b8812f093c48b4083805e2202038c61500e101e6093880080af100426940098efe1e1c3de80091056015c410808280af015c08e849d001220ac2a1808280af002441586150105002602b80090f0e1dfc04b87bc80af1e1c3bf87c10f0e1dfc3de800915621b3403c82b9023a127408a854300ae08fc0929503026a4b441824135801208fc02b838b03460644056813519bd0496004823f022a015c1c586eb0dfa0494181811d106e3a642e08e9e824b002411f8057022a1e1c3bf87bd05724b4408e849d0a861e340b387870de61e4c37e86eb0efe0bfc1e580e5072a0c9208ac7870efe1ef415c8009022a11fc55886cd2a06015c0d592e2822b015c37580090dfa069c1c581ab047e337c181883680af2a3c00480570f0e1dfc04bc6930f81015e54787870efe1f0400481a5012e002423e877f01e61e1c0b38afb12120adc08a811d093a150c37981931556277c3f28056812f2a3c3c3877f012e1f0208ac1ad0011025e004955108f6059c08e849d0df61bf437592d1255e064c0d281a90c2606b476e83010826259421f805783e230dc35f87f12055012e105924080131e1c3bf87c10012025c006c165279d0026004811d093a1e1c33086eb0cc61dfc3de92b908ba0ae48cb8da10b52361401c833f0096015c963800d089e37446a68cad095d003637e80090f0e1dfc3de845d0dd6045400681c1258e0c0404b841307c627da08ac0090f0e1dfc3de92b90cc2198c8cb845d0dd6168c04b86fd0122067496382fe801b025c00487870cc21bac331877f0c8a18543de92b908ba465c6d085a926c2020c4e7800c810704743308a7f094e2b12006c7870efe1ef4379913b0dd62adcaab800d089a020a04bc7870efe1f04004809702ca1e1c33086630efe1ef495c82b9232e1b8452840978f0e1dfc3e0896b0f26047400480310f0e1e5433086eb0cc6199c3bf92d1012e06dc0dc86450f7a4ae422e82b9232e36842d48d8526c200e419f804b00ae045467381250086555c9518d2f1a9a5094712846f1ce504964f98a13150225da04bc00901e24b443c987870dfa1e5433086eb0cc61dfc3de92b908ba0ae48cb80391b42168c08a8d85012e0cfc540804b024a19140da821107e6337c17f8a36824b2a0461b8edd130e083c2ba8d2f07323872025c4db023900263c3877f0f82012c004819b0cad002623c857d00961e1c3bf87bd25a2059427186630cce3fec090805711be03ec00492a3255e3324227819f08ce08a40fc884308ee2fdc0e48125039e07146fb4125824a0804149838d1c8108069c18e5e839337341498dce833f047401888091d4228c47108deb266e355a004c6fd0f2a0fcc18283c100120e6441b81c9040100261c180570dfa1e541f983050f0e0ec40048467106e067a100c11d093a384caae8d651cc637d2004ccc900ae0474018857f15020c540048e091caa0804750457f823a00c402b880f10724cec0928dc88afb012c0d88656828337c40a0457580ae237c5408d0288cf38141498e0883f3047401882291d4221146568a311abe39c42ba8dee833f37d49808dd480972a3c23c819f03f2012c4b586550cae06dc30892c719be119c271811d00620c142be88371ba221dc01f8ea10526392c2e28da28afb1bcc37e87950dd605e41c583ed00860124033882b257615fc3b3864308ee4df48c1419f951e195c0cf865710e615f41e084770c2a482c0728a6e8afb11e466f879510e603bc37e83f30cae185441b80ad143a04d615c86f3146a04d448c938f03e104d615c811d0f0e1984375877f146a2794488891924d2460c6a28135163210843f6857c943b272c23381f89397272c50e4cdf823a3a642e28dac90e74b1c15c86f30dd61d9c955951f13a60cfc32b847909c61bf417f8cdf089e37446978d4d10e618540724d4d92d604740188ea103f134be697811c99bf1bcc375876725560ae423c83cb0dfa0bfc32b87930f0e1e343bf861501ca0e5466f4d2f995a36321cac3990729337e37986fd0649237e46f8cde9a070474018933b1c4a170471544e3823a138c2728eda93ef2adc034806707950f8e3c38795156e0f8c44a496ba5d64bc2025c11d00964b0c4b54009807e04740188809101628c4432827b1322002472493231ab521de08e8e5f0b8a369223cc6570366195c0da86551a5e047424e86fb0dd6184c0d0877f0f0e1f0443b84790dfa1e546818d4d038611e408e849d0f0e1bf43c6820b041a05244fb806723064e8c20982d51b6607e496b8dfd0b8a3672697c657036a184408e849d0df61bac30981a10efe1e1c3e0887708f2195430b87bd07ee1bf43ca8d031a5e35361fa91e49a5f0ae448c83150f0e1e3454089f712f6018c4b74d03823a1e1c3bf87bd0f8219849559183243e340a4efc7870f1a246418a89f690ef1dfc3c387c10f7a1bcc37587670cae0ae408e849d0df6184c0da89df1a5e374443b4d45823a3ad42e28db09a5f1e1c3bf87bd0cc21f04955811d255e104c9048d0383e2) (ReplayFast.packedGroup 6 0x34aa248c0c9085618541c590fd0c221242215c0c9085644e42578615243e34143d28a632236185c0318ce10e1b0fec2028bfa895f185490f84ae8a234624a088c8b282a3302257c38b095d131e1fb8930895f298c25787f3121112be3d2911b0c2e1fcc5c580628937434c278935f21d65152215d0fd01910e2e71387a50c5a1cf432a870d29b604f4869802526bd0b263df8c108507103421690c1235a4a840be8181098e449a0e4c17d1455032614181c90c222a840e486110592185468582830c0a0324658838b0f560f045808c270f821a9c1ff879b25aa34f21c5cb7b1962109c38b80bf0f420d8ca4e8bd923aa0ecc61383ff0d1e1dd4a3c86df110e251ca2190f48193072430882c916f60a0c302834d0caa103461380c9128e200c8f7920317b1032606480bf16f647f468f85990b3a273c1bec30323590b263f682838392184430a8d0d0e2e350c5be86050fe633ac1418cb3085631b41b18423293a2f6c1c586550b0e30a41ff868f0eea47e40b586e5127a24ec8ea88b310fa0ecc297837d0142045c164438b8c221854686842b18da1814322838a88571eac1e08b0118521f0435383ff0f364b5469f438b9a1a1c5c1b18423293a2f6c2088c2907fe1dd48fc86e5127a24ec69691d5116621f460483b307160df4a6f9092850718440e48d430fe633ac206849b019310ac911409f815a032404f41c98c2a181414181c9095e07c425782930e2e1fb43f78c870f7e302a257c4af0a221fb45b28c9502da109c8da8bc50d830f048ea45118fda02fc5b28c950f420f82257c4af0a22185c30e861918ea1fb45b78b770b3216741de87c50c1e1a9c1378b808a2348bc03144af8b5e144425787ed017e2c143d0836323bd12be25785118b5e18743f68d93017e47848f941c98506185428881c905261c5c280892d0e2e14045d0816d257a00da288c5110506185430286c116ce344c64b870b103f306c3dfc16d06c20ffc3ea8037126a1b94a3246c18d822d2c3d583c116621f143e083ff0d4e1e6c12746c18e2e14043d583c10f8a1f04353879b04de32e4616816d0d8109be28084a70d4a09bc30b858718e9144614186150a222d9c62e8d13192e0f841b1816d0f46341c688953f103e306c67f83ff0955144614186150c0a144414987170a021efc496ccbf19ee05b41fd80368f7f2e8434390ee8a2314445a58b3d06c616bc3df861718ea161c59883ff23f224f449d88b323da4db45c3849d094e2e0c48bc9af00dd1efe03183ff166114462888b09197e05b43478c308a23144430b8c750c361c5c28087bf02da32d401b83ff183e30b43078c248f7f2ff46558ca10c1e16642ce8cb9139e24848ea8baa8d830ffc01b451180c6144420a920b221d14466c988e50dea22cc64282799b26238c03185af067209e488791ed0d8205b428846c18d82245c3478c2d0f7e30ba48bccb908961efe3cd87230d724ee2360c5110d1e3092288ccb9141a112a141cc190506144430a81f105061444360861d05251b0628882831b2616bc3f680bf0fde0a4c46f8c0a85073064288861503921b0428085af0a221854302871705062e2405f8c3119ee186c20e8405076a0d7c69c8d2723f200dc49d81dd111247fc1c887bf1a910a0e14186170c3616bc3f98687181a31446718cd920ee05ac48b83f7081e47e45dc893b124247fc678943519e9245e3d487cd188e158c3c189110de51b0628886151b26201449f860523f21a1c618840519ed1a1e402893f11ca22cc37a88e30b5e1fcc6428c0d18a233c48f791ff0f362ee467a87230d81144660c851089371a1c24d45118d0e144248acc631a4647fc3cd889f1a49207e604862b103d1a1e3d4840d22d646b4343817d0f061e5c1818343068e24b43de83c917bd207e2ce8599099a273c9b145118c22126e206916b235a1a1c0be81810f061e2c3cb830306d60d0c1a380290f7a0f245178d8913a631d424d85110c850f3e2cd881e842308441e785da9213539466148df86be47ca457c6170c3219542cd8b5c91034d6405f443f933a10fa24bc49722d121de8fe88af1371134635d92b0850b16c42cd85a70f6e4a142ee84d102660a12439c2cd0ae920e62bd8d1490571fbc5a7431f863e090a413c5d52969085e2ed8c9d042d20861d6816912b91fc607591008013002453447e5801228b23ccc00924c11d5e00487568f2b002465343e780120f9a17dc00905f51e4e0048b328f1b0024543478780122bd23bfc00915ed1d8e0048aee869700241a5472b80121caa382c00926310b3e00482ce8487002412146fd80122622287c0090a1d1a8e00486a2883f002420f43d380120f4a1cfc009073d0bae00482ea8127002404946fb801226d2176c00905d9159600485648de70024a7c46eb80122a7a370c0091289199e00491908cc7002454446618012375a309c00928a1175e00488268aff00249c5457d80124c22186c0090619044600481108aeb002494d45438012175a083c009020d14d6004911e89c7002438244db80121e62142c28514a1134e38c8717178d12be3f68b4889231fcc66d447d8fda2dea23dc71d251511e635e8d3e88cf1fcc606445d8fe633aa21fc4770f890fcea018590867f1bc437c876285270a4c3f6833e87d323bc99e43e380121f241f4413f827e07821ccc3ff25a90e5676987ef198d)) (q (ReplayFast.packedGroup 6 0x45021acd4bb0afd09e613c826d817601b436284ad0f8a009c136426f8b4e16a42cd873b033a0d241c589cf082a4c6c1fb841126b61f143538333059e187430c88af04de2db2167c5af059e2b1c1ac844b1786527462c433389a60ce412787d529a616bc49d8d2523da318a061c1f10e7609cc30a86050c2e19145cd804f018609e4191c2d906461fbc53b42d9906e018a13cc4d304f2325c62e8bc716ce333420b88b684f3018caad830481871cec0278b9b0c2e0d24a3f87690e0e1a9c36686bb04f216bc16c8415171a121c24480e507ee273c3ea801300c6030c49d833319f50b662d78617059e0c8c16c862b06b2112c3df8c1686472cdc58f897516810b662d782c9089630d43bc9210859f09bc16787a10f3e31ba167c06304de432c11a872f14f509e61a487690d9a1a9ca3f87070e76013c5cd8279082a2e34244910f01ca273c12794d300c6030c67f427984f2325c5e38b6702da46d213cc26f04f22e0a139c1f10c2218541e883230caa166c2d382730e760b3c38f840f24520d049c89251104d0b3e257845c84e707c419186550b4e16a42cd858707a2184430a8605095e09cc4b486bb00662934092878325621f142ea91a3007210541878c3d1b2e133c383802101660b3c16c861d12b50b662d787ef2a6610fc864806311ca0b644598aff0a510b3e19483ed178e2d9c6668cff080e534a139c4af059a1cec02e86050ab20b3c20a82730e3e103c1a08243104e4e4a139c27306d71fbc4be85af06a2333a167c2cd0e7601748d187830f160dac3de8e030ec21d6c167906a84e70ca4139455980ba1ea4a2a849b02c21f149b186ed0f3109ce1f68272895f1c6c05d93970ccd124630e861910550c8e1e881f10c22185432283230e762e6c027845d95aa10ce3f7839f998a2ecc672892118090c8e32281f1064625a435d8a4d0f061da418791a2864707c4322873b009e2e6c1e8805d0c22185430285af064609cc2198643073e10543f7843f988639e466044338c2a18ac5d142738b5e09cc62e8d111a1e2f1c66687a3080e1dac60d432383e2191439d804f1736185c1e8805d0c22364c402894d0646190c1cf841507da1fbc2288c4d16ae47f466a43238c2e364c402894d000607c4322873b009e2e6c1e887490c560c8c20a83ed12fa1fbc3ee845114ca33b436f925a87db018c38b8305080a101c5cb43059b2623944598bb9060a33c21cfc2cd23461e0c3cb836b0606163c1cf8e031b8e246c61d906a86470b3439d805d23461e0c3c5836d06d61ef44f58e030eae0c8a1e8cb0b03e10e2e0ce859b0b52169c21f8b1086b31e7c228835112920cce62991ff181d0c16253948d2a09085e243848506b20f2455387bd0f060cfc1f641f1819253840f842158cb6204a0f8c61103e208546a18aa1042a07c430880c91a86085c6588605060a10cc90583c116021eac6138bd90d4e1f043c2879b1a790c166588d4318d625d4a758bd8842f1844a8d8aa0842b07c40648611042a084438587ed0c2232cc30886151a1a181421a920b07162f6c6908c290666248427f89351a7e1ed40378d40842b1844a8d82118fda11720f8c0c90c2a08541e883050422085c0f884af1a09085e2488bdd0c5e085c8b644af8c5e2562108ccbf1a26140438b84af19ee0fec03180370c2e05ac32a8d3902760842257c4911a250c163f68304893f1fcc66143058c2a0c1424f953e842f111c09d8aa5042d127e18283d1042a032428084470e161fcc64492bd006e05ac9f28ce2860b085406486150609120e30b8633222233fa182c4330e16120c24889590c2e18cc18244918866120c031861712b1120e1fb922287a3306410a43578f361ae43918e6a858305e4574840d085e4394a18421581921854302821505820d5c2418e31246e1fbc38b85010f4216bc6438363084a43c41a893d307a2335c4288bdd018e33ca241ccbf1a2631e467b83fb0b5e1c5c031841706c61f5430b90f100ae24f432a87a317c622cc2c38d4926da127425389af1a8d0d5e160821501921854302817928464e84a7b941d07ee0c0c8f88cfd06ae371c2d586550c2e16bc88185ec85831fb4302861501920854241953f0b5e1c2c3f98c5119120d8c95e82c10faa185c49e893b0caa1bd445991ed0b0e32149b68cf519e2127448b448382f2508c22093a1283a0fdc3c1878b06061ef415c83571b8e00e410986170fda1c2c0318305a7ea33fa160c6871b25085630880c90c2a1814a8d8215086a0e2c90591f119fa16bc1828483058231845ce840100250b0621282c0890730fc62b8ba917f61e848f08b92860b47c465f8d131a4e2f8c61882bf0666248449e8d4727d601bc6a442c18b5e1e841b190f106a20ffc60e421581921854302838b086a482ca8d87ed0b5e1c2c19c910f0faa24f449d893511660c1410a8cff178e140c39682bf00ae1ed43b9895500de344210ac70b0faa24ec4658483126a462449e88b30b5e14046c990770c2e05ac0b781710caa08542c380b50a52128c253849f0582196c39491ed0e1e2e7a160c50111761c2c248872d0abe010425e88a70ff2197c160890e8923307c48a87a71a490c1619c8ca11882325c18289b923da32e4037844a88571fb464b438b886a18cc93b93a50c0619540d085990ab24e1c1a180388193032490f842b0192124430886150716) (ReplayFast.packedGroup 6 0x90c2b38a4f051e009c00f85390162146a295c9110e09134e10b864e895f08342bb44ad9276232c49e88b30dea16bc3068717094e48848b4929726da46c42e4829f09d61db224fc79b0f52227a231c3fb1b7e4fd447486d9237a46ca212c6b70d020a9c9a6428ba86e012414540f9836a341c87e80f9093e341207ccc11036a341c2128c8d06c20ffc07c8b5f1c4e544467c8d0102da12aa212c1b514c6341a0dac463174608fc0088a7f084a32343f68d050fde330c1208c550f4203e45af81b519f253241f08d00836b109464687ed1a0a1fbc66180f918aa1e845af89a1128e225c0da91e9177910965d187ed1a0a29fc2168241087e067432b42338ad2199a07cd4e11a0e2e8c07c951b191903e6a708d0708c608cca708d07095a18cc67c87330c2e08c453f8c550f4210943ee8947112e548407c8bbc895b08c453f843f0ca1118e3f68d04882f118c20b8b8889231cb4403439f873e2d42241ccbf0f7e30c223cc7390b010e7e1cf8cda882f105c69c4463882e2dda21fc11503e1105e30e8d2a87a31e9488d43b58b52169c47b87c4868b0d143b443a98f060ea21cfc61d19c50ca6194883906670ca42bd861d16d1045610b921f02290c160d9871f04da05d46b091650d4909b60318ac7060a1b643888ed7192106ce41b83bf060a09b208ac417042e0ccc32a85a90b4e23dc3e28aa718320ccc32a87c50ec20c0c2d385a90b361eac71d86110c2a045413c86a7073e0ed423181b3104204bc0998328876b33c496a8ccc873f281c1b541158caa1f143b0875b12520c0c2d385a90b361eac71d86a70c22185408a839f140e118c0d98821025e04cc41c439f99ca3314640843f25a9045630a8611073e19542c38605022a187430c83b508c606cc410812f02662da21dac4c912562d3a08ac5af140e54cc2f688e5100a22cc49f83b507ee05d438b81150a520ffc603439f882620dc1df8463073e004c66083d118010dae675806319990cce3d58e3b0c8a1854302847918322e6c199411598fa045464143338c2e0efc41b87d500c624d48c490c909060ccc1b544838fde54cc25c8c090c662d4223cc7ab1c761914308861508bb2e6c22e443f87fe0fec60244178022085a1b5cb6709a6443c031881f192d0c1603187d50a2224d2139c3f7106e1c7c1a0857f0486299ca5a426d946e2b1a10bc1f1018649e430886150f4a389c116950720a2191487e8217045a185c302826d237209ca180c35f080a1b52164cb4d158e1014596427382ea2e6c56383bf0592534c645426d842e08b430b8063237208d65cd8836842f37b430291b9082a14ac5cd8ac900ae2f3a0dac71f06a6368420894a50e760b0c91492c905fd030e13982350c2a07c406181b501f2085c1e7805d0c2218149588b9b0afe1a9c36286cf0d761914528826d128610542d7833904f234dc18090f10f4631a2180c301192d09e695e8c89080a2ff2139c2350c2a07c406181b501f20f3c02e86110c0a4ac45cd857f0d9a1b3c35d86450b5202044a1826d082a0daa136d4972982146c013828e846b18540f880c3036a0f3c3088605046a343469084ff1a5a2eb423c42358c0a184430a81f1018606d407c805d256215fc36284fd046a2eb45e842358fde3392109d0a3214217147d540f986a651dc208838b09161da450283c901f22a9a0dac615046a09e40f881b5042e030c30284d3079e20dc20983390faa24f449a88b323120ccc32a85870b52169c1368273082a525c059821302d641dc9e68cfe84e7134c1398c9700ae2f1a139c5010a520c142538057197108d60618217036a09e40f883cf0c2a181441b8413046a018c13980130fde272211ac6170c32195413985a70a021c5c8fc826d006e24f449d893502d622cc46590e9155208d464d937f18bd09e60da82170c22181413c8c6d19d62f6c6598363082e015a13cc6110c0a09e2199c61700c6120a13ccbc1176a1fbc4ba8bb2836b07c406194a5298610d41a481b5079206749f786c284e72eec645897518a5085e06194f704f207c4061821702f2184430a833304e61104a1193a107ee2aec3c587bd0d4e1fbc66292d519c909ce05d827309ea09b2199cd0d17b611041688c290b1a2b3a13cc0c329ee07c4061821704f219142d48332842751b410943d1975e2484669433382f20cca13cc27903e2030c10b83cf0c2a181432a82730c2e1fbca9990c9284620141fb893f076b018c1ca427983e2030c10b81790c2a181413c86450b520cce22094232742084c55d878b12222bea182c5af046a2f3425389b9116222cc47a88cb127a48842e5895323f109e6269821702f20f3c32a861704e609e41828bc719fe0c8e20393f4860b364c03188e511c60fdc20388b311962aa411a427989a63334182806284e7013ca84937104d909be1da9498842f10bc2069445033a1e2c10b40c383e2017430886150c0a09cc0618279089a09bc1ac8b9a84df09bc3f78b5318923204a4e8bb284f309e4208838b173509e6295826f0e760d2498d8ac9064609e435387690f8a0674238838a8647015c4ba8427167109e65df823507322e42137cb7d18da2f6ca4e8cb2818709cc0f8805d0c22185430280c30caa166c137844d06b209e4248832284f3169c2cd827906521af441b833312d21aec5268c3d0f8a058498e43338f52515424d833302c2))) (q (q (ReplayFast.packedGroup 6 0xaee29c8021004e033491a4237855604941928539004204da0cec161027a4c7400e80cd297d030e08f89bf0f5201342c78781104a1f1435e80ed056a0d2406185f702c20bf452886570c2230640ce40c3809a163c3c087a90bba18bc30b85df248a047c4df86bd01da01740618a4d061e08dc3c683090aea2a540f0828f85922d8211bc7a9009a163c3c08825025b10fc32b40c3809a163c3c087a90bba18bc2ef9245023e26fc35e80ed00ba067406186ed10e5030e026858f0f021ea441292790cae3064061411f8f5201342c78781104a1f1435e80ed025a11fc079878102ce460c49582b50f06294404086f726ae047c0ce822b859a10ec0d4c3f5032649ea0cec17517a218241ca893523121444a2d8b5c825b01343e281670ed254dc2d3859b0b5219244ec8525149a23dc118855881cf01343e2816724f203b454e80e7149a1314155891d14a21da2073c04d24f203b42c78a9d0f8a039c64b812d0ed254dc2d3859b0b52192447b8c3d0ab207d40f991c4825b013493c80ed18361af468787c507660cb44d592b1178d039e026927901da163c60d8a9d0482333420286bd1a1e1c443e281670f02039c48e91830b4e24ac37b8b6728163434a698cff023f18ac260951281cf01342c787830f8a1da4a9b85a70b3616a432488f7187a15640fa81ed07e9013635d86cd01ce1b3c0d486cd13ea0134076811f0d7a342493c8d0d0d4e045432b8c1317a203b41c5840d033a104464784151b8a2efa08fc11f009a08ac0d486cd0d9e1af407689f5137e04b44578115158e1fbc32b83f707162d32096c11f0c3a1b3c0d486cd13ea26fc11586bb0d4e1af40768609022a195c0968011071606741fb8411081a1054167412d809a1af407682bb174a1fbc2d7861d17fe331c38893f52822237c1fb817526b2310a08fc04d045606a436686cf0d7a49e40768b671a1e1c444fa81150cae0aec67f94d318360fdc202838b1999013611b804d03521b3436780ed13ea047c09683510cae185c47f838a825b047c36781a90d9a27d493c80110185047e36781a90d9a27d408a86cf03521b344fa823704561af493c80ed05760d44002865701021d843aa8397023e3fec09681bb13f6518c7f29393226e52d208fc7550eb61b3c36680810d760174147841f13f606f4892811f0cc2313c0c68e6f0ccd0a3e3aa875b0ec21ea402e828f058e14d4a3787c708f50a3e16186bb00ba1e643768e9b051e4a9462743978eaa1d6c36687a90d9e020435d805d079e104ca2b87990dda0fac3e3839708f715f428d43eb80ba04cc2268358879f1d543ad87610d9a1b3c04086bb00ba103c20f86670ad21bb41cb8ffb026606e45f49172872f1ea462787c710e202740dc435185761b3436786bb0c9a19445238924845718bc11542bb8b36531a11bc6cd0d76039e17080e71cde4d5a073d2450352166c604939502be039c553404d8d9a06a436789f503520134100c1150cad013611b862f0c56185c30681a90d9a1aec35386bd24f203b402e85870b521d84322804d0402313c25b8e6f0f320aec1a88d411a7e348439887170c7d0d461a88d1b092e34721a8c4ff0e66157445c88bd12021b9c46b8d3a840312d435388f710e2273c431907108de2d4c6248ce519a233ac7cf91fc809b06a43678a5102ba08dc2e9862f00ba080432281470ec2183407686bd0d9a12d435d800310c641c47cd846f01be08a4150884706a2381c020804d0bca42c21a8c86320e211bc06f8ea11866128c852423783521b343678237187a27d432a855f0266294211bc6cd03521b3c3d4805d0f821b4c11b85b313ea06a436786bb0caa157c2cd8a5126be2772115c1a90d9a1b3c35d822b079e19544a18a50846f1ea426d85dd02c20e5c01c86f3046e085a0d4c6cd0d9e1aec35386bd24f203b402e80450086006c00a806500ce149441786170c5618bc28d847b0a1606a432486450f320aec1a8860d0bd629d41f58a5486a329e45488a8b150a1824a2d87330cb61c444af41a981da1af4353882f0a4a185c317850b24f211ec02287a90092177c3cb85ad0c561aec0d486570c0a143453c8a91150a1e7c1a88415085222544fc450d8352195c30280ed24f21af4353882f0a4a185c23d80450f5201242ef85ad0d76143420a857b2246239440286f5129a11448b48af88af72b7c5728f9f08a114360d4865701da1af4353882f0a4a185c317850b008a1ea402485df0f2e019c03280430d9a1b3c0f091a314a9142e4b7897b0d4a25fa0d4c0ed24f21af4353882f0a4a185c23d823f0fde06a223dca9d15e61a9458141a994be29643528a4881db03b411893d681db15eca7486cd0d9e03b49eb823f13ea08ec0228049255e313a076c6150352142ca7486cd0d9e168c38e86570c9a03b44fa823b2352190c55e850c8353168c8ab87a50f1e1cdca73850b045a017438e8e27146649e4828857b29d21b3436785a308f6191c4fa8437034602c40d489310e5604d42c689fd159625dc47d8a288b1b269c52c8407159915ee2bd850ba9d21b3436285a30e3a1854285458188e6104a2bdd3d729d21b3436786c5295e52c40c889f50c2a068c0d49205106e006c9948acc8aef0904a51456b940210a42118c888abf085c32845398ad64d7a147d4630bf206ea121c34105861f242bf87a526d637b411687370ece) (ReplayFast.packedGroup 6 0x151c491861286ab10545014323864637b417f8351809a2fb21a2c043008a2b743f187b286470c8c076951124fe013407c8977157e110c5cd921f0c1628a44d1949d13f90cce32c865b15f10c8e19187ef12c201345294323809a2b62182c6110cad08be00b8015008601144c281e114ea0d340c6417b845e05eca48420f80860114117842f02f2083a17fc047008651ca167c049008a1e2c4e042c58086011411894d485771e9c4f1426d81e202ca134c26d059209b420283fb057627141628268857709b420282bb04d31fcc13442bb84da0fec20289c505750b1641b83f705d60b143f4426d93960b3c1368278859f06cc1ff82cf05fe1fb464342ff87ee20dc30882eb13960b1452e862317150b3e0d983ff13961fb415d8c86858b0b14914873b24a20b3a175c6110c5208c4328413f827e06ea167c71f068252d412682fe85931fbc13c42bb906e1dfc16286da84e719ec26d426d8f4a184431387e719dd06ce0d982690fda303489c8c0284d31c34605424583e2193a0f1c1e303ba3f5a11bca09148a224211ac7170fbd07260858c5a82b31534921414d8b0605420a3c15909da4cea055c4c919c5029e27c895c80fb009c997407180e2007c163840f24ca05e40be872520c21f34175890b049a09a412282af0162147416a861503924ef47fd812102ca4c0c03e81470a8a168c3e286d10d12053405380d9015628c4422822904421ebc54940a7814e40a481285c1204d029e05382351eba3f2480b934507120a5ca0c8818846b179402f805b09ca02ac80a8fc510320e24a0c40a791b623544328a310156029c02c8f512a563cda0a6c14d046a08dc7844235846a11847918f270b823c9211acf1b04da3c7a0a6c147046a053411bcf050b823c1a0a6ca25046e053478d826d8b823c7211bcf150b823c4a0a6c297029a08dc0e68ef30b823bd211bcf011dfe3bbc01880d3284905360a68f010b823bfa11acf031e2e3c7c78487d90299072620782c7121601c430a9061004e0abc058823b13ea29ac2a28933081e08fc9ac863480e3103c05882c700e2493a0bec36d02fa462a038c40f147e454c163890b20c20abc05880710c2a08ec37481bd09520722100cc0b03670134601419d8e320c8a0bac60d23f1047e026811f033a08040d98c250f5638ec2d78609009a03b439b878f045a389c49384150c2e09b40ba912311ca22cc11a858726da301c2538d60846b18241828c02845716a41aa41b38402067408f804d01da30943d2878f045a389ca8386170366018c6078ac3182906ce11686170e6e110c304805d036608d4268827284030674026927f1849067608f819d040238ec3d580ed12ce080436292b08403013407680f924fe182402687170456018c8fc893d127622cc69988cb0c2e14042d784a7252e17241188840833b047c0ce82010f4a1e3c11686172a0e08dc0318405051e110c641428f9b26238c465950506f24a5a11bc04d01da03e2100c04d01da03e408f804d040208ae2028ce28403167c304804d00c647e419982e515ae12b4699419d809a03b41ff8361033a08041cf80f927f22de2100c60900c60dac4738b66833b0f3430480ed0f4a1e3c1168e27082a185ca83826c823f013407680750f4a1e3c7138415023e04b407c8c211a2a328c27f950706c234a402b8bad179d04b630680f8823f1e94221878e80eb34b4026c0ed0f5249e435e804d0b1e1f143c08783104a030c03a8241023e04b40ce8c3d063204547fd87690dee193415a891d0c0a24642629357035606540d6800307de09e48fc8f2112ae08045be8ceb083232ca100c935231241dc0f18b83131612b20ced2790c2e188c3248769033a09e4031845c833b059c1159182825b047c3d4804d0b1e1e04412807504821f140b380c30f061af493c80ed025a185c311862b0c921da48c1822b0c1a117495881b2825b047c3d4804d0b1e1e04412807504821f140b380c30f061af40768749187a0c6408a8ffb0ed219345fa82b5230624641c1839d035606540d683ef17364a3c41b8a991e4204b40ce8201053e1ad4482885d1322419c2e28f968403148482a419d9532292c3378520825b1f6c846411f846201d208ac04d0f8a01d40b387a90b1e1e0441285a70b3616a447b89d9149a126a03ac7a9009a163c3c0882500ea04b2073d371065501d607380750c5e188c30b89bf01861ea4026858f0f0220943e286bd01da161c2d385a9139e23dc08a87ef0b5e364c47288b326da129c6038b5511be312a08ac8f7139e1fbc66886bf16a6339443b8c4881cf1ea4026858f0f02209432a83b50abd01d63d4804d0b1e1e04412811501ce01d42d48344822b1ea4026858f0f0220942d3820081cf188c30b89bf01861ea4026858f0f0220943e286bd24f2273c47b82170cae161c30680e71a4234fc61489b9116624f4675840523f1039e95883ec81871ea4026858f0f0220943e286bd24f203b40618d0f1836039c3888115137e194432b8cff0c2e188c2d385a91a1a273c9fa84051999030e3d4804d0b1e1e0441287c50d7a49e4076811f137e030ca5987692a6e169c2d49449139e23dc10b855f219e185c317819d0bbe0a3c47b89cf2a6e1da439d8237224a0aec9e282c924a21fc40dc42c9a38a0d4416782c886a317ac4ed85c70dfd0b3e0c0844c85931134265817d1889)) (q (ReplayFast.packedGroup 6 0x344c008860901462f1c2f38173192e047c38f86090cd208fc1a98979071a368412c816b19fe19cc93a93cc82e7004430480a3178e1c4433485e707fe1efc127811f08225292051d52323dd022600891690c0e23d449d91ef22d223e446792970232267c478918920ee021c30385af2262140410e84e901ba4b9440a881d107e231c2c893bb073205ca008c6690cb2306c4f689e90a02129c30387130b5e098c30b8089133e45a4898821d01ba23c447c84e90b0e46244679077252e10fc04380ff280e20a4416883f118a206c40780a305220b5412e8275002216449dd855502e60afc403401185aa0a443a4832f002208fca81904f24da4122044cc1b0112239483b88cd252e10fca03883111ba129c2d786070b9213b42f240898e26181c25385010dea22cc910852923620a7c06e84eb05be022416b91d904910b7e2538713116646c428086070a52037437a922104c627a44f6865929e24fcc2aa85911a9e2304518843f1192232c8c4893b27561f5416f92e4887f16bc30384a7252e05542e442638e26181c253850113d227b46c986a52212541447288e3053e13b445988cb0a5246c494b80dd02aa20240308855114209249f98d4f28761aca124c24905ae098a21ec5af057e0d844cc83df1136227437a880521aa171c2f9442f8a121bea1fac61d21b50fb60b3865686df4ea42f542d9a1fa1d14a87921f0f4a44e41f6950707ea44ec31886170f9214741b7852d05b10dbe3cd8e950d2219941b743f599021fcc65843ed8e8a44ec3d2936b227218c4a87861707d90fbe323821687db2d0c64c8bf3194a328c147871729a50fae3bd935287cb44ac2e44337866e23521f0c4210be9032e1618341088e032c8e243578f4e0d5a1e9c2410cad0f3e1cb865084871c7c95886cf0d76090a0a5c43d20b504ae0a587f5025509163238396820f041c9524011802209121dec0110aed0ed600884d2875b00442af4071802201c2142c0110509032600880c883e300440f842178022085a141c01105050e5e008843e872b0044349438b8022311a1b6c01129290dae00883bc869700441a54351802227d21a2c0110da50cce008888285bb004416e424180220902191c01107a50c860088d88860b004428942ff80222562169c01110dd0b3e00885e0818f004406342c580221a0a15dc01110e108de0088aa6845f0044370420f80220b4a0f0c0110a6d07560088a828397004453e41bf802229aa0dac01114ad04860088a508103004451c406b802228ba034c011144d019e00891a480cb004451140498022282a023c01111ed0116008891c808700444f540298022449200dc01113a100660088028802f00440404015939e004600a806512ee06d411f801b003201240218045002e072c3f68ad10b36168c0198aa301f22b2c399871709fe196c560806b002228a44d189fd0802298200bc0190c8a00540328977002e06d411f801b008601140238a29084e019c0b5816d0bd62afc3f687d30f9e18945688aa30b4601ac15d898101f2268c1998afc808f00540da801b0fae00640238043235e10b416686430ae20caa033c01513aa005403289770036109c00b836107fe0f6c3f691bd15a2253c39d845127f62b2a032c015036a006c21a82ff00c9005e00a801b0032005c034859b00cb1fb456840178c2e06d411f80150086011455f8611058a06fc4bb806503a9005602480450bb606d411f8067036a005c00a862f0c460b3c0c6840d2359019e00c862f041e1914021804503c206d40338049002e0114627812108e206ea107c01b0fae0ed40268984836b006c3eb8351036a1fb453641bf8036185c1628572836b1fbc00d406b85860d0439d8e8a80d31864551406580321654306801b0a4a06d200dc06506d6487c87e801b29c253941b6401ba9c2544403480190b46166c3e48017002a006c28d818d10e6011c0218443064101a68ba80190b46166c87e87c900ce0054a88822d0c92191403481bd0dd609b2034c0150036146c2bf841280cb083c00c8067002e06fc30b80650b46165458b870b15b2188c1e789ef02420fdc20493bd1379019654e860d003206fc322820f00ce019400b801500860114034806b15b2188c315862f0b5626341a885eb16160632107c0190c9206fe2928ad882f706e423a81be80330c8c1c5801913fe29b43f78b1680330e2c1918237162e05ec00c84351309006620a823f002e005400c801b041e18e430f8733045e1f744a3916728220c14576422f808e01143ce87a1141e2b441e082cf0759083e1f2862515da185c4f3860921b610c4507417b846e0c8c11f838b13ce05ec1078ab307ca18945768609045d083e0218045130a078458b861f068a5494033806500d201ac52a862315a105ee11f8049002e005400c801b0086083c938949102f628ec31c816b15da0ffc56d423787160e5c3f6823f05762c3c11b842d0862290c50b87a307c20c145794237846e0e5455c4237847e010c02282370b12455c54e439787160124021823f076a083c93891490c220e5c2dd86170fda2ae45218af313de1c2c1ff93f4879f2ae49fa8af2876b019c032806900d61fb44c643978fda019c032806900d610d44c643958092010c2a38fde87170c8c1ca838a86db0db456843958092011431685da8717280c568843706db1fcc529436b8886) (ReplayFast.packedGroup 6 0x21f41b0800b018602a40588725079a0b0c8f382310c2a4a7466c84ab1b7e05ac30b90e113ad030e1e6800b01861c248f38c0d018b18243df40c38e22182424140a9a3ce2d6a04fc7090faa24ec43e893d10da0d8413082bf0146526402b863d2a1a0e0435586ad070e1192044c467186100660bc8188802310341be400b8022027c30385af0032022400586a7018641dc0b589032315002e044809f094e1c4c00582d50032004451e8a41018e322420880a9119a1bd44599221236209640508c85123e32fa054c09f002216bc30380890016030c83b816b003228f416a8a41018e322420884a70b96031445888b311ea24f40549220818b181c11f8aa88187129c47288e3100a1bd4465893f2442172c054c37923f1027e00580890032004464b8609013e19bc33586090152201449f87d5080a333411f9202815305f430482c70f9a1a9c0548ccd080a1f5449d887d249631741b2814b23162d9c0b58181281e00dc67f84fd05161d8c68886a91a2502a630482c70f9a1a9c90c8b67281e33fc0548d110d52344c1a994b30ec502a66158d06813f002c64b85af0112006435380110cb2027c46688c911961bd48c4893b0e2219d43ea840506e23334054884e813f16bc35385cb0e22027c33a88f111ea462449d87d5080a0dcc66680a99676486462e8b670f46503c6838d11185633fa04fc711081e16bc2e58119058e1f3454b8a9b05aa1a9c32c825b06f20dd43ea893b240e1e7406184fd0a06141c04f8cff102a1d8c0548d130d52344439f869f264a422c79181ab072d030e38887d5126a46240be840f0b5e19a49d585ed02d6185c8c5905f1a0e1f0c18c838b269e422c0fa8396813f141428387f68017006400885e7013e19b40058935273a0ffc3ea400b8022006404f800b0b5e181c33780c3018a1722061c0110032027c336866f001646246c990ef0c0e14040618529116624f406540c3803213b4008809f04be00bc061843f018b232c49d80ca8187179446988eb0c42162c2c4933f162a013456b400b8cb216bc54d866f04b619b401782590bce4e741ff87d51276232c2e585c9023604641bb84ed0186141428393470015030e1b085af109e13b42f3939d07fe1f5449d87bf0f3a22148c486a7219200dc68380c5100e1a2c6888c2b19fe1cb406140c59a0e05ac30b8b6706c20f540628c5d23fe344435082770d360e42062d3fd027642f40628a1a813f00441b080890bce027c36c86e5022a46240b7939d07fe1efc86487d516ce185c49d887d06f60ecc4b68ccd249631742238beb1a0d05be04f86e50db2022416a85af094e181c4cb922113360f9447c88b5119e14a421f80dd066e1dda04fc5af00220d8432c8115013e213a08ac0a50021032e30583ff23f102961b083ff1c35027e0088361011200642f390e9014a0ffc388939d07b21f5404f893b070e21f4aa340a5a312006432c85010e26201c25386072442266ca8290ef0ea223e427688b50a5203743a5855507e5027e2f38c5d0e224e743df8b670d4e496468886a928a6344c0658cfe811300640088659011216bc04f8a9b152e2f1c64b871504c20d841fe82bf02ee0874711950d05d20a8c0b88115014a046c40c83811332218443f887902de1bd4874884f0cea4e1425087fb10220e3c128421d87fa0d84130871510d621b447a887d127a19d41c085c723dd05c615f83fd06c2098438a85af101a200440c885d043a046412782e910d621a447a887d0d9243a41bd83df270a05c41c382510cea092c25087f684a31a34140424f822a029210ec2bf07fa0d8413087151332156c0b880a482ef16bc27684e70c120f9208ac3fd010e141c21e409f802224840448607094e1c4c2808019002226dc4dd910f013d02260bb8089081a00643538011047e0874127828f0c2e0b04593861b17aa2f346158be10d522f8c08a839707a5093e30387130faa08d449e893b02d622cc4658aa8843b05dc044823f081a004413086070fd6265c47c816b116a233c5544177802219a45e3826102ee33342068609081208fc10e9181288a0b0412883ef20ad0876206919d0c1247bc49a918916ce503c67f8409135a185c14180f882ef2f1c008840304c20064353860923de24ec43e924b18ba496468886a901f2030e0618d128113004404489211771022600c8011011226dc4dd80c78c0e129c3898501080a027e3ea8235127a24ec37a88b311964884298936d087e097c04384eb01ba3aaa044c9210021006610e80890e12004400c88f1126a1f445e386090faa54fc1ff823f2406325a00cc21d002202240638c97049e140c67f84fd0b5e1d24334865902ee31741af884f1a0e1e8c68884c322f212d44c7825d02fa0a2400c8181013d097633487270df505de3a4866906ca10ec37d907f0e4d031e127850319fe141c28286dd0dca43a447e85af152e2a6c384865906c2213c30480a307fe1dd43df8bc70faa0f7c20a8b6702ee24f40b786f50ce619c412d87f9114e127467f8d071326263c06387a30d2a317413b82ce818f341c0638d10849f093c64b9189275605ac860953e849f1c24334860901460ffc3df8bc7049e1fcca758ccc843b0874008424984f621942df421d8b5e267c30391310a02087406e84e922d223c48c4907711f2233c21f892125ca2f5c40c417383763fec1b740898112)))) (q (q (q (ReplayFast.packedGroup 6 0x358c06780e101ae271c7088d871d1a07cc928854f097500e627a80f7007106860be818905620e0c32f865b00b2394c13f885d10863fec6d5802d02063a1c1cd8e81007e3a5c0ad93751d2213d452380391c2203c4075845b1ac6361c0e9953483130e0c32f865b00b2394c13f885f10aa040c743817d02c23a5c32c8e3d155a0b540c484e909da3a44753806b057239944d982db1ac5067e42a8a310cb231cc9928d630a3a09920c4c3830cbe196c02c8e5304fe19640be8ffb10ce22844328dab005a040c7438161007e056c40580cf06421ac4753410382fa06040818daa8303171474b417d9d2e3fec6d5817d0b8a3a1a0bece7d00b2394c14b83830cbe196c13f885f10aa3fec6d581391c7a3a5c43388a101a63a9c27b867d265e009c25841398cbe19641bb8266826703646b1410f897a3a32069c65b0cb20a9427686b080b30e8c740839d1cfa3a5c1c1815b0cb6196402c8ea7054a13b435888a111da224c1dd83b908ae11547088e651ff6057c07982a91b56005c1bb8e3d054e0bcc6b185c51d0e13bc27a8e8d1d2201042df405987463a041ce8e7d074a0e841c18d4b0cbe196402c80d31cca115408784db0cf63fec71e8dab076e0ddc50f888a821f0e941d08d4b0f02043c0c480d31cca016415683a31d020e7473e8e970706056c02084df02663a44071817d1d0e124c4998e3d1ff600bc6d58377125d04ce74b84df0082056c27c8a471c22037c0be8e872792124c499851d0a7e38f442b8d62821f034c7328059055a3a5c0ad865d0cb61744746804109be12f44528ffb1b5600b42e693751c223a4427c8a4681a7034c09c813300d63a4408785d10b663a340c080d701ba361c0cf8d62821f3a5c069813300d63a442748059055a0e8c740839d1cfa0e941d083831a96197c32e865b0cb2136c7fd867b1b5638f41bb826710a62154452888b097a0edc746845713a603cc70840d380b20e8c740839d1cfa0e941d083831a96197c32c80d309b619ec7fd8e3d1b560ddc1338855111611641db40d3874a0e846a58781021e034c0c081899d1a13cc1ad40d3874a352c0698e9101c2035c7088d8703e61bf2069c2ad09f2291c70880d30622361a0c0ce9709be010402c839d1cfa056c6a5865f0cb205f4743850f1c7a3fec0178dab10120ddc50f417d9d2e171409dcffb1b5501661ce8e7d0742352c02c805f02fa0a74150810f1c7a3994126850f06263a1c09d8181054d04ee3c08e971a96197432d85cf0276150c0998ea31d1a01ac25e8e91114a17042a888bf0b8a3a742c88dab034e1d24064418185da078424c417d9a960a5c152829d1ca63a9c71e83a1074a09ca0bbc1ed0391056e74b8155029e056c6d58dd31cfa040e08192a482e3021c0b7c1a31ac5052e0c78df28237197ca5e4119934a15aa08ad0851fae079c7b640cb9f4241f2054c33b10ea39d204fc2390759025e390842e811b07c432b407380e603b40054073815201cc0058097197e023404f86090e122eac88780a3006e1a9c3548503089632846158caa811b182465f8709148228f432c809f1756443c13091ef014625cc49d89350d4e1aa4250887d08961e9c3a092590d3e0ce41c08cab0232133465094d3014a023415e87fc813f32fc8f38ba0812f002c0388711013e02a4005811502d6025c5f180cb1799025e0b586090e220b342d7866904c210248f780a3006e24f449d86a70dca140c37a886d1c46349c3b7832d0662349466c874124b210b46318097064e0d7c2ff81ef29320ecc1c384810342417208ac6090e22027c0549205022a1f5449d887d023609840a58c632496430466c414b8152027c08d87110c120454a6990c104c21c443ea893b10fa48140a58b3d24962d6a0a5c0a30d4e4e843c1835d0f16387ca4c411b8e22182408a87d5127648142d78b9f179a47fca6993f517c22f545938617030e11049d082d1224e08c4a4b84ca822b0fdc202840922d62ee2065c503006e102406540c3a40a4d640b583f7006d027e06180a90b5e002c304811504c210248f780a3127a24ec35386f50236027c63b901b18d1027e04f887d249653ca08dc76f23fe31e208ac7cd0bae2f8c065c7f3013e2ee2061c00b26b248142ca86150326195a054c07317fa002c044809f8c2a10b4206823f090e12141a183c9037e195a039c00b00e602a404f8c31172e0afc3848c0d079a19642f3910f0c121f5449a918921d2029460f8747018605b486385ef0c2e075c0f48615047e24e47fe8aaf1f95030e9d98b30814b140c248409f815201cc2d786690cb20d8404f8be3102e2c5438a83fd057e18243ea80a312e6526402b80a5127a24ec25282a5109e21b443e83872a1a11941c0409f815201cc38483cd221e027c5dc80c5047e2c9c5ea862f079d027e1b085af0cb2030c874884f270a0d8430480a32932027c35386a9070e285492c8b0c818709841b08e1a815301cc1e686690e22182488787d5127a21b43f98c3117c6205c1b082bf2932015c22a82e280e702a4005871100e618241fd87d5126a43a48c4893b119602c439282310c2a4a740658117037205ac06193cd06c2307a065c6090b5e172c24e86510a96185c27e90c880e71c4430480a907f61f5449a80730fe62e22054c00b0152479c60640c78b0e1d4a061d3db006d02a6388860907fe1f5449a91891276) (ReplayFast.packedGroup 6 0x384407a8163031e2d8c6f98e530202021ca008ab48057005c00380591d0e00046e9803d02b6352c01f80d900be04ac7468383071201ec7294029802e0164743800709ea00046e9803d02b605941ca82bb00d638440678e65007e017c1108e8d033e211200bc0591d0e001c0168dab005e38f40158d6301e214fc32d82cb09ea270c25a80290b2d001e74b8e91000e384401d80671be6005c6d585c3032a3a72033c0171b5600046e981dd00ce3a8a00bc07902b6005c469877680f300b4015816f1b5500ee0038e111d2200ec6d580011ba601e4080814a80f33a440038e11007636ac03c818f02e237ca03cc0011ba600f432f865d270620d43fc802b02dd019e2e186471d3900ee0008dd301fa13a434d40079d2213a407080071b5600b401d85c300723a7201dc15b109a00ec110403980b23a1c45680611d1a185499240079d2213a40008dd3000e07140e681cf1be6361c740819b062a3a7473281971ac600ac29185930075001e74880e109d2016474380011ba6056c1108843114a018474693250a3a4c7c00380391be5018632e865b0979016674b85c11d3a17146d580011ba6066c6f981a71c22085c1c181b102664c0201fc001007e374a020c19b1be500fe0e281cd03a237cc6c38fe51d4500ee0008dd3007a056c0e681cf1b0e3a0418a8e6501be018414a831d1ca500e60cb8d62802f00046e9803d0cbe19740d1818f1ac637cc04381010fed000609d800103023a1a000c059002e47dc0008e910072399432d865900761eb462d810d007e23bc42c80411d4e0a8c275874f0d5d01060118dab1a96010473e82a102724cbc71e40418b6a1e4a01fc8d900023a440ad87771d2d00ee01c8e6502b6384401d8849025100ee45580011d22197432d8e9709d2043c01d8059002e47dc74b8dab0b863a749928541036d00ee02c801723ee36ac0bb80b91d2d005e01c8e6500023a44071805902b6070c00b817703f607f40ff8e111b0e3a04751845b043e02f200bc1c3007239940008e9101c6056c6f980171d4607dc104820b1c22361c740845b1b5d005e6f980011d223a5c27481c3002e3a3401d81f31b0e155c28c851d264900ee000861700b20ed200bc0011d223a5c30b84e9038600e473280e300b219742a881591b0e07cc1da40019d2e13d401c8e6502b6019c708803f0076000400b81611cfa01e40208c731d19010606f804109be21ea03cc4f500ce00fc01d800100b247dc10b81c080bf197432d84df00f1005e02c91f7002e438c07881b6807700b40158dab1ac6057407880168003000475384ed0072399415181c3007e019c70880df09ea023c746848f00be04c400b80eb1b0e00ec0a3405f82b64d046c3803b267500060338e110072399402c8d4b00be0004729807b1d1a01f404782a1053639f471e824d24aa06bc351407d805e022c03e8e3c811f010406f815b0cba196c03c408b805e00ac71e89cd1ac501ee247856d0a7a01ea000c2950001017e0e180391cca019c70880df00b2056c6a5805f09be3a34247856d0a7a01ec729811b10ba4cd203dd32b0d3a094c37684e2807f00e473280671c22037c0ad865f0cb601dc03d82910116070c0478ea70572029c73e8e5308d200fa047c1c30522037c0ad84ed0002394c1558e7d08d2278406940018386037c0ad865f0cb600046c382071d02116c01fc27d282e089a000c03f0cbe196c13e885d10c220044118001016d022e148807b00ee019c70884f50072399402c865f0cba438c09e814323ee37cc00e80fb021a36ac047802d1cfa0c844ec8ea71ca613b401f80d70b9a361c04587f680cf13d401c8e6500b2056c32f865d02be291c0bb80f5052237cc03387ad18b647dc00e80fb021a36ac016808f1cfa0c844ec8ea71ca613b401f80d71b0e03540458da881af197c09b84bf1d19023e6d582910cb6196406b8ea70566029c71e808f1ca5035e6d5801d09ea352c32e865b09da034c4828907114a215425e85c302723a3474e8e3d0cc614ec33f406780b205dc6f9829102be00e4732865f0cb607d40f98e811b0e0354178882310c222a413e8e5305562d8c73e80d31d4d00e602c865f0cb6019c27a80f7007239f406b8e1102be291c0358a1905220abc7538e531c7a3a5c0698905120e217442a827f02720e146d58e8103ea47da079c5c31d3900e615a803881af019c27a80f30436035a079c0f702b605741b6806b1cfa3a9c74b80e989da0fa4069406780ce016406b81410769035e74b80591b5602e62e182171d39019e0338e96811f0ddc92e406781e6057c0338e7d1d22197c32d808f1432005c7298291056e3a9c06992491209023e274865d0cb613dc2778ea71d1a034c093890480cf01640b082b500ce0c844e38ea71d1a023c708847f05f9023e09d8e9101c2197432d80b91ac6023c6c385530e9a1372047c65f011e035c18884bf1ca5035e10d805904120ed205cc1171d22086c0b080a10172361c49b821b02c2016487181b6817301642a980b90386071c8718df280cf058402c8347230501660ad80591ca605f40b0839b1d02040c74380d705220a6414a8ea71cca019c07980e901de38446c38d6303a616f206bcffb1b5600b40818e8702fa058402c8e53007e3a5c1c1815b0cbe197432d827f10ce217443288ad03120ac40d08e6500723a4427486771016)) (q (ReplayFast.packedGroup 6 0xf601e800f0b36059c11e8237067e1bdc3b48e27046209040028c6508f206540d68311062a00ec01683f10426260c08c845318a100f6007859b02ce08f411b86f70ed24d4465d83051c4e08c4120804d0c2e0e7c0458c6508f2101c0ca81ad062a00ea018c00f02ce08f411b93510b361da415a89c7067e1bdc65d83051c4e08c41208005009a00c41228195035a11e41888315005a0fc44b88957073e106c02f4031801e059c11e823726a232ec1828e2704620904076804d18ca185c0188b6716b62c9c5be840700c500ce5a98063169900c63f78b50805b1eac3de8783076100760738044801f023c2d485a7008e085c0768005001e1b3c3aa875b0d760eb400a859b00ba00740dc87870062166c026802d0486190a016c05d2a22032200ec08f0b52169c02380ed001e1eec3aa875b0f720eb42cd805d009a1984088801d005a063408980d90f2500b60c286430f1e1f9474a83e2803b023c07685a90b4e011c10b800f0d9e1aec2cd83ad002a0174018400f811e16a42d38047075a085c00a859b000a0174076800f056a036c00e802d006318a4049402d811e1d7c10b80ed0eb201341d685a9256227ec209818507ce298c728401d800a023c2d485a7008e085c00787590ebe017407682f70f0e06e2007c08f0b52169c02383ad042e0014026801d1fca003c1049286801f033ca59800300ba03b40a4802d006241042e2903b00f61c6c0074031819e03b40188ff1216e41cc805846f0546037c9878069015500c606780ed00623efc806900108de00f427682a3290500c607f85c500623fd483a80df263d00c627680311fa6258c34d40318546037c0348fed08de4c3a016cfb11f223ed47cc8f851f1213b423782a301be4c3a00ed537000a023c2d485a7008e085c00180830039000e06780ed005a00c40018fad264a00ca041c08f0b52169c02383ad009a058402589d92325007610b80cf0292007485b8ff5208a3ed47bd9075039a1a14237822710862fdc2f1401d842e033c00e82a3053e0a6482585d520c900760678217014e05241d6808f01da01343a4801d0d0a01a404184d50d124afc27680ab89ce42aa053c03d1421020e10b8685029229cc571880f109204a483840698e924c9403d8a730cd2138491f401d8292410433c901f1ebe13b406a933e800b01340b28005011e16a42d3859b058a01a40239351042e0eb4055801d0c861f5c08f401d82ca001404785a90b4e03b41629351008e085c055804d075a01a42cd80ac800b063c07681a31ff609040b280cf0e92069c0028231034a08dc06587bd1c764a943c1856f004a007425980cd0ac6029c41b8fe1007a415c84f90991e4e422c7b7814f01a2020a066c005019a166c63285790ed20ad406940cb82ca069c002823726a2069411882410f56038c065402fa0ae425484f90991fc23c9c06e8591053e00ba071c78b031e09043d2856302ca08dc067804d0b4e166c324812101560ca41a788372139038606d8657008a36dc6e340db8066293402e804d0b4e166c2678309092a15d206cc17f030a095400440d7a6a21802069c65709f60d42067c04d01da04b205bc3c7016d032e8c18768815705941b693cf015503261ac81d5089902ce3068b4c815b1cec02e80b301260ae415a82ab2a6e0c9410691928127474c06481bb0372032c05680930826039464940ad8afe02b428d40cb837606e4003873b0042009c951822304da138c1a094c1095e0c92064c179040608145709059082629c2059c12500661aec8e984cf256227ec01080b3082605e40dc40bd8f8a02ee36686cf06a102e636287c50e76013a05bc3c902420f4a027c06d056202ec02e931b009e04742ba82ed135102aea598600814f1cec958822b046d023e32b82450ca9022e5908bd50c3a2f3a043c2310c5e005a042d0fd0e6e44ec3e282b5243e0fbc1f683ca80fb1c7c6d08ae70c8501ee93694490ed101e61df94d280cf1e441a540078de2001a030c5af0a2d017e065908080b701cc5c1405987fe2d2a020c06b0f8900fe3bd83a8807700ec7f1900503b6421201dc1e3200607a47dc403983d207ac79d402fa6e6230a015c54f015500a63a481f0802f07c4328400f8e760c343b240078df20bbc20f40019d2e00046e9800f1b5603f400380591d0e00a49c18835107a005c6b185c31d3a31cc01c84df1d1900a674b800f1b56001c01f8e110c9603ca00bc0291d2e00046e9800f1b5603f400b8007007a197c32e87f90b86021c0428e9d1be6361c32580c90b361fc2014c1c31d2e00046e9800f1b5603f49c18bf7108620f40ad82310b86384474e822100b600e2007c00700b23a1c0008dd31d2e00a46b1800f1d3a4be474684df00c2069c4568e11107a05440204029800e016474380011ba631cc0d181971d1a38446f984df029a0182007c605000e016474380a1005238f401582b1001d00ae0148e3d00b23a1c73e802b005e3a9c499867d004e526a017c15b01d100ae00b80591d0e00046e9803d0cbe197401280fb020a24cc6f98ea7010e1ffc069400f82ca4a94082800f037900a602c8e87000e13d4014829b053a399473e80f706d900a60ad80291d4e13b40748e7d267a005c02c8e87000e13d40008dd3007a056c40780db019e0db47324029802e001c02c8e870002374c01e865f0cba196c0148e7d0056) (ReplayFast.packedGroup 6 0x109438d90110316199c0338099065500fe3d5803f074e54b429540bbaa5e34e2055c2370061013e0028292807707fc8a24005806202ec00280cf007600bc001839701d5001601880050ec2023a01dc03100060ef42068241132a00ec1208003239a105402783bd07ee1b141df80ab01da033c02690fd0d4e166c32880e70c2e03cc07a82bf164103d6299877516621dc459640f396522d140518b1a809f08fc02740eb88d640a4237906c80db185403640e781ce2dc43f68b6f009a2da2073c0e701d62dbc87e802f011203b489d950f2a0e185c5638b6a81d71fcc87e802e81cf280c39b87e116de1fcc89a802e81971cd45918cb681170e5c0dd401d889e022c44787f30fde00740268bd48117113c065808b0fde01d2045c0cb0fde022407a808b00c62f1c07680f28197039c0758a631c4e487c065914f0c2e1fcc5d48463179503ae7139279179203ac073808929a6541c1df40f5809a03ce22787f3003903c6318952681d72c8407587ef24f22c9a073c88f01cd03ae3f98b2481cf1f5c22787f3023e2f62044c0e714c6101422787ef0112013461240e985b20372073c0e70fe61c32073c44f05921f5c2278269023d038e3198016813f0bfc04f404f88220d4c245871f06a63684161873b256252b418392290456013c9e840e18092122206fc4890f8a1f0427c90cc81bb037464b87ed192a013407c40dd81f218b406e822d1929037606e90fd0855024e0298431012503763f98c7a80eb01d405340db847e00ea06cc7c1072a1ef204ec04d010d016602c8b308043027401040d7801a070206acb3108122c9a069c47d16f903467f281ef0cad03361e08c3908620faa065c0cb173e03343f68b9c819b01345cc40cba2722e62064c28706cd01de311861100a616dc2d88cbb0f6e4a042ec864d050a13c403b8351002d02f65928b49165e0d84935407f80fe371205cc2610e2a226c44c886d10fa388ca86920f0702054c73440b386c2109c1ed407f84c21c5415f83fd06c2226c44c86f510da21f486a8e232a1a483c1c084e705421192039c07319e101de03f80770b5501a603488632072170c7c540ad847e02ae4ca8216814f08445508d42813b1fb45d040938c4616c49ab926f0396060ca38408581420702041c42d08160cd203dc16b1d6d01b6058841128d101a643185c10b8e3e3a029c63b248a01343088623250218dc941817700a6438a02fd3a9027d014609a82fa809f013c886836b0d8e44da027c6b7226d01161fe80010e1d00ee10b86568067159c04e402f80762d340198b55094e02cc5958921163a00bc161873b0e3e01745d384fd09c500be149802f229d00f6002808e806700cc01e888f16a500f601e803b169a011449a91891b26185c8a7404582ea2c642638174807b011458c803c808b01145ad803b169a140438b80b301862cd43d08051009e017c9d5945b02d62d3c932874716fe1c8c191405f96ae00ec5a685010e2e030c59a85af11c647fc595404f96b61d043f68b59009e165a028c5af046a05d4000816b1276485472b404596b600ec5a685010b5e1c5c1fb817500262d4449d8b4f007a030c5958b3523fe2d5ca2e8292807b2d6c01d8b4d0e2e004c5a78175127624f45a882350a0216bc59f803d286a2d5a01ec65b0e5e1e7c1eb890e807700ec5ad802f00762d6c01e8449166900f61c1904707a100ee07687d7052500ce05c82928063000c3e2402f8c5a2d42016cd4300e6351a013cce916b233dc1fa8c0a804b1fcc3f78d26804344a465f401d976e1fbc5f1400f8fe61fb4606400b8a4e105a002c0bd0007009400187ab0061000e0128021003a003c0b3823d046e08c412080ed009a1ef471d8783000606540d686110ac60ca458c800b0fde00ca001c00f02ce08f411b802500620f0c09086f70ed2011c26c8e3b003a08c41208005019e03b402687490c9a000c0708643007a035c0c2920d004e44f40c8819304d209c45669095005e3dbc9928b12804b003c0b3823d046e08b432480850ed100860188db7001e059c11e823700620f0c090833f0ed21eac3de878315e2011c00e82310482033c076804d007a00840129461251200b41878b9b00be06a42098045048a065401d4045a1063f840f28f6e805b00c41e18af1009a03b40078167047a08dc00e8047024200f4013827104620094944802128c21bdc26c8383048200140678a25005a184406b81850322064c134909f1f4e425484c90691e4e415c0aa8299048e0922016c00f02ce08f411b83c302421bdc3b4801d046209040268643065219340ca81ad005900f626b9466805b017401683150e561c7c02f8fe31ee207648024031803a003c0b3823d046e4d441188241000a033c076804d230601443b494b300da192c32494490bf60ca48578fb30b8a42d200ec00f02ce08f411b8231048203b4026859b05ca1da437b8045003a533c27d8311062a12cc01292890079002e5be800b17050076007824102ce08f411b859b0ed20cfc1828231009a00c492087ad073a00742bc805f25120da40d4841326a20ad44e38cbb1c4e00144ab839f0fde047a01ec02d1b8d00c6018800f02ce08f411b859b0ed20ad44e3803d0062003c0b3823d046e166c3b482b5138e0c141208005019e09142bc8069159a064c0ef85810876460a034c16700bf0fdc8c19359106d))) (q (q (ReplayFast.packedGroup 6 0x4d7469a405787fe308a027c041001600b4012842700362f741e0823f184647541b0805717a501060168025003601043f78ce08083006c654823f0016070c05f802d004a01048de8941129e47f400d804f23ba345a020c00b038602fc308802d004a006ca908041128e47f46118d1707fe4ffc05940418036200c020804f984603e41ff81748083006c8f38bd2805b00b400d888f1a5500b600d800b14c6009e65480591845009600d8d38803b011c3e0401b801644e401380890082006c9408c311a2605d449a90e9281632fc20c807b242d006e0138041011244e40058d430f5200740168c310f3601643e0858f197e0d9400d8d13046a018c0b5861700ca005c0d683448037007489c87a9008200b43cd87c10786002c6a18c3100b2006c65f401d8016070c05f802722721ea4020804e8037006c02091391a86009c00581c30c2e18ac012819d00e20072027cd43089e00b4618879b13e21f0435c92af1a92059c3d180170c2e0c02020c7ef004f010411f80272272002c027860900da30c430e91550782019c61c8bfb000230743cd816d07ee104428183bf0be101b611f800b00b245541e080671872000464f879b07ee104403c405982da03141ff83610db21b5c1ef91bf2755013e02091390016070c02780931a85013e020802722aa0104005805900da109c027406d8016070c0498cb080b3002c0e18093184d013e020800b0386024c0138041009e08fc685805917b2104403693bd00c30034000405995d6009c1c1800b290201fc69e879b1871013e1b0823f0c1a1a3c02b816b1d6e1b045ec4041a272002c67b8c0b008233a4308940b25024a0c64383e111a2332a020cc0b227233dc01383830016070c25c83f707fe22046434027a272002c0e180bf00a601046748609004d010602c804f0b5e1824029800b038602fc89c862b0082503c4718805129a47f40168c3123fe127c6a44059847e0eb2027c00b038602fc0298c2706be013c20691391a861e84214823f072e019c06d8d1f0b0e47f44a589491166222400083b3078e0f241c981bf024640ac685836f0e2e13fc29793cf010900062458001168d013e00581c3017e014c89c8d43085208fc658836300ce309c68f83ff23fa251c44b94792a42471c8158bd902d601b2020d1390016349c1fa8c1c8017002c020808100161fbc044804100c2016420a804e80c308c4071405980b2349c020808905d601d4281823100c2020c30b90c9033a4fd44748be30db246f40388cbf07f230c2041c0410462005a030cd1300c2018a040c08719c10166a708041852644e45bb400b80161824306804116f62d949408b768083182402c80871a55002e005951b010e016402084391a71018630b801680b310d40604041810e01641e0830304721df41e087ab0756010404640599a5616bc6338ca912a2308a005c059081a06d45bd85af14c62e241e6823f22aa02fc59787a106be020400586970daa01842049365164a1054905408180b2455405f8b2f06be298c5c487a1081a06d45bd823f00ce0eb406d80e72942185c2c386d50ac2102405a8083164901665a48b2f07fe0d8402c80bf16ee014c89c8b7b17122c242d7884a80b32d2459783ff047e2ddc89c8067002e30e45c480e70c461e6c5bd8b810e22004a024c40d00b1011606f808c80130f24000823f22e2012432b87830f164ada000c435010211cc11f800103820d240f8400181020d24239823f000207c40de40019ff601140008473047e0c5452d80a101320abc23b833d085a0c5c185937710b61f2c2fc80090f2a0bd43e240a1847e11dc022800108e63fec18a8cbd053a2fbc040844f014214540ab822911c2211c34c888d039a0eec1c4830f1ec9028611f8477008a00042398ffb062a32f47e08473047e113c187831b202502668078f63039a3f3a040c315008a0d24000847308ee08fc216808d03e201040408169032e032a040c473047e05740dd810b28c6448421889b0808b0cf402240678c56005a02cc081030a0d341074045869210dc022842d221d01163f68045172a10042168b06808b10241ff842d17510006002842d08e60164000843708ee105411f832d072e0cf402287ed164a2d2459780bd0e320afc1b0889b113246f4707886d129e0b9c7118b810b2e2e14397879f08a2147c4878e570c2e17a45b285ad18e22dea022c001164e2cc45a58b890e320d8415f93851c1e226c436890d05ce388c17180a1170609642cb86530a3e01145b384fd28361c8435380c70a91016621b8059146e0d4c3f691e31691013e033844f1406013c20e8421014e02640268c68814f019c2278a03009e108420c80a7009a32ac1b28333023d029e501844f004230641b2920526b241fc199816b0326113c053804f0fe6007438c94d3135a08d4012800b04ae07e204cc7f3017d019e3f7845908be08c404c8397019e08c403340999406021c3f98d3880cf000c814404380e601d200cc04301320864a1194f7003205e49d0844105a2019c1ae951b086603cc1fb87a10da903ce1fb87ef00c6310a021c17908820b4430b804301320864a8d87ef009a1322021c2cd030e1f341178f5900861d7c8c740998432508ca7b801902f24e8422082d100ce546c222835d00ea013407c8ce3184a2f546348d330c1609ba033c78b0f06110439d82cd1146) (ReplayFast.packedGroup 6 0x179c0218c0d00e2025c0378cd919ea140c2d780c323fe314200bc02b002e018c017870b006e534c0024037a9c200aa017c3cd011100ae3f683cd04f2005c66c870b0bce534c9fa8005013a00aa00bc00f002e165430a87ed298e338a00bc61501e1003e008800f14c600dc00b8089005e1904002816d0c1600fc49a918921d20d542c2402f801e298c00b8089006e0044017860b00c6186c1aa804480c744e4667403780f6003c00ed13919b5005e0078a6301d1003e03d80110e1618343f682110a0216bc00b8c51003a01fc01b835d0f16003c039826b06ae46dc67a83510e5247fc3d18397042a22c447186e3291e41da01bc07b04220044031803680ff00743f6801718a201ec10885af00220fdc0ba800f00e624ec8ff835719e900de3f68c89006e05b4002809d19c500de280870b04f200da031c01d0fda005c628807b042216bc00885010c1a462c0b58caf0be633c4471835719ea47fc007401d80f61fb4021801100f61fb410880171772314400e8409001d00762d7817512761fb4007806f23fe33d200bc7ed00fe01ec108801104f201cc031801d0c2e08f400b407f80f6084400885010e16030a03ec07719c501ee03b888f0fda338a00ec7ab0f3646dc00e406d846218cc00b40698cbe19746ff82251c51004607c806d0022113c07d804c802301a4002801129c2333401080f880d301a403d90fd0022306c06e807d00ee03e203ec01100b2343203dc011199a01b689c80f880d300440048a63199900463f6801080af01b420787cd01520ebc9ac82c700ae030407b405b847e02b405b91d480a3019c06d4047847e1b02019c23f0782474400c4011809a03e2004c42d047e1034243803322aa0fbc2068009002100e611f8000806708fc8aa83ac804f02dc07a4023878e0f240df808c803f46ac11f82310c22007c1bf83d10f621f9c013401fa35608c40e580230c2208f43e5801f25124a0402690cf05c21bbc38180bd0c99007e01981b5235608fc1348033036a46ac02582310396007ca308005004608fc11e8611007211343d580c90c9a4a9402384f5159900ce8d58611032600cc2fe404b80961894028801700cd0146a5b804b8c4a184465d80338f021e24013c0d90c99001ea708a63000e08f402d4007a1fa027c122803300fa06e40dd807f0f92009c05380b501de01ec00380950132023a013c09f048a00cc03e81bb0c6206e49288a03000a02cc062807f0f92021405d80ab05aa0bec17c80511d36026c02581450746031c1e2802700d1031e35f806908da3e6a04dc245013502ae04f8245006601f420981ba810b06e417b808501de038c20f407d8066027c12280050166280c5fc809b015643f404f8a03016600cc3188245018a1f249288315009e06f403e8412815743f40198a03013e18c4122807f0156494418a81bd016b031c20940ab813e280c0598bf900660914002809b819e17aa019c031013e1f2406282450cae02d4246803301aa026c05580a904d9022604483ff036502ae501809f0f9203141228657016a123401980d50136063408281c1086e02a4209408b81f24b5466e407b83720bdc9e0405b847602aa013c0271f35015e03d80f301bd014e0dd810b28c500e608a80391fc607947b8404f81060c7a017d4e1000b00bc87e80050fda03f402780d300a62de2027c0050fda015c0738b4b0bce03f4017823f009e190c1d64057800a1fb40738b4b0f9a00bc3d4805b0f361f0411f840d00ae041c04540e7800a1fb402d80050fda2de4002802f047e1fb459883ff01fa1c2c30783ad01ce185c9fa40fd800a1fb401780fd16fa0f043d5805b0f361f0207ec005003600be01787f3000900fe38b951c80371d2400d40198e9200fa005c019001502ae055800a800b001400540d38e92034a00bc749002d02b6056800a819f033c00540b7816e002a07dc74903f103dea5f800a8007000c005403d807a002a07ad1cd001500c6018800a81e708cc00540ed932a002a03ec07d001502363a4808c81c703b4005404d809a002a06fcb9b001503563cc800a818f527c00540558e920152062d511001503062ea800a817f08dc00540bd8e92159205dd4e7001502e6a61800a816b4f5c00540b3a4f2002a054c57f0015029e419800a81430484005409f845a002a04cc5750015017602e800a81271b1400540878d76002a042c75d0015020e3ad800a81031d54005407f8e6e002a03dc71f001501e6367800a80eb1b34005406d8682002a033c59b001501962d4800a80af05e40c2874914c62df42d786090e1605ac1499155167a2cc402d835f009e039c9e6850311c600dc8f680d5170e01c41ab404fa2aa0092022c16d0089009e23480268093013403340338bf200ca00cd44f0031001e3808006808b43fc1ee86d927bd01060e18172805b070c1b7402782ae02a2012c23f01b610342ce8599002a0002010c62f013d006e3e580448017002c016801b004200940e18d2b0fde338402080bf22aa009a020c01b001600b401280211a5618241fa8c22804300840058049005a009400d8bdc80431f2c016800b038601040278021008b08fc01fc3c10f5610c401f828d0089013e01680250082006c027860d01f22f7400d8057001600b401284270706070c227823f23ce2f4c61182bf06c24e148de894f23ba02e405d8d3108a2)) (q (ReplayFast.packedGroup 5 0x1a9c02680e30126022a00cc007009a2e2a008c0e3002100260048010802f001c033802b00f20d440474015800e03b2007c00700560d441cb400d800e0132004c0e3000f003438587ed001e002404c8017003208fc010808d0092001400d802300e201cc0128063293a108c00389130b42169401b801500390096019800e80471fb4385800d001e002404c8019002e08fc0248021000a006c1cb86510c2e4fd44d6816d00f9006e02b94d300a5006603b8017801a1fb4028800f00121fb404b800f00121fb400c8017013601b40e1801b004608fc1cb800d01321c2c22782bf0faa24d487483df02d601fc042806f012a01a405240198036008c007823f072e00243f6800500d602342cc859d002a474400c80248037008c00780090fda0bac00d8005004b025ca4e80748047003c11f8397004600243f68025005a0bac00d808d005216e42d082d30f8a24a4353874303324ccc0df80e10d96105404b80891b8a0112016c7ed0c1201ba012c7ed001a0142011c03f004a003c0118000804b00940168005007e003c004800d0fda02641cb808d000243dc1e483c7250e0b7403580350196024406b40358ca2001406880e50ad2017c084817a805b009401f800f001200343f680990e1610d41cb9387002e00041a1809b07660f2404681bf002200d4306811724620222012c03f001e002400687ed01320e5c0108077000243dc0248043000a194404683c9078e06fc003805900810036007804700c2003c20887ed047e0e5c0008055000a003401d8089004a4a1c8d5804b012e00b41ff805981a240ba02ad4eb001d00ee007823f072e01843f6800d00de02240128059012d0036007823f082200041e383c900920eb40468041037e003401d8a8d015e015416284f11076163a030c00f00c200a63068010804b01ec007840d036a08fc014802480f7546c0074025801e4554012806b801e08fc03d8650802f003c1e08e470f8a033400b812f00d5018605884110c0a08fc9de80610379001e003939c8137001c19c4099800e443a04bc007195502560038d188113001c6124085800e2b5a03fc00715a501f60038ca080f7001c3214075800e31a2039c007196501c60038c2880df001c6964063800e31b202bc0071799014e0038bda80a3001c5ea4045800e34ca01bcd3f000f00dc0034043a3ee014a01fc23f001d00de87e800e805f03b4028400b801e002c0078056805701d4018401d8f3654b200bc2310119003e3f987ed001e005c03e400f802e003c1084017801e223c00e400f802e003c3f68c89227231fa007c7ed14c6003c0388bb9181a00ac30491ee8057298c007870b1276) (q (ReplayFast.packedGroup 3 0x1c008800f000e00bc0028017000e003c00c8003000210345f891d5171e18344ba80ed17c9000e003800280330014003804d0111005e11f800f801e001c018801700ca02fa00bc0070079003e003823b002e023c033800f0061005e00380050401002e0038030800b001c0188007001608fc001804d01c601740768079015a03d402d8001002e020404180a10f0e00640278005266626c40bd4005800e001405680cf047e3fec0cc85ea8033001c05c4017801608fc047400b8016005c007c0070006033c01580e300f2003c1a880eb133a195a005c0070126001c00586a7001a033c5d880a319b9002e0058019000e) (ReplayFast.packedGroup 2 0x2431449a80028003001c0008015001a006400b800511e5000e008800900061f52003c00b000e021a002c617003e001400c80010012000c0094005800a0034610400387ee000c01c800e802f1054007801b002e001c013401b800e02b40074015802a003a008c007019d002638b80088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30945 : (runProg 6 (evenMask 217) (s30945,get4 s30945 0) p30945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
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
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h42 h43 h62 h64 h78 h87 h90 h108 h112 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u106 := (R u42 Z2136 42)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z7339,(R u1 Z4 1)⟩,⟨Z745,Z4338,Z745,Z745⟩,⟨(R u62 Z1509 62),(R Z5341 u90 90),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6278,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z174 68),Z3569,(R Z7736 u108 108),(R u68 Z174 68)⟩,⟨(R Z942 u23 23),Z4481,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1653,Z5513,Z1653,Z1653⟩,⟨Z2607,Z6533,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1125,Z4690,Z1125,Z1125⟩,⟨(R u53 Z1879 53),(R Z5672 u43 43),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R Z6759 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4105,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1313 u58 58),Z5043,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2027,Z6042,Z2027,Z2027⟩,⟨(R u121 Z2933 121),Z7043,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,Z7431,(R u65 Z30 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4374,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1563,(R (R Z5382 u43 43) u90 90),Z1563,Z1563⟩,⟨(R (R Z2426 u43 43) u48 48),Z6326,(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩⟩,⟨⟨Z228,Z3613,Z7773,Z228⟩,⟨(R u4 Z987 4),(R Z4518 u43 43),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z1720 42),Z5541,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2661,Z6556,Z2661,Z2661⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3833,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u87 Z1176 87),(R Z4912 u43 43),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6839,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4154 u43 43),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1381,Z5102,Z1381,Z1381⟩,⟨(R u112 Z2067 112),Z6112,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3012 57),Z7128,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3446,(R Z7479 u108 108),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u112 Z803 112),Z4419,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u87 Z1593 87),Z5430,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2447,Z6366,Z2447,Z2447⟩⟩,⟨⟨(R u87 Z315 87),Z3690,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u53 Z1041 53),(R Z4597 u43 43),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1796,Z5587,Z1796,Z1796⟩,⟨(R u124 Z2700 124),Z6604,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z543,Z3879,Z543,Z543⟩,⟨(R u87 Z1212 87),Z4967,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1968,Z5831,Z1968,Z1968⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6911,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4257 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u124 Z1427 124),Z5132,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u42 Z2147 42),Z6154,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7192,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,Z7553,(R u4 Z158 4)⟩,⟨Z882,Z4449,Z882,Z882⟩,⟨Z1618,Z5460,Z1618,Z1618⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6438,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3735,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1097,Z4629,Z1097,Z1097⟩,⟨(R u4 Z1828 4),(R Z5621 u43 43),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6662,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4050,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u57 Z1242 57),Z4994,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z5984,Z2001,Z2001⟩,⟨Z2904,Z6943,Z2904,Z2904⟩⟩,⟨⟨Z720,(R Z4293 u90 90),Z720,Z720⟩,⟨(R Z1473 u61 61),Z5186,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2240 u108 108),(R Z6214 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3257,Z7253,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,Z7373,(R u1 Z13 1)⟩,⟨Z749,Z4353,Z749,Z749⟩,⟨(R u62 Z1518 62),(R Z5347 u90 90),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6298,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩⟩,⟨⟨(R u1 Z181 1),Z3575,(R Z7743 u108 108),(R u1 Z181 1)⟩,⟨(R u87 Z956 87),Z4490,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1657 u128 128),Z5520,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2613,Z6538,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z3795,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1156 87),Z4705,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u117 Z1900 117),Z5681,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),Z6789,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z639,Z4118,Z639,Z639⟩,⟨Z1349,Z5053,Z1349,Z1349⟩,⟨Z2033,Z6062,Z2033,Z2033⟩,⟨(R u121 Z2937 121),Z7064,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7440,(R u65 Z34 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4388 u43 43),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1572,(R Z5396 u90 90),Z1572,Z1572⟩,⟨(R u112 Z2431 112),Z6333,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3645,Z7806,(R Z253 u14 14)⟩,⟨(R u68 Z1002 68),Z4529,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1744,(R Z5555 u43 43),Z1744,Z1744⟩,⟨Z2667,Z6562,Z2667,Z2667⟩⟩,⟨⟨(R Z517 u43 43),Z3840,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u87 Z1180 87),(R Z4938 u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1945,(R Z5790 u43 43),Z1945,Z1945⟩,⟨(R u53 Z2807 53),Z6846,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z692 78),Z4165,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1389,Z5111,Z1389,Z1389⟩,⟨(R u112 Z2076 112),Z6124,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7134,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,Z7504,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z817 1),Z4424,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u87 Z1597 87),Z5435,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u112 Z2489 112),Z6378,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u87 Z323 87),Z3707,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 Z1059 117),(R Z4602 u43 43),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1803,Z5593,Z1803,Z1803⟩,⟨(R u124 Z2706 124),(R Z6612 u108 108),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3883,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u87 Z1217 87),Z4975,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1974,Z5865,Z1974,Z1974⟩,⟨Z2859,Z6922,Z2859,Z2859⟩⟩,⟨⟨Z708,(R Z4262 u90 90),Z708,Z708⟩,⟨(R u124 Z1439 124),(R Z5139 u43 43),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R (R u42 Z2157 42) u58 58),Z6174,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7197 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3527,Z7593,(R u68 Z162 68)⟩,⟨Z897,Z4453,Z897,Z897⟩,⟨Z1623,(R Z5480 u43 43),Z1623,Z1623⟩,⟨Z2560,Z6456,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z366 68),Z3741,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1101,Z4634,Z1101,Z1101⟩,⟨(R u4 Z1836 4),Z5628,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R Z6680 u108 108),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z595 u108 108),Z4070,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1277 121),(R Z5003 u43 43),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2007,Z5998,Z2007,Z2007⟩,⟨(R Z2910 u128 128),Z6978,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z724,(R Z4309 u90 90),Z724,Z724⟩,⟨Z1485,(R Z5323 u90 90),Z1485,Z1485⟩,⟨Z2297,Z6226,Z2297,Z2297⟩,⟨(R Z3261 u128 128),Z7261,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7407,(R u65 Z22 65)⟩,⟨Z753,Z4365,Z753,Z753⟩,⟨(R u78 Z1540 78),(R (R Z5354 u43 43) u90 90),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6309,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3586,Z7750,(R u65 Z206 65)⟩,⟨Z970,Z4496,Z970,Z970⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z6545,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1161 87),Z4717,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1909 117),Z5701,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6803,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4128 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1362,(R Z5080 u90 90),Z1362,Z1362⟩,⟨(R Z2055 u48 48),Z6078,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2941 121),Z7078,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z7450,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),Z4400,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u87 Z1584 87),(R Z5414 u90 90),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u112 Z2435 112),Z6340,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3674,(R Z7823 u108 108),(R u78 Z274 78)⟩,⟨(R u68 Z1010 68),Z4538,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1762 u106 106),Z5562,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2690 u60 60),Z6578,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,⟨Z1197,(R Z4951 u90 90),Z1197,Z1197⟩,⟨Z1949,(R Z5803 u43 43),Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z6885,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z696 78),Z4170,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1393,(R Z5118 u43 43),Z1393,Z1393⟩,⟨(R u121 Z2121 121),Z6134,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3038 121),(R Z7163 u108 108),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3481,Z7512,(R u4 Z149 4)⟩,⟨(R u65 Z845 65),(R Z4434 u43 43),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1609,Z5442,Z1609,Z1609⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6404,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3715,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1067 117),(R Z4608 u43 43),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1814,Z5600,Z1814,Z1814⟩,⟨Z2715,Z6622,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z557 4),Z3891,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1222,(R Z4982 u43 43),Z1222,Z1222⟩,⟨Z1982,Z5958,Z1982,Z1982⟩,⟨(R u64 Z2879 64),Z6933,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z712,(R Z4270 u90 90),Z712,Z712⟩,⟨Z1455,(R Z5159 u43 43),Z1455,Z1455⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7217,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3546,Z7663,(R u68 Z166 68)⟩,⟨(R Z914 u90 90),Z4466,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1633,Z5495,Z1633,Z1633⟩,⟨(R Z2581 u58 58),Z6470,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z373 68),Z3775,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1113,Z4646,Z1113,Z1113⟩,⟨(R u68 Z1851 68),Z5642,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z6721,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z619,Z4078,Z619,Z619⟩,⟨Z1293,Z5011,Z1293,Z1293⟩,⟨Z2011,Z6006,Z2011,Z2011⟩,⟨(R u57 Z2922 57),Z6998,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z734,Z4314,Z734,Z734⟩,⟨Z1497,(R Z5329 u90 90),Z1497,Z1497⟩,⟨(R Z2319 u61 61),Z6248,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u64 Z3273 64),(R Z7283 u108 108),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7423,(R u65 Z26 65)⟩,⟨Z757,Z4369,Z757,Z757⟩,⟨Z1556,(R Z5359 u90 90),Z1556,Z1556⟩,⟨Z2415,Z6318,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z214 65),Z3593,(R Z7759 u108 108),(R u65 Z214 65)⟩,⟨(R u4 Z980 4),Z4510,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),(R Z5533 u43 43),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R Z6550 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u42 Z450 42),Z3808,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u87 Z1165 87),(R Z4905 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1917 117),(R Z5724 u43 43),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6826,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z684 78),Z4140,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1372,(R Z5093 u43 43),Z1372,Z1372⟩,⟨(R u112 Z2061 112),Z6086,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2945 121),Z7114,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R Z7463 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u112 Z794 112),Z4406,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1589,(R Z5422 u43 43),Z1589,Z1589⟩,⟨Z2439,Z6356,Z2439,Z2439⟩⟩,⟨⟨Z303,Z3683,Z303,Z303⟩,⟨(R u68 Z1016 68),Z4552,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1787 u43 43),Z5576,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u124 Z2694 124),Z6586,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z535,Z3875,Z535,Z535⟩,⟨(R Z1207 u23 23),Z4958,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1957,(R Z5813 u43 43),Z1957,Z1957⟩,⟨(R u117 Z2835 117),Z6904,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z700 78),Z4186,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1418 u60 60),Z5126,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3087 124),Z7178,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3493,Z7531,(R u4 Z153 4)⟩,⟨Z864,Z4440,Z864,Z864⟩,⟨(R u64 Z1613 64),Z5449,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6418,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1087,(R Z4620 u43 43),Z1087,Z1087⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6642,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3950,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1228,Z4987,Z1228,Z1228⟩,⟨Z1988,Z5972,Z1988,Z1988⟩,⟨Z2895,Z6938,Z2895,Z2895⟩⟩,⟨⟨Z716,(R Z4282 u90 90),Z716,Z716⟩,⟨(R Z1469 u61 61),Z5168,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2236 u108 108),Z6202,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3218 64),Z7249,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3563,Z7708,(R u68 Z170 68)⟩,⟨Z926,Z4472,Z926,Z926⟩,⟨Z1643,Z5505,Z1643,Z1643⟩,⟨Z2599,Z6480,Z2599,Z2599⟩⟩,⟨⟨Z384,Z3782,Z384,Z384⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨(R u68 Z1863 68),(R Z5654 u43 43),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4090,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1305,(R Z5028 u43 43),Z1305,Z1305⟩,⟨Z2021,Z6018,Z2021,Z2021⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7031,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z739,Z4324,Z739,Z739⟩,⟨Z1501,(R Z5335 u90 90),Z1501,Z1501⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,Z7353,(R u1 Z6 1)⟩,⟨Z746,Z4345,Z746,Z746⟩,⟨Z1511,(R (R Z5343 u43 43) u90 90),Z1511,Z1511⟩,⟨Z2347,Z6286,Z2347,Z2347⟩⟩,⟨⟨Z175,Z3570,Z7737,Z175⟩,⟨(R u87 Z950 87),Z4482,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1654 u128 128),Z5515,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2608,Z6534,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1126,Z4692,Z1126,Z1126⟩,⟨(R u53 Z1885 53),(R Z5675 u43 43),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z6760,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4106,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1341,Z5046,Z1341,Z1341⟩,⟨Z2028,Z6044,Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R Z7048 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7434,(R u65 Z31 65)⟩,⟨(R (R Z781 u14 14) u48 48),Z4378,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1565,(R (R Z5386 u43 43) u90 90),Z1565,Z1565⟩,⟨(R u112 Z2428 112),Z6328,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3620,(R Z7788 u108 108),(R Z249 u14 14)⟩,⟨(R u4 Z989 4),(R Z4520 u43 43),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z1723 42),(R Z5551 u43 43),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2663,Z6557,Z2663,Z2663⟩⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,⟨(R u87 Z1177 87),Z4915,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1939,Z5742,Z1939,Z1939⟩,⟨(R u117 Z2786 117),Z6840,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4156 u43 43),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1384,Z5107,Z1384,Z1384⟩,⟨(R u112 Z2070 112),Z6114,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3014 57),Z7129,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,Z7483,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u112 Z804 112),Z4420,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u87 Z1594 87),Z5431,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2453,Z6368,Z2453,Z2453⟩⟩,⟨⟨(R u87 Z317 87),Z3691,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4598 u43 43),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1797,(R Z5589 u43 43),Z1797,Z1797⟩,⟨(R u124 Z2701 124),Z6606,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z544,Z3880,Z544,Z544⟩,⟨(R u87 Z1213 87),(R Z4970 u43 43),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1971,Z5834,Z1971,Z1971⟩,⟨(R u117 Z2846 117),Z6913,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z705,(R Z4258 u90 90),Z705,Z705⟩,⟨(R u124 Z1429 124),Z5133,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u42 Z2149 42),Z6158,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7193,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3503,(R Z7557 u108 108),(R u68 Z159 68)⟩,⟨Z885,Z4450,Z885,Z885⟩,⟨(R u64 Z1619 64),Z5463,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6440,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1098,Z4630,Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R Z5624 u43 43),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6664,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4058 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u57 Z1248 57),Z4996,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2003,Z5989,Z2003,Z2003⟩,⟨(R Z2906 u128 128),Z6949,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z721,(R Z4297 u90 90),Z721,Z721⟩,⟨Z1476,Z5189,Z1476,Z1476⟩,⟨Z2241,(R Z6216 u108 108),Z2241,Z2241⟩,⟨(R Z3258 u128 128),Z7254,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R Z7388 u108 108),(R u1 Z18 1)⟩,⟨Z750,Z4354,Z750,Z750⟩,⟨Z1528,(R Z5348 u90 90),Z1528,Z1528⟩,⟨(R u62 Z2356 62),Z6300,(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R u1 Z186 1),Z3582,Z7744,(R u1 Z186 1)⟩,⟨Z958,Z4492,Z958,Z958⟩,⟨(R Z1658 u128 128),Z5521,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2618,Z6540,Z2618,Z2618⟩⟩,⟨⟨(R u65 Z424 65),Z3797,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1157 87),Z4706,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1903 117),Z5683,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6796,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z641,Z4119,Z641,Z641⟩,⟨Z1352,(R Z5074 u90 90),Z1352,Z1352⟩,⟨Z2034,Z6064,Z2034,Z2034⟩,⟨(R u121 Z2938 121),Z7074,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,Z7441,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z785 78),Z4389,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1580,(R Z5404 u90 90),Z1580,Z1580⟩,⟨(R u112 Z2432 112),Z6334,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3647,(R Z7808 u108 108),(R Z254 u14 14)⟩,⟨(R u68 Z1004 68),Z4530,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1750,(R Z5558 u43 43),Z1750,Z1750⟩,⟨Z2678,Z6564,Z2678,Z2678⟩⟩,⟨⟨(R Z518 u43 43),Z3841,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u87 Z1181 87),(R Z4939 u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1946,(R Z5792 u43 43),Z1946,Z1946⟩,⟨(R u53 Z2808 53),Z6852,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z693 78),Z4166,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1390,Z5114,Z1390,Z1390⟩,⟨Z2079,Z6129,Z2079,Z2079⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7142,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3473,Z7508,(R u4 Z144 4)⟩,⟨Z833,Z4425,Z833,Z833⟩,⟨(R u87 Z1599 87),Z5437,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u112 Z2495 112),(R Z6382 u108 108),(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3710,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4604 u43 43),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1805,Z5594,Z1805,Z1805⟩,⟨(R u124 Z2707 124),Z6614,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u87 Z1218 87),Z4978,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1975,Z5914,Z1975,Z1975⟩,⟨Z2865,Z6923,Z2865,Z2865⟩⟩,⟨⟨Z709,(R Z4264 u90 90),Z709,Z709⟩,⟨(R Z1441 u90 90),Z5144,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6176,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7198,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3530,Z7633,(R u68 Z163 68)⟩,⟨Z903,Z4454,Z903,Z903⟩,⟨(R u64 Z1624 64),Z5484,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2572,Z6460,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z367 68),Z3750,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1102,Z4635,Z1102,Z1102⟩,⟨(R u4 Z1837 4),Z5631,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R Z6682 u108 108),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,⟨(R u121 Z1279 121),Z5004,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2008,Z6000,Z2008,Z2008⟩,⟨(R Z2911 u128 128),Z6982,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z725,(R Z4310 u90 90),Z725,Z725⟩,⟨Z1487,(R Z5326 u90 90),Z1487,Z1487⟩,⟨Z2302,Z6234,Z2302,Z2302⟩,⟨Z3263,Z7262,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7413,(R u65 Z23 65)⟩,⟨Z754,Z4366,Z754,Z754⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5355 u90 90),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u78 Z2383 78),Z6310,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3587,(R Z7754 u108 108),(R u65 Z207 65)⟩,⟨(R u4 Z973 4),Z4497,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),Z5527,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6546,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1162 87),Z4718,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1911 117),Z5704,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z6810,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4130,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1364,(R Z5082 u90 90),Z1364,Z1364⟩,⟨(R Z2056 u48 48),Z6080,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2942 121),Z7086,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7455,(R u68 (R u65 Z62 65) 68)⟩,⟨Z790,Z4402,Z790,Z790⟩,⟨Z1585,Z5418,Z1585,Z1585⟩,⟨(R u112 Z2436 112),Z6342,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z277,Z3675,(R Z7835 u108 108),Z277⟩,⟨(R u68 Z1012 68),Z4540,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1763 u106 106),Z5565,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2691 u60 60),Z6580,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,⟨(R Z1203 u23 23),Z4952,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1950,(R Z5806 u43 43),Z1950,Z1950⟩,⟨(R u53 Z2820 53),Z6886,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z697 78),Z4173,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1394,Z5119,Z1394,Z1394⟩,⟨(R u121 Z2123 121),Z6136,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),Z7167,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3488,Z7523,(R u4 Z150 4)⟩,⟨(R u65 Z849 65),(R Z4436 u43 43),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1610 64),Z5443,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6409,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3725,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1069 117),(R Z4617 u43 43),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1815,Z5602,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z6632,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3910 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1223,Z4983,Z1223,Z1223⟩,⟨Z1984,Z5962,Z1984,Z1984⟩,⟨Z2882,Z6934,Z2882,Z2882⟩⟩,⟨⟨Z713,(R (R Z4278 u43 43) u90 90),Z713,Z713⟩,⟨Z1459,(R Z5161 u43 43),Z1459,Z1459⟩,⟨Z2233,Z6193,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7234,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3547,(R Z7678 u108 108),(R u68 Z167 68)⟩,⟨(R Z915 u90 90),Z4468,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1634,Z5498,Z1634,Z1634⟩,⟨(R Z2582 u58 58),(R Z6474 u108 108),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z377 68),Z3776,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1114,Z4648,Z1114,Z1114⟩,⟨(R u68 Z1854 68),Z5643,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6723,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z620 u14 14),Z4080,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1294,(R Z5021 u43 43),Z1294,Z1294⟩,⟨Z2012,Z6008,Z2012,Z2012⟩,⟨(R u57 Z2926 57),Z7003,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z736,Z4318,Z736,Z736⟩,⟨Z1498,(R (R Z5331 u43 43) u90 90),Z1498,Z1498⟩,⟨(R Z2320 u61 61),Z6253,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7287,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z7424,(R u65 Z27 65)⟩,⟨Z758,Z4370,Z758,Z758⟩,⟨Z1557,(R Z5362 u90 90),Z1557,Z1557⟩,⟨Z2416,Z6320,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z218 65),Z3594,(R Z7760 u108 108),(R u65 Z218 65)⟩,⟨(R u4 Z982 4),Z4511,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,Z5536,Z1706,Z1706⟩,⟨Z2648,(R Z6552 u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u42 Z456 42),Z3823,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u87 Z1169 87),Z4907,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1919,Z5726,Z1919,Z1919⟩,⟨(R u117 Z2780 117),Z6831,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z685 78),Z4142,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1373,Z5096,Z1373,Z1373⟩,⟨(R u112 Z2064 112),Z6102,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7120,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,Z7464,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u112 (R u78 Z797 78) 112),Z4408,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u87 Z1590 87),Z5423,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2440,Z6358,Z2440,Z2440⟩⟩,⟨⟨(R Z304 u23 23),Z3684,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1023,(R Z4589 u43 43),Z1023,Z1023⟩,⟨Z1788,Z5577,Z1788,Z1788⟩,⟨(R u124 Z2697 124),Z6592,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,⟨Z1208,Z4962,Z1208,Z1208⟩,⟨Z1961,Z5823,Z1961,Z1961⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6907,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z701 78),Z4187,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1419 u60 60),Z5127,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2131 u106 106),Z6148,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3093 124),Z7179,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3495,(R Z7534 u108 108),(R u4 Z154 4)⟩,⟨Z873,Z4445,Z873,Z873⟩,⟨Z1614,Z5450,Z1614,Z1614⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3730,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1088,Z4625,Z1088,Z1088⟩,⟨(R u4 Z1822 4),(R Z5617 u43 43),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z6654 u108 108),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3954,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1234,Z4990,Z1234,Z1234⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨Z2897,Z6940,Z2897,Z2897⟩⟩,⟨⟨Z717,(R Z4289 u90 90),Z717,Z717⟩,⟨(R Z1470 u61 61),Z5171,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2237 u108 108),Z6206,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3221 64),Z7250,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3564,(R Z7723 u108 108),(R u68 Z171 68)⟩,⟨(R Z938 u23 23),(R Z4477 u43 43),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1644,Z5509,Z1644,Z1644⟩,⟨Z2601,Z6482,Z2601,Z2601⟩⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,⟨Z1122,Z4677,Z1122,Z1122⟩,⟨(R Z1865 u108 108),Z5658,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2747 117),Z6742,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z629 78),Z4092,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1310 u58 58),Z5032,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2024,Z6022,Z2024,Z2024⟩,⟨(R u121 Z2930 121),Z7032,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z742,Z4326,Z742,Z742⟩,⟨(R u62 Z1504 62),(R Z5336 u90 90),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3321,Z7299,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,Z7359,(R u1 Z7 1)⟩,⟨Z747,Z4346,Z747,Z747⟩,⟨(R u62 Z1513 62),(R Z5344 u90 90),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2348,Z6294,Z2348,Z2348⟩⟩,⟨⟨(R u1 Z176 1),Z3572,Z7738,(R u1 Z176 1)⟩,⟨Z952,Z4484,Z952,Z952⟩,⟨(R Z1655 u128 128),Z5516,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2610,Z6536,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z418 65),Z3793,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1127,Z4693,Z1127,Z1127⟩,⟨(R u53 Z1888 53),(R Z5676 u43 43),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),Z6785,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4108,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1346,Z5047,Z1346,Z1346⟩,⟨Z2029,Z6054,Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7049,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7436,(R u65 Z32 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4385 u43 43),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1566,(R (R Z5389 u43 43) u90 90),Z1566,Z1566⟩,⟨(R u112 Z2429 112),(R Z6330 u108 108),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3642,Z7799,(R Z250 u14 14)⟩,⟨(R u4 Z990 4),Z4522,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z1726 42),(R Z5553 u43 43),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2665,Z6560,Z2665,Z2665⟩⟩,⟨⟨Z514,Z3837,Z514,Z514⟩,⟨(R u87 Z1178 87),Z4917,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1942,Z5746,Z1942,Z1942⟩,⟨(R u117 Z2789 117),(R Z6843 u108 108),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4158,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1387,Z5109,Z1387,Z1387⟩,⟨(R u112 Z2071 112),Z6118,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7132 u108 108),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,Z7484,(R u68 (R u65 Z116 65) 68)⟩,⟨Z811,Z4421,Z811,Z811⟩,⟨Z1595,Z5432,Z1595,Z1595⟩,⟨(R u112 Z2482 112),Z6370,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3692,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1056 117),(R Z4600 u43 43),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1799,Z5590,Z1799,Z1799⟩,⟨(R u124 Z2703 124),Z6608,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,⟨(R u87 Z1215 87),Z4973,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1972,Z5856,Z1972,Z1972⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6914,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z706,(R Z4260 u90 90),Z706,Z706⟩,⟨(R u124 Z1430 124),Z5134,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u42 Z2151 42),Z6162,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7194,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,Z7574,(R u68 Z160 68)⟩,⟨Z887,Z4451,Z887,Z887⟩,⟨(R u64 Z1621 64),(R Z5476 u43 43),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6453,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3738,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1099,Z4632,Z1099,Z1099⟩,⟨(R u4 Z1833 4),Z5626,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),(R Z6674 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4062,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1274 121),Z4998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2004,Z5990,Z2004,Z2004⟩,⟨(R Z2907 u128 128),Z6961,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z722,(R Z4298 u90 90),Z722,Z722⟩,⟨Z1478,(R Z5316 u90 90),Z1478,Z1478⟩,⟨(R (R (R Z2267 u43 43) u48 48) u60 60),Z6218,(R (R (R Z2267 u43 43) u48 48) u60 60),(R (R (R Z2267 u43 43) u48 48) u60 60)⟩,⟨(R Z3259 u128 128),Z7255,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7393,(R u65 Z20 65)⟩,⟨Z751,Z4355,Z751,Z751⟩,⟨(R u78 Z1529 78),(R Z5351 u90 90),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6302,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩⟩,⟨⟨(R u1 Z192 1),Z3583,Z7745,(R u1 Z192 1)⟩,⟨(R u87 Z961 87),Z4493,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u1 Z1663 1),(R Z5523 u43 43),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2622,Z6541,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1158 87),Z4707,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z6797,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,⟨Z1358,(R Z5075 u90 90),Z1358,Z1358⟩,⟨(R Z2052 u48 48),Z6070,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2939 121),Z7076,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,Z7444,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u78 Z786 78),Z4397,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u87 Z1581 87),(R Z5407 u90 90),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u112 Z2433 112),Z6336,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3651,(R Z7810 u108 108),(R u78 Z262 78)⟩,⟨(R u68 Z1006 68),Z4533,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1760 u106 106),Z5560,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z6570,Z2679,Z2679⟩⟩,⟨⟨Z523,Z3854,Z523,Z523⟩,⟨Z1182,(R Z4940 u90 90),Z1182,Z1182⟩,⟨Z1947,(R Z5795 u43 43),Z1947,Z1947⟩,⟨(R u53 Z2809 53),Z6859,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z694 78),Z4168,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1391,Z5115,Z1391,Z1391⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R u121 Z3036 121),Z7148,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3475,Z7509,(R u4 Z147 4)⟩,⟨(R u65 Z840 65),Z4426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1602,Z5438,Z1602,Z1602⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6386,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨Z329,Z3712,Z329,Z329⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4605 u43 43),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1808,Z5597,Z1808,Z1808⟩,⟨(R u124 Z2709 124),Z6616,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1219,Z4979,Z1219,Z1219⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,⟨(R u64 Z2876 64),Z6924,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z710,(R Z4265 u90 90),Z710,Z710⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R (R u42 Z2162 42) u58 58),Z6178,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7199,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,Z7639,(R u68 Z164 68)⟩,⟨(R Z911 u90 90),Z4456,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u64 Z1625 64),Z5487,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2573,Z6462,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z371 68),Z3756,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1103,Z4636,Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z5638,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6690,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,⟨(R u121 Z1280 121),Z5006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2009,Z6002,Z2009,Z2009⟩,⟨(R u57 Z2920 57),Z6992,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z732,(R Z4311 u90 90),Z732,Z732⟩,⟨Z1495,(R Z5327 u90 90),Z1495,Z1495⟩,⟨(R Z2316 u61 61),Z6236,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7268,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7415,(R u65 Z24 65)⟩,⟨Z755,Z4367,Z755,Z755⟩,⟨Z1553,(R Z5357 u90 90),Z1553,Z1553⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6312,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3589,Z7755,(R u65 Z208 65)⟩,⟨(R u4 Z976 4),Z4498,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2636,Z6548,Z2636,Z2636⟩⟩,⟨⟨Z436,Z3805,Z436,Z436⟩,⟨(R u87 Z1163 87),Z4719,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1913 117),(R Z5717 u43 43),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z6813 u108 108),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4134,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1369,(R Z5084 u90 90),Z1369,Z1369⟩,⟨(R u112 Z2058 112),(R Z6082 u108 108),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2943 121),Z7091,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,Z7457,(R u68 (R u65 Z63 65) 68)⟩,⟨Z792,Z4404,Z792,Z792⟩,⟨(R u87 Z1587 87),Z5419,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u112 Z2437 112),Z6350,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z281,Z3677,(R Z7843 u108 108),Z281⟩,⟨(R u68 Z1013 68),Z4549,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1764 u106 106),Z5572,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2692 u60 60),(R Z6582 u108 108),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨(R Z1204 u23 23),Z4953,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1951,(R Z5807 u43 43),Z1951,Z1951⟩,⟨(R u117 Z2833 117),Z6901,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4174,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1395,Z5121,Z1395,Z1395⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3040 121),Z7168,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3489,Z7525,(R u4 Z151 4)⟩,⟨(R u65 Z854 65),Z4437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1611,(R Z5445 u43 43),Z1611,Z1611⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6410,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1076,(R Z4618 u43 43),Z1076,Z1076⟩,⟨Z1816,Z5603,Z1816,Z1816⟩,⟨(R u53 Z2722 53),(R Z6634 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3922,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1224,Z4985,Z1224,Z1224⟩,⟨Z1985,Z5966,Z1985,Z1985⟩,⟨Z2891,Z6936,Z2891,Z2891⟩⟩,⟨⟨Z714,(R (R Z4280 u43 43) u90 90),Z714,Z714⟩,⟨Z1461,(R Z5164 u43 43),Z1461,Z1461⟩,⟨Z2234,Z6194,Z2234,Z2234⟩,⟨(R u62 (R (R Z3183 u58 58) u61 61) 62),Z7238,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3548,Z7683,(R u68 Z168 68)⟩,⟨(R Z916 u90 90),Z4469,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1635,Z5499,Z1635,Z1635⟩,⟨(R Z2585 u58 58),(R Z6476 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z378 68),Z3778,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1115,Z4673,Z1115,Z1115⟩,⟨(R u68 Z1857 68),Z5646,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R Z6726 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4086 u43 43),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1296,(R Z5023 u43 43),Z1296,Z1296⟩,⟨Z2016,(R Z6010 u108 108),Z2016,Z2016⟩,⟨(R u57 Z2927 57),Z7005,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z737,Z4321,Z737,Z737⟩,⟨Z1499,(R Z5332 u90 90),Z1499,Z1499⟩,⟨(R Z2321 u61 61),Z6254,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u64 (R (R Z3289 u48 48) u60 60) 64),Z7288,(R u64 (R (R Z3289 u48 48) u60 60) 64),(R u64 (R (R Z3289 u48 48) u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3380,Z7428,(R u65 Z28 65)⟩,⟨Z766,Z4372,Z766,Z766⟩,⟨Z1559,(R Z5369 u90 90),Z1559,Z1559⟩,⟨Z2417,Z6322,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z219 65),Z3595,Z7763,(R u65 Z219 65)⟩,⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨Z2649,Z6553,Z2649,Z2649⟩⟩,⟨⟨(R Z461 u14 14),Z3829,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1172 87),Z4908,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R Z6834 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4145,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1375,Z5098,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z6106,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2999,(R Z7123 u108 108),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,Z7471,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4417,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1591,Z5426,Z1591,Z1591⟩,⟨Z2445,Z6361,Z2445,Z2445⟩⟩,⟨⟨(R Z306 u23 23),Z3686,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u53 Z1030 53),(R Z4590 u43 43),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1789 u43 43),Z5580,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2698,Z6594,Z2698,Z2698⟩⟩,⟨⟨Z540,Z3877,Z540,Z540⟩,⟨(R u87 Z1210 87),Z4965,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1962,Z5824,Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z6908,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z702 78),Z4188,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1425,(R Z5129 u43 43),Z1425,Z1425⟩,⟨(R u42 Z2140 42),(R Z6150 u108 108),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7180,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3498,Z7535,(R u4 Z155 4)⟩,⟨Z877,Z4446,Z877,Z877⟩,⟨(R u64 Z1615 64),Z5453,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1090,Z4626,Z1090,Z1090⟩,⟨(R u4 Z1825 4),(R Z5619 u43 43),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z6656 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3958,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1235,Z4991,Z1235,Z1235⟩,⟨Z1998,Z5978,Z1998,Z1998⟩,⟨Z2898,(R Z6941 u108 108),Z2898,Z2898⟩⟩,⟨⟨Z718,(R Z4290 u90 90),Z718,Z718⟩,⟨(R Z1471 u61 61),Z5179,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2238 u108 108),Z6210,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3237 u61 61),Z7251,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3566,Z7733,(R u68 Z172 68)⟩,⟨(R Z940 u23 23),(R Z4478 u43 43),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1646,Z5510,Z1646,Z1646⟩,⟨Z2602,Z6493,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z389 1),Z3784,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1123,Z4678,Z1123,Z1123⟩,⟨Z1871,Z5659,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6754,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4097,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1311 u58 58),Z5035,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2025,Z6034,Z2025,Z2025⟩,⟨(R u121 Z2931 121),Z7037,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z743,(R Z4336 u43 43),Z743,Z743⟩,⟨Z1505,(R Z5339 u90 90),Z1505,Z1505⟩,⟨Z2344,(R Z6274 u108 108),Z2344,Z2344⟩,⟨Z3323,Z7303,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3341,Z7366,(R u1 Z12 1)⟩,⟨Z748,Z4350,Z748,Z748⟩,⟨(R u62 Z1515 62),(R Z5346 u90 90),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u42 Z2353 42),Z6296,(R u42 Z2353 42),(R u42 Z2353 42)⟩⟩,⟨⟨(R u1 Z180 1),Z3574,Z7742,(R u1 Z180 1)⟩,⟨(R u87 Z954 87),Z4489,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1656 u128 128),Z5517,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2611,Z6537,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),Z3794,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨(R u53 Z1891 53),(R Z5679 u43 43),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R Z6788 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z637,Z4117,Z637,Z637⟩,⟨Z1348,Z5050,Z1348,Z1348⟩,⟨Z2030,Z6061,Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z7053,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R Z7439 u108 108),(R u65 Z33 65)⟩,⟨(R Z783 u48 48),(R Z4386 u43 43),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1569,(R Z5393 u90 90),Z1569,Z1569⟩,⟨(R u112 Z2430 112),(R Z6332 u108 108),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z251,Z3644,(R Z7803 u108 108),Z251⟩,⟨(R u68 Z999 68),Z4524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z1729 42),(R Z5554 u43 43),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2666,Z6561,Z2666,Z2666⟩⟩,⟨⟨(R Z515 u43 43),Z3839,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u87 Z1179 87),Z4920,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1944,Z5749,Z1944,Z1944⟩,⟨(R Z2805 u126 126),Z6844,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4160,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1388,Z5110,Z1388,Z1388⟩,⟨(R u112 Z2073 112),Z6122,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7133,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,Z7491,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z814 1),Z4422,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1596 87),(R Z5434 u43 43),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 Z2484 112),Z6372,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z322,Z3696,Z322,Z322⟩,⟨(R u117 Z1058 117),(R Z4601 u43 43),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1802,Z5592,Z1802,Z1802⟩,⟨Z2704,(R Z6610 u108 108),Z2704,Z2704⟩⟩,⟨⟨Z546,Z3882,Z546,Z546⟩,⟨(R u87 Z1216 87),Z4974,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1973,Z5859,Z1973,Z1973⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6917,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z707,(R Z4261 u90 90),Z707,Z707⟩,⟨(R u124 Z1438 124),Z5137,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u42 Z2154 42),Z6170,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7196,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,(R Z7592 u108 108),(R u68 Z161 68)⟩,⟨Z888,Z4452,Z888,Z888⟩,⟨(R u64 Z1622 64),(R Z5477 u43 43),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6454,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3739,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1100,Z4633,Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5627,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6678 u108 108),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z589 68),Z4066,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1276 121),Z5001,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2005,Z5994,Z2005,Z2005⟩,⟨(R Z2909 u128 128),Z6976,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z723,(R Z4300 u90 90),Z723,Z723⟩,⟨Z1481,(R Z5319 u90 90),Z1481,Z1481⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨(R Z3260 u128 128),Z7259,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7401,(R u65 Z21 65)⟩,⟨Z752,Z4356,Z752,Z752⟩,⟨(R u78 Z1534 78),(R Z5352 u90 90),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2376 112),Z6304,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3585,Z7746,(R u65 Z202 65)⟩,⟨Z967,Z4494,Z967,Z967⟩,⟨(R u65 Z1689 65),Z5524,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6544,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3800,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1160 87),Z4708,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z6802,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4126 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1359,(R Z5077 u90 90),Z1359,Z1359⟩,⟨(R Z2054 u48 48),Z6072,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2940 121),(R Z7077 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7449,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u78 Z787 78),Z4398,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1582,(R Z5411 u90 90),Z1582,Z1582⟩,⟨(R u112 Z2434 112),Z6338,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3671,Z7812,(R u78 Z268 78)⟩,⟨(R u68 Z1008 68),Z4537,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1761,Z5561,Z1761,Z1761⟩,⟨Z2689,Z6576,Z2689,Z2689⟩⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,⟨Z1195,(R Z4948 u90 90),Z1195,Z1195⟩,⟨Z1948,(R Z5802 u43 43),Z1948,Z1948⟩,⟨(R u53 Z2817 53),Z6884,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z695 78),Z4169,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1392,Z5116,Z1392,Z1392⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6132,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z3037 121),Z7149,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3477,Z7510,(R u4 Z148 4)⟩,⟨(R u65 Z843 65),(R Z4433 u43 43),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u112 (R Z2502 u108 108) 112),Z6394,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩⟩,⟨⟨Z334,Z3713,Z334,Z334⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4606 u43 43),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1813,(R Z5599 u43 43),Z1813,Z1813⟩,⟨(R u124 Z2710 124),Z6618,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1221,Z4980,Z1221,Z1221⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨Z2878,Z6928,Z2878,Z2878⟩⟩,⟨⟨Z711,(R Z4266 u90 90),Z711,Z711⟩,⟨Z1450,(R Z5157 u43 43),Z1450,Z1450⟩,⟨Z2228,Z6182,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7205,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3534,Z7640,(R u68 Z165 68)⟩,⟨Z913,Z4465,Z913,Z913⟩,⟨(R u64 Z1626 64),Z5494,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2576,Z6464,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z372 68),Z3763,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1110,Z4645,Z1110,Z1110⟩,⟨(R u68 Z1848 68),Z5639,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6714,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,⟨(R Z1282 u90 90),Z5008,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2010,Z6004,Z2010,Z2010⟩,⟨(R u57 Z2921 57),Z6997,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z733,(R Z4312 u90 90),Z733,Z733⟩,⟨Z1496,(R Z5328 u90 90),Z1496,Z1496⟩,⟨(R Z2318 u61 61),Z6246,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7274,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R Z7418 u108 108),(R u65 Z25 65)⟩,⟨Z756,Z4368,Z756,Z756⟩,⟨Z1554,(R Z5358 u90 90),Z1554,Z1554⟩,⟨Z2401,Z6316,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z212 65),Z3591,Z7757,(R u65 Z212 65)⟩,⟨(R u4 Z978 4),Z4509,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),Z5531,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R Z6549 u108 108),Z2637,Z2637⟩⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,⟨(R u87 Z1164 87),Z4720,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1914 117),(R Z5721 u43 43),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6814,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z683 78),Z4138,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1370,(R Z5087 u90 90),Z1370,Z1370⟩,⟨Z2059,(R Z6084 u108 108),Z2059,Z2059⟩,⟨(R u121 Z2944 121),Z7097,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,Z7458,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 Z793 112),Z4405,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u87 Z1588 87),Z5420,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2438,Z6354,Z2438,Z2438⟩⟩,⟨⟨(R Z302 u23 23),Z3682,(R Z7844 u108 108),(R Z302 u23 23)⟩,⟨(R u68 Z1015 68),Z4550,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z5573,Z1765,Z1765⟩,⟨Z2693,(R Z6584 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,⟨(R Z1205 u23 23),Z4954,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1954,(R Z5810 u43 43),Z1954,Z1954⟩,⟨(R u117 Z2834 117),Z6902,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z699 78),Z4185,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1415,Z5123,Z1415,Z1415⟩,⟨(R u121 Z2126 121),Z6140,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3041 121),Z7173,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3491,Z7527,(R u4 Z152 4)⟩,⟨Z859,Z4438,Z859,Z859⟩,⟨Z1612,Z5448,Z1612,Z1612⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6412,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3727,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1082,(R Z4619 u43 43),Z1082,Z1082⟩,⟨Z1817,Z5604,Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R Z6636 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3926,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1226,Z4986,Z1226,Z1226⟩,⟨Z1986,Z5970,Z1986,Z1986⟩,⟨Z2892,Z6937,Z2892,Z2892⟩⟩,⟨⟨Z715,(R Z4281 u90 90),Z715,Z715⟩,⟨Z1464,Z5166,Z1464,Z1464⟩,⟨Z2235,Z6196,Z2235,Z2235⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R Z7707 u108 108),(R u68 Z169 68)⟩,⟨Z917,Z4470,Z917,Z917⟩,⟨Z1637,Z5502,Z1637,Z1637⟩,⟨Z2598,Z6478,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z379 68),Z3780,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1116,Z4674,Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z5649,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6727,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4088 u43 43),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1302,(R Z5025 u43 43),Z1302,Z1302⟩,⟨Z2018,Z6014,Z2018,Z2018⟩,⟨(R u57 Z2928 57),Z7006,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z738,Z4322,Z738,Z738⟩,⟨Z1500,(R Z5334 u90 90),Z1500,Z1500⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨Z3317,Z7297,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,Z7430,(R u65 Z29 65)⟩,⟨(R Z779 u14 14),Z4373,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1560,(R Z5372 u90 90),Z1560,Z1560⟩,⟨Z2421,Z6324,Z2421,Z2421⟩⟩,⟨⟨Z225,Z3596,Z7764,Z225⟩,⟨(R u4 Z986 4),(R Z4517 u43 43),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z1717 42),Z5538,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2660,Z6554,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z467 78),Z3830,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u87 Z1175 87),Z4909,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1933,Z5728,Z1933,Z1933⟩,⟨(R u117 Z2783 117),Z6835,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z687 78),Z4146,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1377,Z5101,Z1377,Z1377⟩,⟨Z2066,Z6110,Z2066,Z2066⟩,⟨(R u57 Z3010 57),Z7124,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,Z7476,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u112 (R u78 Z800 78) 112),Z4418,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1592,Z5427,Z1592,Z1592⟩,⟨Z2446,Z6362,Z2446,Z2446⟩⟩,⟨⟨(R u87 Z310 87),Z3689,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u53 Z1032 53),(R Z4592 u43 43),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1790 u43 43),Z5583,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2699,Z6602,Z2699,Z2699⟩⟩,⟨⟨Z541,Z3878,Z541,Z541⟩,⟨(R u87 Z1211 87),Z4966,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1963,Z5827,Z1963,Z1963⟩,⟨(R u117 Z2844 117),Z6909,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4254 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1426,Z5130,Z1426,Z1426⟩,⟨(R u42 Z2145 42),(R Z6152 u108 108),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7184,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3500,Z7542,(R u4 Z157 4)⟩,⟨Z879,Z4448,Z879,Z879⟩,⟨(R u64 Z1616 64),Z5458,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6430 u108 108),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1093,Z4628,Z1093,Z1093⟩,⟨(R u4 Z1827 4),(R Z5620 u43 43),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6658,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3970,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u57 Z1239 57),(R Z4993 u43 43),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2000,Z5982,Z2000,Z2000⟩,⟨Z2901,Z6942,Z2901,Z2901⟩⟩,⟨⟨Z719,(R Z4292 u90 90),Z719,Z719⟩,⟨(R Z1472 u61 61),Z5182,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2239 u108 108),Z6212,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3256,(R Z7252 u108 108),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3568,Z7735,(R u68 Z173 68)⟩,⟨Z941,(R Z4480 u43 43),Z941,Z941⟩,⟨Z1649,(R Z5512 u43 43),Z1649,Z1649⟩,⟨Z2606,Z6502,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z392 1),Z3786,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1124,Z4689,Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z5662,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6756,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4100,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1312 u58 58),Z5042,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2026,Z6038,Z2026,Z2026⟩,⟨(R u121 Z2932 121),Z7038,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z744,Z4337,Z744,Z744⟩,⟨(R u62 Z1507 62),(R Z5340 u90 90),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2345,Z6277,Z2345,Z2345⟩,⟨Z3325,Z7304,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30945 ok30945)
