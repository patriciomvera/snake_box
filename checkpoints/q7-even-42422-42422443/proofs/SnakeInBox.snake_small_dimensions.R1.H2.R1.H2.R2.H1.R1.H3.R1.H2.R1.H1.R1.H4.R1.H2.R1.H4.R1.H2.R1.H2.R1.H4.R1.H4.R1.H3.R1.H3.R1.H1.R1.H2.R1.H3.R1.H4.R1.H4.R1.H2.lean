import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s32692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94561624227845) (lf 999920075367235632) (lf 90117)) (node (lf 3825606697) (lf 1035922479812231212) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 1022435872199081998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 6125012664882062114830) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 963882479503720524) (lf 1044956074325377112) (lf 10403045515)) (node (lf 105015240155303) (lf 1035930175722176566) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775721031) (lf 1022439171941974048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 8191102048734865047574) (lf 3211529) (lf 3211529))) (node (node (lf 1253523) (lf 95665833492508) (lf 1253523) (lf 1253523)) (node (lf 9224218816401005428890) (lf 1026922976333529146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832795852) (lf 855787289937690684) (lf 14832795852) (lf 14832795852)) (node (lf 3473723) (lf 738678303577374752) (lf 3473723) (lf 3473723))) (node (node (lf 14966841495) (lf 783720896786710572) (lf 14966841495) (lf 14966841495)) (node (lf 98531217821732469624815622) (lf 1035947768579670106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 1044959923018727518) (lf 15638257893) (lf 15638257893)) (node (lf 3285391) (lf 8191210142822503530532) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 95661135872007) (lf 120960238354488) (lf 1335443)) (node (lf 12550774955) (lf 7527109347266800336942) (lf 12550774955) (lf 12550774955)) (node (lf 16040845511) (lf 1022424877619511318) (lf 16040845511) (lf 16040845511)) (node (lf 1859763) (lf 990883187016384526) (lf 1859763) (lf 1859763))) (node (node (lf 112159850864778) (lf 1026940570868416602) (lf 112159850864778) (lf 112159850864778)) (node (lf 62125695672337) (lf 1035945568885194806) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1022413883576811558) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 8191210135125922136086) (lf 3211543) (lf 3211543))) (node (node (lf 3825475609) (lf 981886979388424220) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 8486457149184428113996) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315872) (lf 999902478013808700) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227975) (lf 990888685782564896) (lf 3227975) (lf 3227975))) (node (node (lf 1319065) (lf 981879282806997036) (lf 1319065) (lf 1319065)) (node (lf 5973286981) (lf 1035953267077333092) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 7969687071156861091852) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3219847) (lf 882796790993584166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 57349) (lf 102258474139655) (lf 7969930291925018607676) (lf 57349)) (node (lf 90673421238057828838834188) (lf 8043735274921919152174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226405969936) (lf 846761398985261082) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577781975) (lf 990895281644470286) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 126452897808486) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 125352647884854) (lf 1532083) (lf 1532083)) (node (lf 12691760790363645214744) (lf 846773493613166640) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195173) (lf 720660606532976666) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 1026937269984591900) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 981901274516242516) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1130531062570352702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227993) (lf 7969849211738563002400) (lf 3227993) (lf 3227993))) (node (node (lf 95119098552483) (lf 837764097147093036) (lf 95119098552483) (lf 95119098552483)) (node (lf 5167996995) (lf 1022413881831981068) (lf 5167996995) (lf 5167996995)) (node (lf 1941613) (lf 990883186882166796) (lf 1941613) (lf 1941613)) (node (lf 94560953008135) (lf 7969930279830390702118) (lf 94560953008135) (lf 94560953008135)))) (node (node (node (lf 1253521) (lf 981886979388424197) (lf 8191327250706466537534) (lf 1253521)) (node (lf 8707709976289488437388) (lf 95665028595758) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 124805307629600) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050675347516) (lf 990876590483390486) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14026940557) (lf 94564442800156) (lf 14026940557) (lf 14026940557)) (node (lf 1405154423445192728) (lf 8043735281518988918842) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12765696389844702937114) (lf 1044959919931719728) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211569) (lf 999883785980280858) (lf 3211569) (lf 3211569))) (node (node (lf 12819112091) (lf 119855223881756) (lf 12819112091) (lf 12819112091)) (node (lf 117111747289283) (lf 1035945568885276758) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288167) (lf 1022435876628267088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391845) (lf 8560289137286418513952) (lf 3391845) (lf 3391845))) (node (node (lf 127004935774371) (lf 963864885774172204) (lf 127004935774371) (lf 127004935774371)) (node (lf 12248998395249496195084) (lf 1022399588314824718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584210991) (lf 990895281510252556) (lf 7584210991) (lf 7584210991)) (node (lf 6442680325) (lf 7674701315354766327856) (lf 6442680325) (lf 6442680325))))) (node (node (node (node (lf 155659) (lf 918828887084204039) (lf 936852081955274808) (lf 155659)) (node (lf 11879653543) (lf 94566456721452) (lf 11879653543) (lf 11879653543)) (node (lf 14027415751) (lf 1130525561790906382) (lf 14027415751) (lf 14027415751)) (node (lf 811091) (lf 6125039686479826386958) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 963886877550231636) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 954875276826345526) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 1022413883442593828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326217) (lf 846759197344727062) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 116553870131228) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 102263037886522) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 1022424880169648188) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309885) (lf 747685502832132128) (lf 3309885) (lf 3309885))) (node (node (lf 999903581619568790) (lf 7895990184446622285868) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15503794375) (lf 119855224062042) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 6936615359831718608908) (lf 15638241449) (lf 15638241449)) (node (lf 3457393) (lf 7969930278730879074340) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106501) (lf 837765197262700590) (lf 999917870841004088) (lf 106501)) (node (lf 11745452171) (lf 837765194645454894) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159878) (lf 1022435872735952918) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389566549) (lf 7969786151448175050766) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 119855089664005) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 119853210615862) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191327264458147414166) (lf 1130506871703568422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326231) (lf 7969885235038023893014) (lf 3326231) (lf 3326231))) (node (node (lf 10805780631) (lf 102262098051100) (lf 10805780631) (lf 10805780631)) (node (lf 1564859) (lf 8043744298613848326220) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 1022424880303865918) (lf 827491) (lf 827491)) (node (lf 3375437) (lf 855771894291824672) (lf 3375437) (lf 3375437))) (node (node (lf 11208532131) (lf 94565516623916) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 126452159610982) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 7231844329804901122060) (lf 1941707) (lf 1941707)) (node (lf 3441021) (lf 7010609516003201613862) (lf 3441021) (lf 3441021)))) (node (node (node (lf 598023) (lf 7516635143) (lf 8191327249606954909756) (lf 598023)) (node (lf 103915728511141) (lf 954858786970566702) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912656949392) (lf 1022431474957811738) (lf 114912656949392) (lf 114912656949392)) (node (lf 1908953) (lf 990896381156114446) (lf 1908953) (lf 1908953))) (node (node (lf 2214731789) (lf 8322416645) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8322416694) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 1022424879364341808) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 6936723453919357091866) (lf 3211559) (lf 3211559))) (node (node (lf 981886983751221386) (lf 981902372551442460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 116555749523540) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1022435875822960708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359067) (lf 7969876233336327274528) (lf 3359067) (lf 3359067))) (node (node (lf 15369281699) (lf 918828889500385324) (lf 15369281699) (lf 15369281699)) (node (lf 1679563) (lf 1022421578413490188) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 7969786150348663422988) (lf 7584194605) (lf 7584194605)) (node (lf 95666571690012) (lf 999920074696146982) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1646745) (lf 1026922976333217797) (lf 7674737355146901635140) (lf 1646745)) (node (lf 26941189316623) (lf 1026916381008625710) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287650886656082) (lf 1022421579755667488) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 14093884496544902398014) (lf 7010483406417541988374) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7674638256168252850316) (lf 94566321848348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 954865383906115642) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 138001460478008) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408183) (lf 8191201130125690634266) (lf 3408183) (lf 3408183))) (node (node (lf 14966595735) (lf 8322285596) (lf 14966595735) (lf 14966595735)) (node (lf 125907840344261) (lf 8486529212276024311894) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 7674638258362913259556) (lf 3424615) (lf 3424615))) (node (node (lf 8486285992611741450374) (lf 8412697176895033917484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 1022408384407977998) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 990900779068473356) (lf 1958119) (lf 1958119)) (node (lf 125351036682247) (lf 8560145030894435418160) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667397) (lf 1044938474622779448) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 963865983540707374) (lf 15637815465) (lf 15637815465)) (node (lf 16040730823) (lf 1130491477466808342) (lf 16040730823) (lf 16040730823)) (node (lf 2056439) (lf 7674566188674247294990) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 116556554731525) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 112158642372662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326221) (lf 7010609507207108591638) (lf 3326221) (lf 3326221))) (node (node (lf 10256777044238889312262) (lf 125351036895260) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1423205656064000028) (lf 1026922978078392378) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 14967070935) (lf 1022431477239513148) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 7969741125347505913888) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 8486285994806401679404) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 125352782102624) (lf 15503909063) (lf 15503909063)) (node (lf 893003) (lf 990869992742436876) (lf 893003) (lf 893003)) (node (lf 3391859) (lf 6936768496512700645414) (lf 3391859) (lf 3391859)))) (node (node (node (lf 122887) (lf 1035923578652311557) (lf 7969849227131725791292) (lf 122887)) (node (lf 1417261) (lf 837765196524503086) (lf 1417261) (lf 1417261)) (node (lf 1071978771065127054) (lf 1130525562327777302) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8523800679) (lf 882783596854050830) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956875) (lf 9060614240) (lf 9731956875) (lf 9731956875)) (node (lf 11879702673) (lf 119855223881782) (lf 11879702673) (lf 11879702673)) (node (lf 9076798001593970114710) (lf 1022425978204897318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 990906277297782806) (lf 3391773) (lf 3391773))) (node (node (lf 14563942553) (lf 963882476215304220) (lf 14563942553) (lf 14563942553)) (node (lf 1564861) (lf 981896875395989580) (lf 1564861) (lf 1564861)) (node (lf 1876195) (lf 1130517868430622782) (lf 1876195) (lf 1876195)) (node (lf 3178833) (lf 999887084515164192) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 7822257251347178405932) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 124805710831654) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 8191075021639542636556) (lf 1958091) (lf 1958091)) (node (lf 3359103) (lf 7231979452087373643814) (lf 3359103) (lf 3359103)))) (node (node (node (lf 335897) (lf 9060712502) (lf 990899682912272446) (lf 335897)) (node (lf 130304812916909) (lf 963865986091106350) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 138003474497562) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 7969930266636251168782) (lf 1007707) (lf 1007707))) (node (node (lf 5436088337) (lf 9060728944) (lf 5436088337) (lf 5436088337)) (node (lf 1548453) (lf 7896125300132025040954) (lf 1548453) (lf 1548453)) (node (lf 14564368537) (lf 1022431476434206768) (lf 14564368537) (lf 14564368537)) (node (lf 3375405) (lf 6936768489915630878746) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477261) (lf 117655261069340) (lf 33537319477261) (lf 33537319477261)) (node (lf 8338874188302428700867) (lf 1035944470044786772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 1022439174357893188) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 990900780410650656) (lf 3539291) (lf 3539291))) (node (node (lf 15369347237) (lf 8412670155297269645356) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 1130512367516958732) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 855760899175546892) (lf 8389500973) (lf 8389500973)) (node (lf 102258473926663) (lf 1044931877552980016) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 1006739467) (lf 1035930177937129530) (lf 990910678565584966) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 95665968250926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832804051) (lf 1022425977802244128) (lf 14832804051) (lf 14832804051)) (node (lf 3195139) (lf 7969714098252183502870) (lf 3195139) (lf 3195139))) (node (node (lf 1269907) (lf 918829986595848220) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 963872582355566650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 138002668585016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211577) (lf 990899680496353306) (lf 3211577) (lf 3211577))) (node (node (lf 10403111055) (lf 125352647884828) (lf 10403111055) (lf 10403111055)) (node (lf 1026932878649893058) (lf 117656200806486) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 138003475005528) (lf 1908841) (lf 1908841)) (node (lf 3211625) (lf 972867685371543588) (lf 3211625) (lf 3211625))) (node (node (lf 1384489) (lf 981879285223211052) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1022420479036063758) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992464) (lf 8191327223218675843084) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 126452897726492) (lf 8191237171017337569328) (lf 126452897726492) (lf 126452897726492))))) (node (node (node (node (lf 1597575) (lf 94566321848325) (lf 999903577189630008) (lf 1597575)) (node (lf 3959791659) (lf 1035923578652377134) (lf 3959791659) (lf 3959791659)) (node (lf 16040730767) (lf 846759199962005526) (lf 16040730767) (lf 16040730767)) (node (lf 2056419) (lf 6936723447322287325198) (lf 2056419) (lf 2056419))) (node (node (lf 112709673787531) (lf 117655261069319) (lf 112709673787531) (lf 112709673787531)) (node (lf 1450033) (lf 116556688949302) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1130522264732368932) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 8191201127926667378710) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 8456159260) (lf 1253401) (lf 1253401)) (node (lf 1548461) (lf 102262903799866) (lf 1548461) (lf 1548461)) (node (lf 53332690018337) (lf 1130522266342981692) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293509) (lf 6936768493214165762080) (lf 3293509) (lf 3293509))) (node (node (lf 1297089471455658008) (lf 837764092583657516) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5436416071) (lf 8322416736) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 990874390789013516) (lf 909355) (lf 909355)) (node (lf 3277173) (lf 8191147093527231856678) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1171591) (lf 95665967710213) (lf 7674728343549600366652) (lf 1171591)) (node (lf 33538124849165) (lf 8412634127599762243630) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1022408385213284378) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798647) (lf 120955808972814) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171595) (lf 9060728928) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 8322285622) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 138003474595878) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 8191327228716233981974) (lf 3244321) (lf 3244321))) (node (node (lf 10404368996933625331722) (lf 112158508154908) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548465) (lf 1035940071998275660) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 138003474792510) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7969840204539308245024) (lf 3359063) (lf 3359063))) (node (node (lf 10773096719422698307588) (lf 8412553061706957799468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564335817) (lf 1022401787203895308) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 990882087370522636) (lf 2056395) (lf 2056395)) (node (lf 3473791) (lf 990896382766727206) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1187975) (lf 918836583665713157) (lf 990906279982137406) (lf 1187975)) (node (lf 8707709976289488486564) (lf 981880383795314734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1022408385615937568) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756268) (lf 8191327224318187470862) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879456911) (lf 918828887084204060) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 8486421110491804434490) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909840411) (lf 124809335144496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 846761396367982618) (lf 3522861) (lf 3522861))) (node (node (lf 1279055281468424204) (lf 1026940568519524380) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926090784102505085681668) (lf 8412697199984778100822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1130522267014070342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 990910676015448096) (lf 3408225) (lf 3408225))) (node (node (lf 56628540203047) (lf 8043744281021662281772) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 124809334849548) (lf 14698504331) (lf 14698504331)) (node (lf 130307430383788) (lf 999876089398886412) (lf 130307430383788) (lf 130307430383788)) (node (lf 116557292929052) (lf 7969840213335401267248) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 9597722763) (lf 102263642095674) (lf 999920077514719312) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 963872580610506806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564368581) (lf 1022435873407041568) (lf 14564368581) (lf 14564368581)) (node (lf 3514795) (lf 6936723451720333836310) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 95663954444316) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 8486484160886587736122) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733455565) (lf 16846127160) (lf 121510733455565) (lf 121510733455565)) (node (lf 3326265) (lf 990910675612794906) (lf 3326265) (lf 3326265))) (node (node (lf 14966546575) (lf 126452293746716) (lf 14966546575) (lf 14966546575)) (node (lf 1630279) (lf 119855089713242) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 124809469722718) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342697) (lf 990895283120865316) (lf 3342697) (lf 3342697))) (node (node (lf 7046766631) (lf 94566456492076) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1022424877082640398) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 6124994650483552600078) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 8321728519) (lf 8191291214212866113584) (lf 8321728519) (lf 8321728519)))))) (node (node (node (node (node (lf 90119) (lf 837764092583575557) (lf 1044956071641022512) (lf 90119)) (node (lf 7046832169) (lf 1035922480751755308) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 1130522263255973902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7010456380421731205134) (lf 974947) (lf 974947))) (node (node (lf 11476885643) (lf 1035940071326973957) (lf 8560289168072744091736) (lf 11476885643)) (node (lf 97318524477583) (lf 102262098051126) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 1130525562998865952) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 6936768487716607623190) (lf 3227913) (lf 3227913))) (node (node (lf 1745043) (lf 95665967710236) (lf 1745043) (lf 1745043)) (node (lf 9224227823600260169882) (lf 1035930175722487866) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1022421581634715708) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 7231862355198526914592) (lf 3506491) (lf 3506491))) (node (node (lf 14966841487) (lf 6862972516317008347180) (lf 14966841487) (lf 14966841487)) (node (lf 13490512067) (lf 1035947769384976474) (lf 13490512067) (lf 13490512067)) (node (lf 15638257865) (lf 1130531064717836382) (lf 15638257865) (lf 15638257865)) (node (lf 3375473) (lf 7674728330355460833316) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 95666571755566) (lf 999913472794427448) (lf 1597587)) (node (lf 11611234443) (lf 7822257252446690033710) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 1022425977131155478) (lf 14966907023) (lf 14966907023)) (node (lf 1728691) (lf 8191102044336818536462) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401546) (lf 1035947767908483077) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 117655261069366) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 124805710282790) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 8560145016600784257046) (lf 3227927) (lf 3227927))) (node (node (lf 5972959257) (lf 102261024309276) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 954875278705459276) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 1130525564877914172) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 8191147090228696973344) (lf 3260743) (lf 3260743))) (node (node (lf 1319057) (lf 94564442882092) (lf 1319057) (lf 1319057)) (node (lf 7047028805) (lf 125352647983204) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 990876589812301836) (lf 1958125) (lf 1958125)) (node (lf 3375485) (lf 936839987327336486) (lf 3375485) (lf 3375485)))) (node (node (node (lf 139271) (lf 102263641554998) (lf 990906279847919676) (lf 139271)) (node (lf 97318390292645) (lf 954858784957300782) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078722576) (lf 1022420479841370138) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023657) (lf 8191201123528620867598) (lf 2023657) (lf 2023657))) (node (node (lf 2214731791) (lf 126452159528965) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 125352782102582) (lf 1466531) (lf 1466531)) (node (lf 12691792317210438467608) (lf 1022420481317765168) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227941) (lf 7969714100451206758426) (lf 3227941) (lf 3227941))) (node (node (lf 14698373275) (lf 116555749425180) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 981901275321548884) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1022425980218163268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277145) (lf 990896382364074016) (lf 3277145) (lf 3277145))) (node (node (lf 11342749859) (lf 7822338316140471222316) (lf 11342749859) (lf 11342749859)) (node (lf 6107537483) (lf 124803965452300) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 6936768482219049484300) (lf 7584194661) (lf 7584194661)) (node (lf 94567060045852) (lf 990906278371524646) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 1384593) (lf 981886982408585274) (lf 999920076306759742) (lf 1384593)) (node (lf 1433647) (lf 95665833902126) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 137999447162912) (lf 14698569875) (lf 14698569875)) (node (lf 1711436585663037500) (lf 6125039690877872898070) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11879587985) (lf 1026915279751708700) (lf 11879587985) (lf 11879587985)) (node (lf 171527639580696) (lf 954865382027067450) (lf 171527639580696) (lf 171527639580696)) (node (lf 12765696388194831515674) (lf 103360737280056) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 7010609509406131847194) (lf 3244337) (lf 3244337))) (node (node (lf 14966595739) (lf 125351037239324) (lf 14966595739) (lf 14966595739)) (node (lf 125907840311491) (lf 117655261151318) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 1130522267685158992) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 747687701855387684) (lf 3424613) (lf 3424613))) (node (node (lf 127005338443943) (lf 963864886579478572) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386380) (lf 1022405085873045518) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 8191201122429109239820) (lf 8523735143) (lf 8523735143)) (node (lf 6442680327) (lf 7969849220534656024624) (lf 6442680327) (lf 6442680327))))) (node (node (node (node (lf 286731) (lf 94564442800133) (lf 972880879511109688) (lf 286731)) (node (lf 15637749927) (lf 837765192095285294) (lf 15637749927) (lf 15637749927)) (node (lf 14966989003) (lf 1044959917650018318) (lf 14966989003) (lf 14966989003)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 24740957921293) (lf 116557293027412) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 963882476215304246) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151126) (lf 124805576065060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 936831191234314262) (lf 3195149) (lf 3195149))) (node (node (lf 47832447000599) (lf 117653515976732) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723570860061) (lf 8486529196882861523002) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 891816086956720188) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 7010510433512864399392) (lf 3162431) (lf 3162431))) (node (node (lf 999903581619568782) (lf 8043564137036567134252) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 14430036163) (lf 119855224160346) (lf 14430036163) (lf 14430036163)) (node (lf 1049465172316979368) (lf 7010402336126691033100) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3482023) (lf 990906278237306916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 954858787574546478) (lf 122060555403320) (lf 303109)) (node (lf 12550758563) (lf 8412553062806469427246) (lf 12550758563) (lf 12550758563)) (node (lf 999913480043151502) (lf 124809334931478) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852564565) (lf 990888684574605326) (lf 7852564565) (lf 7852564565))) (node (node (lf 1215980696489771014) (lf 119855828140122) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11879702701) (lf 1026940568519524406) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 1022421580158320678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162395) (lf 990900779739562006) (lf 3162395) (lf 3162395))) (node (node (lf 14563877015) (lf 102262903357468) (lf 14563877015) (lf 14563877015)) (node (lf 1564847) (lf 963882476886474828) (lf 1564847) (lf 1564847)) (node (lf 843875) (lf 1130511271360757822) (lf 843875) (lf 843875)) (node (lf 3457357) (lf 936836688792453152) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 94566321930284) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 126452293828710) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7674566187574735667212) (lf 1941675) (lf 1941675)) (node (lf 3473789) (lf 7674692302657953431590) (lf 3473789) (lf 3473789)))) (node (node (node (lf 204817) (lf 9060614198) (lf 999920076172542012) (lf 204817)) (node (lf 97318390243469) (lf 8043744282121173909550) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1130517866014703642) (lf 1728595) (lf 1728595)) (node (lf 16510681304) (lf 8191210130727875624974) (lf 16510681304) (lf 16510681304))) (node (node (lf 3288473613) (lf 8322416647) (lf 3288473613) (lf 3288473613)) (node (lf 12685041829) (lf 8456634422) (lf 12685041829) (lf 12685041829)) (node (lf 14564384969) (lf 1130511270421233712) (lf 14564384969) (lf 14564384969)) (node (lf 3227943) (lf 7010510430214329516058) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 117654187327516) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 116556554829908) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040516) (lf 1130522266879852612) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391835) (lf 990899680899006496) (lf 3391835) (lf 3391835))) (node (node (lf 11611218085) (lf 918828890305691692) (lf 11611218085) (lf 11611218085)) (node (lf 13758980291) (lf 1022424876948422668) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 990888684440387596) (lf 8389501029) (lf 8389501029)) (node (lf 3624108037) (lf 846773490995888176) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 1646761) (lf 1026922978682372154) (lf 7969930296323065118788) (lf 1646761)) (node (lf 34637904994319) (lf 1035923579323858990) (lf 34637904994319) (lf 34637904994319)) (node (lf 1531287650886656068) (lf 1130507970812559392) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 14093884496544365527102) (lf 7231844335302459260950) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1204243) (lf 94566456066076) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 8043744288718243676218) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510733439131) (lf 124807723647032) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424567) (lf 990896381961420826) (lf 3424567) (lf 3424567))) (node (node (lf 12819112079) (lf 8456503324) (lf 12819112079) (lf 12819112079)) (node (lf 125908377215173) (lf 1026938371241181270) (lf 125908377215173) (lf 125908377215173)) (node (lf 8781695141208057757862) (lf 1130525566220091472) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 990888686051000356) (lf 3457383) (lf 3457383))) (node (node (lf 1035920284480454790) (lf 8486484153190006341676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 1022413881966198798) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7969930265536739541004) (lf 16040911023) (lf 16040911023)) (node (lf 125353386082332) (lf 7674728336952530599984) (lf 125353386082332) (lf 125353386082332))))) (node (node (node (node (lf 1138823) (lf 1035922479140667399) (lf 936853181466918968) (lf 1138823)) (node (lf 1044931881915957412) (lf 981880382318624814) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14027382927) (lf 1022408384944848918) (lf 14027382927) (lf 14027382927)) (node (lf 2023651) (lf 7969714093854136991758) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 116557293256788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 981901273039798326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881991) (lf 1130512369127571492) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 7674692293861860409366) (lf 3162383) (lf 3162383))) (node (node (lf 14429659287) (lf 126450682740764) (lf 14429659287) (lf 14429659287)) (node (lf 1548475) (lf 1035930176393625658) (lf 1548475) (lf 1548475)) (node (lf 1827035) (lf 1130517868296405052) (lf 1827035) (lf 1827035)) (node (lf 3195205) (lf 990883188224344096) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777241) (lf 783720900679024684) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466154191170060422) (lf 126451354222688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 6124994649384040972300) (lf 892971) (lf 892971)) (node (lf 3424627) (lf 7010555472807673069606) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 95665028186119) (lf 990896384243122236) (lf 188423)) (node (lf 33538393350181) (lf 837765196658720814) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071978770662473870) (lf 1044959918186889238) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523800663) (lf 891790796243009550) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745239183) (lf 8322285573) (lf 11745239183) (lf 11745239183)) (node (lf 11879686313) (lf 125351037239350) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 1022431475763118118) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 8191291199919214952470) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 112156629106716) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 981896876469731404) (lf 1564849) (lf 1564849)) (node (lf 1892579) (lf 1022435875420307518) (lf 1892579) (lf 1892579)) (node (lf 3244369) (lf 1044923081459957792) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 7896044227642150830124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 138001326563388) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 7010501415318493364236) (lf 1958059) (lf 1958059)) (node (lf 3383707) (lf 7305766428382346068006) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 8456159237) (lf 8191237178713918963774) (lf 598041)) (node (lf 130304007577741) (lf 963865986225324078) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1130525562596212762) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 990906276760911886) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 9060728956) (lf 5436219409) (lf 5436219409)) (node (lf 12617924772) (lf 8043699252721969889338) (lf 12617924772) (lf 12617924772)) (node (lf 977398781112287384) (lf 1130517867491098672) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3440941) (lf 7010555466210603302938) (lf 3440941) (lf 3440941))) (node (node (lf 1279039888305635340) (lf 117656066375708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 116556554960980) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130525565414785092) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 7969930276531855818784) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284316102818) (lf 954857686519414828) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1794251) (lf 1022431474018287628) (lf 1794251) (lf 1794251)) (node (lf 15906676941) (lf 936825693676175372) (lf 15906676941) (lf 15906676941)) (node (lf 102263641554972) (lf 7010609521500759752752) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 1812045835) (lf 102262098051079) (lf 999920076843630662) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 95665968349230) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916741) (lf 1022431475360464928) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 990879889018322966) (lf 3227907) (lf 3227907))) (node (node (lf 1466515) (lf 954858784151683100) (lf 1466515) (lf 1466515)) (node (lf 94905178124558541550600218) (lf 963872583160873018) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 124809065988152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227961) (lf 990900780007997466) (lf 3227961) (lf 3227961))) (node (node (lf 12819062935) (lf 125352782102556) (lf 12819062935) (lf 12819062935)) (node (lf 1026937276696404162) (lf 117656200904790) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 120957285367844) (lf 3228009) (lf 3228009))) (node (node (lf 2751782949) (lf 1026915279752134700) (lf 2751782949) (lf 2751782949)) (node (lf 130306960662733) (lf 1130506870092955662) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992432) (lf 999920072951316492) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 7516422151) (lf 990900781484392496) (lf 7516422151) (lf 7516422151))))) (node (node (node (node (lf 1204363) (lf 94567060701228) (lf 1044939574134423608) (lf 1204363)) (node (lf 3959808043) (lf 95665028251694) (lf 3959808043) (lf 3959808043)) (node (lf 14966939847) (lf 1022420479572934678) (lf 14966939847) (lf 14966939847)) (node (lf 2056403) (lf 7010510423617259749390) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835723) (lf 117656066375685) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 981902372551442486) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 124809335046180) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 7674701301061115166742) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 918836583665713180) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 102263038017594) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 120958896332860) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342661) (lf 7231916398394055458848) (lf 3342661) (lf 3342661))) (node (node (lf 1297089471455658000) (lf 918828887084285996) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 5973286983) (lf 8456634464) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 8191029985643268849676) (lf 811083) (lf 811083)) (node (lf 3252619) (lf 8560081975002093977638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 95665967710215) (lf 8191237177614407335996) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 918829989817319470) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1022413882771505178) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 7010609502809062080526) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 1035953265466703877) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 8456503350) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 1022439172344627238) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277089) (lf 999920073622405142) (lf 3277089) (lf 3277089))) (node (node (lf 12550627475) (lf 112158642372636) (lf 12550627475) (lf 12550627475)) (node (lf 1548449) (lf 112158508449868) (lf 1548449) (lf 1548449)) (node (lf 64328477483045) (lf 1022439173955239998) (lf 64328477483045) (lf 64328477483045)) (node (lf 3424599) (lf 990895282852429856) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 8486340038001930223660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 1022405085738827788) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 8191093036038052151308) (lf 2056363) (lf 2056363)) (node (lf 3506559) (lf 8191210143922015158310) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1253511) (lf 918836587625283642) (lf 8191291221909447508030) (lf 1253511)) (node (lf 8707655931444491223180) (lf 981880384600621102) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 1130494776672829472) (lf 14698602707) (lf 14698602707)) (node (lf 14020088513050675347516) (lf 999920073085534222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14026940559) (lf 954857684640038940) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 918836586081779770) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 138003474677808) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457327) (lf 855768595756941338) (lf 3457327) (lf 3457327))) (node (node (lf 1279055281669775372) (lf 1035947767908483100) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 97926681079912863791333380) (lf 981902374027870294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 124809335324742) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473761) (lf 8560262115688654241824) (lf 3473761) (lf 3473761))) (node (node (lf 88858040197222780681601030) (lf 963864884700430380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 138003474382860) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 7010609501709550452748) (lf 1957999) (lf 1957999)) (node (lf 117653515763717) (lf 990895283926171696) (lf 117653515763717) (lf 117653515763717)))) (node (node (node (lf 10403029131) (lf 102263037575173) (lf 1044956073788506192) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 981886979388424246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804037) (lf 1130522264463933472) (lf 14832804037) (lf 14832804037)) (node (lf 3547567) (lf 7231871356900223533078) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 1026916379263352860) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 981886980865081402) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510666338508) (lf 124809468690488) (lf 121510666338508) (lf 121510666338508)) (node (lf 3359035) (lf 999920073890840602) (lf 3359035) (lf 3359035))) (node (node (lf 14966841499) (lf 8322416668) (lf 14966841499) (lf 14966841499)) (node (lf 56630687899719) (lf 119855223930970) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 138003609256030) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359083) (lf 8191201135623248773156) (lf 3359083) (lf 3359083))) (node (node (lf 3288670245) (lf 1026915280557473836) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629901) (lf 1130511268139532302) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 7305586271203111387150) (lf 974965) (lf 974965)) (node (lf 9060712476) (lf 990910677089189936) (lf 9060712476) (lf 9060712476)))))) (node (node (node (node (node (lf 286727) (lf 837764097751072812) (lf 8560289146082511536176) (lf 286727)) (node (lf 7046897705) (lf 94566322405420) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 124809334865934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 990876589946519566) (lf 974931) (lf 974931))) (node (node (lf 13624369291) (lf 112157702848519) (lf 1044957174105440350) (lf 13624369291)) (node (lf 131403519221927) (lf 102262903357494) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106488855) (lf 1044959918857977888) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 990888685111476246) (lf 3260681) (lf 3260681))) (node (node (lf 1745049) (lf 102258474139676) (lf 1745049) (lf 1745049)) (node (lf 1548349) (lf 102262098362426) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 1130507972691607612) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 7674584212968361459744) (lf 3522875) (lf 3522875))) (node (node (lf 855771900466610318) (lf 7527055302971760164908) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118210990497987) (lf 1035947769519194202) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257833) (lf 5903597691702104670220) (lf 15638257833) (lf 15638257833)) (node (lf 3408241) (lf 7969876235535350530084) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 837765192095219717) (lf 1044949469739221048) (lf 1597603)) (node (lf 11745452195) (lf 7896044228741662457902) (lf 11745452195) (lf 11745452195)) (node (lf 16040648847) (lf 1022431474689376278) (lf 16040648847) (lf 16040648847)) (node (lf 1126035161941164210) (lf 6936768483318561112078) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112161729912970) (lf 1035947770123173978) (lf 112161729912970) (lf 112161729912970)) (node (lf 11216124826914795094032) (lf 117656066375734) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 846767996055027750) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277079) (lf 8191237156723686408214) (lf 3277079) (lf 3277079))) (node (node (lf 5973155865) (lf 1026922976333217820) (lf 5973155865) (lf 5973155865)) (node (lf 1432213954964701238) (lf 954875279510765644) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 12986944728738332016672) (lf 1044938474623098940) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293511) (lf 8560081971703559094304) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 1026915279751790636) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 125352782200932) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 6493974566855176880140) (lf 1941731) (lf 1941731)) (node (lf 3391869) (lf 120957419585574) (lf 3391869) (lf 3391869)))) (node (node (node (lf 204807) (lf 119855827861558) (lf 8191291220809935880252) (lf 204807)) (node (lf 97318390292621) (lf 8412670156396781273134) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 1130506870898262042) (lf 14027432137) (lf 14027432137)) (node (lf 2023641) (lf 7674701296663068655630) (lf 2023641) (lf 2023641))) (node (node (lf 3288473615) (lf 126452293746693) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 126451354222646) (lf 1466515) (lf 1466515)) (node (lf 12691792317210304249880) (lf 1130506872374657072) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309861) (lf 990879889286758426) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 116556554731548) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 981901275455766612) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 1022431477776384068) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293529) (lf 8191210140623480274976) (lf 3293529) (lf 3293529))) (node (node (lf 11611185315) (lf 7896125292435443646508) (lf 11611185315) (lf 11611185315)) (node (lf 6107521091) (lf 846753702403866636) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 7010555458514021908492) (lf 8389533805) (lf 8389533805)) (node (lf 95660598853637) (lf 8191291208715307974694) (lf 95660598853637) (lf 95660598853637)))) (node (node (node (lf 1646737) (lf 102261024309253) (lf 1044956072580546622) (lf 1646737)) (node (lf 34637904994347) (lf 95665968119854) (lf 34637904994347) (lf 34637904994347)) (node (lf 1744981) (lf 846764697520144416) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 6493974572352735019030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027071633) (lf 1035922479140667420) (lf 14027071633) (lf 14027071633)) (node (lf 1405154423445192728) (lf 8486457139288823463994) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584825607806998102042) (lf 124807186710584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260721) (lf 7969840201240773361690) (lf 3260721) (lf 3260721))) (node (node (lf 10805764239) (lf 126450683084828) (lf 10805764239) (lf 10805764239)) (node (lf 125908377182403) (lf 117656066457686) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 124809335406672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 7010510435711887654948) (lf 3457381) (lf 3457381))) (node (node (lf 127005338427555) (lf 963864886713696300) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124496039062568972) (lf 1130491476929937422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 990896381021896716) (lf 7449927727) (lf 7449927727)) (node (lf 9060483100) (lf 990896383437815856) (lf 9060483100) (lf 9060483100))))) (node (node (node (node (lf 548875) (lf 1026915279751708679) (lf 120958896013368) (lf 548875)) (node (lf 11879653541) (lf 918829986595913774) (lf 11879653541) (lf 11879653541)) (node (lf 14027415695) (lf 1130488178931875862) (lf 14027415695) (lf 14027415695)) (node (lf 679987) (lf 720654009463209998) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1035944469373550597) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 112157702848566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038939215052822) (lf 846766896543399972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 972859988790149142) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 119852807667740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570745373) (lf 1026922977138868282) (lf 68723570745373) (lf 68723570745373)) (node (lf 1576312652513886294) (lf 1130512370738184252) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3350935) (lf 7231871362397781671968) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619536014) (lf 783720899605282860) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 15503777987) (lf 125351842578528) (lf 15503777987) (lf 15503777987)) (node (lf 909421) (lf 7674485122781442850828) (lf 909421) (lf 909421)) (node (lf 3506545) (lf 999920074561929252) (lf 3506545) (lf 3506545)))) (node (node (node (lf 565253) (lf 963865986829303854) (lf 7231979464182001549372) (lf 565253)) (node (lf 12550758539) (lf 8486340039101441851438) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074081079438) (lf 138003474464790) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1675407238955302996) (lf 8191147080333092323342) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 9961448974183116652550) (lf 126450683084805) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 119854284357686) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076770979996205891734) (lf 1130507971215212582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 102263037575196) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 963882478765523020) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 1022425979815510078) (lf 811075) (lf 811075)) (node (lf 3490125) (lf 972865486348288032) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 94566456148012) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 126452293927014) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7969714092754625363980) (lf 1958115) (lf 1958115)) (node (lf 3506557) (lf 7969840207837843128358) (lf 3506557) (lf 3506557)))) (node (node (node (lf 335889) (lf 8321941509) (lf 1044956072446328892) (lf 335889)) (node (lf 130304007577765) (lf 963865984212058158) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1022435873004388378) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 8191237152325639897102) (lf 1024123) (lf 1024123))) (node (node (lf 5435957261) (lf 9060712560) (lf 5435957261) (lf 5435957261)) (node (lf 1548467) (lf 8456732726) (lf 1548467) (lf 1548467)) (node (lf 14564384921) (lf 1022425978875985968) (lf 14564384921) (lf 14564384921)) (node (lf 3260711) (lf 990883187821690906) (lf 3260711) (lf 3260711))) (node (node (lf 33537319477275) (lf 1026938369496236060) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 116556689047636) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 124809335308356) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440987) (lf 7674737335355692335136) (lf 3440987) (lf 3440987))) (node (node (lf 125905692598437) (lf 8043735273822407524396) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698520779) (lf 1130511268005314572) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 8191147079233580695564) (lf 7315693613) (lf 7315693613)) (node (lf 9060139036) (lf 972874282441310256) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 900812294652559494) (lf 1035930175722176517) (lf 8560226106682844512324) (lf 900812294652559494)) (node (lf 61027123601455) (lf 1035923580263383086) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510599237843) (lf 1022424878290599968) (lf 121510599237843) (lf 121510599237843)) (node (lf 115457101795695841518534718) (lf 7305631311597431685142) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812127763) (lf 95661135872028) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 963872581281824826) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 124807857881144) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522871) (lf 8191210137324945391642) (lf 3522871) (lf 3522871))) (node (node (lf 14966595727) (lf 1035953265466703900) (lf 14966595727) (lf 14966595727)) (node (lf 125908377247941) (lf 1035945569556414550) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539303) (lf 8191147092427720228900) (lf 3539303) (lf 3539303))) (node (node (lf 1035923583082487942) (lf 981879284283686956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301381) (lf 124804099670030) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958063) (lf 990906276626694156) (lf 1958063) (lf 1958063)) (node (lf 126450682527749) (lf 7969876242132420296752) (lf 126450682527749) (lf 126450682527749))))) (node (node (node (node (lf 1204359) (lf 94565516541957) (lf 972881979022753848) (lf 1204359)) (node (lf 1400875) (lf 95663954509870) (lf 1400875) (lf 1400875)) (node (lf 16040845521) (lf 1022413882503069718) (lf 16040845521) (lf 16040845521)) (node (lf 2023635) (lf 990879888481452046) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098436) (lf 116557293273172) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 116554675683382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804653084887) (lf 1022431475628900388) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211535) (lf 7969840199041750106134) (lf 3211535) (lf 3211535))) (node (node (lf 14429642899) (lf 7516635164) (lf 14429642899) (lf 14429642899)) (node (lf 12685107373) (lf 1035930177198932026) (lf 12685107373) (lf 12685107373)) (node (lf 1827031) (lf 972880880249536572) (lf 1827031) (lf 1827031)) (node (lf 3227973) (lf 8560036935707285307424) (lf 3227973) (lf 3227973))) (node (node (lf 53328528777233) (lf 783720901484331052) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 126452159529056) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 7010438364923710062604) (lf 909411) (lf 909411)) (node (lf 3539315) (lf 7674638259462424887334) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 95666572230702) (lf 8191210156016643063868) (lf 319495)) (node (lf 26941055082509) (lf 7822338317239982850094) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022405086678351898) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 936826793187803150) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187983) (lf 9060712544) (lf 1187983) (lf 1187983)) (node (lf 11879686289) (lf 126450683084854) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1022435873809694758) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 8560226081394077073430) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 1026932871938015260) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 112157703012428) (lf 1564833) (lf 1564833)) (node (lf 1859779) (lf 1130522266477199422) (lf 1859779) (lf 1859779)) (node (lf 3375445) (lf 7010609512704666730528) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1022395190134030348) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 7231862344203410636812) (lf 1859787) (lf 1859787)) (node (lf 3408255) (lf 7674701309857208188966) (lf 3408255) (lf 3408255)))) (node (node (node (lf 598057) (lf 8456159239) (lf 990900782423916606) (lf 598057)) (node (lf 130303739076749) (lf 981880382721572910) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1044959918455324698) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 8191291195521168441358) (lf 2056411) (lf 2056411))) (node (node (lf 9731956877) (lf 783720896249823260) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930791) (lf 918836585008037946) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1022435874480783408) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 990888685379911706) (lf 3457325) (lf 3457325))) (node (node (lf 1279055281669775386) (lf 117656200593436) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 55531042054213) (lf 116556689178708) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1044959921273897028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 990906277968871456) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 954857687324721196) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1022435872064864268) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 972854491232010252) (lf 15906676909) (lf 15906676909)) (node (lf 112155286536199) (lf 7305757426680649449520) (lf 112155286536199) (lf 112155286536199)))) (node (node (node (lf 1812062219) (lf 102263641997370) (lf 990910679236673616) (lf 1812062219)) (node (lf 91277957880799342247591950) (lf 918836583665713206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510599237829) (lf 1130517866417356832) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326211) (lf 8191075027137100775446) (lf 3326211) (lf 3326211))) (node (node (lf 1728659) (lf 963865983540641820) (lf 1728659) (lf 1728659)) (node (lf 94905178115550791936065562) (lf 963872583295090746) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 138003205521464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277113) (lf 7969930273233320935450) (lf 3277113) (lf 3277113))) (node (node (lf 14966546583) (lf 126451354222620) (lf 14966546583) (lf 14966546583)) (node (lf 1026937276964839618) (lf 1026940568519573594) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498665) (lf 1130525566756962392) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260777) (lf 7010609514903689986084) (lf 3260777) (lf 3260777))) (node (node (lf 3288670247) (lf 94565516967980) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1022421578547707918) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 1044956069225103372) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 9060614172) (lf 7969930285327948841008) (lf 9060614172) (lf 9060614172))))) (node (node (node (node (lf 1335435) (lf 94566456066053) (lf 120959567183928) (lf 1335435)) (node (lf 11745468587) (lf 95665833558062) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 1130506870629826582) (lf 13624729743) (lf 13624729743)) (node (lf 2056371) (lf 7674593210272011567118) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 117656804884566) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688745) (lf 117654187327542) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415255) (lf 138003474579492) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 7969849206241004863510) (lf 3326223) (lf 3326223))) (node (node (lf 3825410071) (lf 954865381221548060) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 102263038115898) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 124809335242812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 7674638256163890004000) (lf 3162439) (lf 3162439))) (node (node (lf 1297089471455625232) (lf 954857684640120876) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028807) (lf 8456732768) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 6493947545257412608012) (lf 811051) (lf 811051)) (node (lf 3449251) (lf 846767993437749286) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 95666572345390) (lf 990900782289698876) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 918829989951537198) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192721) (lf 124804904976410) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023655) (lf 7674692289463813898254) (lf 2023655) (lf 2023655))) (node (node (lf 1433743) (lf 125351842578439) (lf 1433743) (lf 1433743)) (node (lf 3959840803) (lf 1035953265466703926) (lf 3959840803) (lf 3959840803)) (node (lf 103971162662587912732344344) (lf 1044959919260631078) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293473) (lf 8560289131788860375062) (lf 3293473) (lf 3293473))) (node (node (lf 14698111123) (lf 981901273039798300) (lf 14698111123) (lf 14698111123)) (node (lf 1450145) (lf 112158642667596) (lf 1450145) (lf 1450145)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178841) (lf 8191201133424225517600) (lf 3178841) (lf 3178841))) (node (node (lf 10773348921001831055364) (lf 837764096207568940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638143177) (lf 1022407284762116108) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 7010510422517748121612) (lf 1663147) (lf 1663147)) (node (lf 3539327) (lf 8560145025396877279270) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1384583) (lf 954865384644313146) (lf 8560226103384309628990) (lf 1384583)) (node (lf 8707709976289488486540) (lf 981880384734838830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756220) (lf 693636809745448982) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805715085) (lf 963864884028997660) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 918836586887086138) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002698) (lf 1022439173015715888) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522863) (lf 936833390257569818) (lf 3522863) (lf 3522863))) (node (node (lf 10805797015) (lf 119854284357660) (lf 10805797015) (lf 10805797015)) (node (lf 97926681115941660810297348) (lf 981902374833176662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1022439174492110918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 999920074293493792) (lf 3490145) (lf 3490145))) (node (node (lf 88859811084653856798556166) (lf 8412679162496524402732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 1022439170599796748) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211047) (lf 7674692288364302270476) (lf 7584211047) (lf 7584211047)) (node (lf 117656804573212) (lf 8191201142220318539824) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 11476770955) (lf 102263037575175) (lf 8560289163674697580624) (lf 11476770955)) (node (lf 97318524510375) (lf 102261024309302) (lf 97318524510375) (lf 97318524510375)) (node (lf 990910679573217476) (lf 124809335013408) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3383707) (lf 7674593214670058078230) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 1035923578652311580) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 981886981670387770) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832845012) (lf 138003608223800) (lf 14832845012) (lf 14832845012)) (node (lf 3391803) (lf 1044956070164627482) (lf 3391803) (lf 3391803))) (node (node (lf 12819030159) (lf 8456634396) (lf 12819030159) (lf 12819030159)) (node (lf 12027664485213765386246) (lf 1026940569324912730) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960348811304) (lf 127558584336488) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457387) (lf 8560136017098110894116) (lf 3457387) (lf 3457387))) (node (node (lf 3825541157) (lf 1026915281362780204) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 1022425976594284558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 990874390923231246) (lf 958563) (lf 958563)) (node (lf 9060728860) (lf 8191327243009885143088) (lf 9060728860) (lf 9060728860)))))) (node (node (node (node (node (lf 548871) (lf 918828887084204037) (lf 855787287454646328) (lf 548871)) (node (lf 11342766245) (lf 94566456623148) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 138003474399246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 8191048001141289992206) (lf 974899) (lf 974899))) (node (node (lf 7453250302387237781643) (lf 112158508154885) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 102263037575222) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 1022408385884373028) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 8191147084731138834454) (lf 3293449) (lf 3293449))) (node (node (lf 14228324498) (lf 112155286749212) (lf 14228324498) (lf 14228324498)) (node (lf 33539064438813) (lf 102262903668794) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 882808887701962812) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244349) (lf 990882088712699936) (lf 3244349) (lf 3244349))) (node (node (lf 999887088542466190) (lf 7822203208151649861676) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14430052551) (lf 119855089844314) (lf 14430052551) (lf 14430052551)) (node (lf 15638241481) (lf 6493893502061884063756) (lf 15638241481) (lf 15638241481)) (node (lf 3441009) (lf 990899681167441956) (lf 3441009) (lf 3441009)))) (node (node (node (lf 873787397950750854) (lf 837765192095219719) (lf 120960775290936) (lf 873787397950750854)) (node (lf 12550791339) (lf 8043618181331607306286) (lf 12550791339) (lf 12550791339)) (node (lf 16040845455) (lf 1130517865746268182) (lf 16040845455) (lf 16040845455)) (node (lf 8389566565) (lf 7674638246268285353998) (lf 8389566565) (lf 8389566565))) (node (node (lf 112161729937549) (lf 119855828041818) (lf 112161729937549) (lf 112161729937549)) (node (lf 11216124826914660876304) (lf 117656200593462) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 1022420480646676518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293463) (lf 7674737329858134196246) (lf 3293463) (lf 3293463))) (node (node (lf 1253527) (lf 1035930175722176540) (lf 1253527) (lf 1253527)) (node (lf 12819325103) (lf 954875279644983372) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 1044959920737026108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 846764694902865952) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 1035922479140749356) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 125352782299236) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 720652909951582220) (lf 2056429) (lf 2056429)) (node (lf 3416479) (lf 1044926379994841126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335879) (lf 126450682740741) (lf 990910677894496316) (lf 335879)) (node (lf 95119232770189) (lf 954858786031042606) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 1022424877887946778) (lf 14027432081) (lf 14027432081)) (node (lf 16577798361) (lf 7969849201842958352398) (lf 16577798361) (lf 16577798361))) (node (node (lf 5435957263) (lf 126452897923174) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 126452293746742) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764553) (lf 1130507971886301232) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 990882088310046746) (lf 3162407) (lf 3162407))) (node (node (lf 120409073868939) (lf 116556688949276) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 1026937269984690260) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1130517868833275972) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342681) (lf 7674728328156437577760) (lf 3342681) (lf 3342681))) (node (node (lf 125905692565667) (lf 8412634126500250615852) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521035) (lf 1022420478901846028) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637)) (node (lf 95660598853639) (lf 8191327237512327004198) (lf 95660598853639) (lf 95660598853639)))) (node (node (node (lf 1384601) (lf 102263641866298) (lf 8560289153779092930622) (lf 1384601)) (node (lf 34637904994343) (lf 8486529190285791756334) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531272257522516036) (lf 1022420480244023328) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 14093884496544902529086) (lf 720658407509721110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 94565516541980) (lf 14027202705) (lf 14027202705)) (node (lf 171527639466008) (lf 954865383100809274) (lf 171527639466008) (lf 171527639466008)) (node (lf 122610379350227) (lf 138001326243896) (lf 122610379350227) (lf 122610379350227)) (node (lf 3309873) (lf 990895282449776666) (lf 3309873) (lf 3309873))) (node (node (lf 12819112087) (lf 7516979228) (lf 12819112087) (lf 12819112087)) (node (lf 117111747322053) (lf 117656200675414) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 138003474939984) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408231) (lf 7010555471708161441828) (lf 3408231) (lf 3408231))) (node (node (lf 783718705347707014) (lf 981879283209945132) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531337228) (lf 1022407284896333838) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 8191210129628363997196) (lf 8523735087) (lf 8523735087)) (node (lf 125351036682245) (lf 8191210149419573297200) (lf 125351036682245) (lf 125351036682245))))) (node (node (node (node (lf 286739) (lf 1026915282100977708) (lf 999902477677985848) (lf 286739)) (node (lf 15637749925) (lf 954858784151748654) (lf 15637749925) (lf 15637749925)) (node (lf 14966988999) (lf 1022405086409916438) (lf 14966988999) (lf 14966988999)) (node (lf 111830139851395718072385586) (lf 7231844330904412749838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 80999653353768227677749252) (lf 116557293158484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 112158508154934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038389123694614) (lf 1022424878559035428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293453) (lf 120956345843734) (lf 3293453) (lf 3293453))) (node (node (lf 10256777027746147745798) (lf 6442893340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1423205656064114732) (lf 1026922977944174650) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 14967070935) (lf 936852083230507068) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 7674593220167616217120) (lf 3547567) (lf 3547567))) (node (node (lf 999903581216882830) (lf 8412499018511429255212) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127008023044291) (lf 125352647884896) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 7969633027961332547596) (lf 893027) (lf 893027)) (node (lf 3359091) (lf 792724797640802342) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 981880385338818606) (lf 7674701321951836094524) (lf 1105927)) (node (lf 6862972516324592599178) (lf 837765195719196718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978771065159822) (lf 1022439171270885398) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023543) (lf 8560081961807954444302) (lf 2023543) (lf 2023543))) (node (node (lf 1215997189231337478) (lf 7516979205) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11879702697) (lf 119855089664054) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061472918) (lf 1022424878693253158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375389) (lf 7969930271034297679894) (lf 3375389) (lf 3375389))) (node (node (lf 1777817) (lf 954875276826345500) (lf 1777817) (lf 1777817)) (node (lf 12819341489) (lf 963882478899740748) (lf 12819341489) (lf 12819341489)) (node (lf 811043) (lf 1022431477373730878) (lf 811043) (lf 811043)) (node (lf 3539277) (lf 120957016932384) (lf 3539277) (lf 3539277))) (node (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 8456732784) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 990879888347234316) (lf 2056431) (lf 2056431)) (node (lf 3539325) (lf 990895283255083046) (lf 3539325) (lf 3539325)))) (node (node (node (lf 598033) (lf 8321941511) (lf 8560289152679581302844) (lf 598033)) (node (lf 103915728511117) (lf 8412679163596036030510) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 124809334964250) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 990900779202691086) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 8456634375) (lf 3288604689) (lf 3288604689)) (node (lf 1466533) (lf 7822338323837052616762) (lf 1466533) (lf 1466533)) (node (lf 14564368585) (lf 1130512369932877872) (lf 14564368585) (lf 14564368585)) (node (lf 3309863) (lf 8191102050933888303130) (lf 3309863) (lf 3309863))) (node (node (lf 33537051025421) (lf 1035945568885194780) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161600707) (lf 1026937270790029396) (lf 14161600707) (lf 14161600707)) (node (lf 1044961022799544484) (lf 138003474841668) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490139) (lf 7969885240535582031904) (lf 3490139) (lf 3490139))) (node (node (lf 15369314469) (lf 954857685445673004) (lf 15369314469) (lf 15369314469)) (node (lf 13758980235) (lf 1022425976460066828) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 846753699786588172) (lf 8389501005) (lf 8389501005)) (node (lf 102258473926661) (lf 120958090674224) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 1138699) (lf 1035930175722176519) (lf 8560262135479863541828) (lf 1138699)) (node (lf 34637770711055) (lf 95665834033198) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564368595) (lf 1130511269347491872) (lf 14564368595) (lf 14564368595)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 1237139) (lf 837765192095219740) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 8486466146488078221370) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 124808529051704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178809) (lf 7674728324857902694426) (lf 3178809) (lf 3178809))) (node (node (lf 14966841505) (lf 125351842578460) (lf 14966841505) (lf 14966841505)) (node (lf 954875284611965122) (lf 117656066588758) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870067985174806694) (lf 124809335472216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178857) (lf 8560081973902582349860) (lf 3178857) (lf 3178857))) (node (node (lf 1035923583015338118) (lf 981879285088993324) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 846754801915494414) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 990910674673270796) (lf 62129454063665) (lf 62129454063665)) (node (lf 126450682527751) (lf 990899681972748336) (lf 126450682527751) (lf 126450682527751))))) (node (node (node (node (lf 1335431) (lf 94565516541959) (lf 120959030247480) (lf 1335431)) (node (lf 3154485291) (lf 1026916379263418414) (lf 3154485291) (lf 3154485291)) (node (lf 14966988943) (lf 124804636540950) (lf 14966988943) (lf 14966988943)) (node (lf 2023603) (lf 8560009904213916385294) (lf 2023603) (lf 2023603))) (node (node (lf 95117487743115) (lf 117656804655190) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 116555749425206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881943) (lf 1022435873675477028) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 990895282181341206) (lf 3244303) (lf 3244303))) (node (node (lf 963853893275631750) (lf 8321941532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107373) (lf 1035930177333149754) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 1022435875286089788) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260741) (lf 792721499105919008) (lf 3260741) (lf 3260741))) (node (node (lf 1297054836503805968) (lf 783720901618548780) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4899528773) (lf 126452293746784) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 7969669056758351577100) (lf 909387) (lf 909387)) (node (lf 3195253) (lf 990888686185218086) (lf 3195253) (lf 3195253)))) (node (node (node (lf 581639) (lf 95666572329006) (lf 8560145037491505184828) (lf 581639)) (node (lf 33538393350157) (lf 7896125293534955274286) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 1022407285701640218) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 972855590743638030) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222795) (lf 8456503303) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 7516979254) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287348809) (lf 124809335062566) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211553) (lf 990910675344359446) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707979) (lf 112157702848540) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685025441) (lf 112158642536524) (lf 12685025441) (lf 12685025441)) (node (lf 1859747) (lf 124809335259198) (lf 1859747) (lf 1859747)) (node (lf 3424597) (lf 7674692299359418548256) (lf 3424597) (lf 3424597))) (node (node (lf 55528357404707) (lf 837764095133827116) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 1022399588180606988) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 7674584201973245181964) (lf 1859755) (lf 1859755)) (node (lf 3441023) (lf 7969849215037097885734) (lf 3441023) (lf 3441023)))) (node (node (node (lf 79791760605869320014184452) (lf 9060728886) (lf 7969930293024530235454) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 8412697177994545545262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1022407286104293408) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 990910674807488526) (lf 2056379) (lf 2056379))) (node (node (lf 10805715087) (lf 94561624227868) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930775) (lf 8412634134196832010298) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905947) (lf 1130522265537675312) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506477) (lf 8191147086930162090010) (lf 3506477) (lf 3506477))) (node (node (lf 10478020867438799962124) (lf 119853210615836) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 55531042086981) (lf 981902372954128470) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1022435875957178438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375457) (lf 8191291205416773091360) (lf 3375457) (lf 3375457))) (node (node (lf 56628540153895) (lf 954857687458938924) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504387) (lf 1130522263121756172) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 120955674755084) (lf 15906480301) (lf 15906480301)) (node (lf 112159246352412) (lf 7674692308155511570480) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 5033385995) (lf 102262903357445) (lf 8560262142076933308496) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 954865381221548086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836821) (lf 972865487086747680) (lf 14832836821) (lf 14832836821)) (node (lf 3416479) (lf 8191093041535610290198) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 981880382318559260) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 981886979791339578) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 15235514424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309881) (lf 990906277566218266) (lf 3309881) (lf 3309881))) (node (node (lf 12819062927) (lf 126452159528988) (lf 12819062927) (lf 12819062927)) (node (lf 1026937276964864197) (lf 119854284406874) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 62129454243881) (lf 1044959922616074328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309929) (lf 7674692301558441803812) (lf 3309929) (lf 3309929))) (node (node (lf 3825541159) (lf 94566322274348) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1130507969604599822) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488242360368) (lf 5903633721598635327502) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 8321728517) (lf 990906279042613296) (lf 8321728517) (lf 8321728517))))) (node (node (node (node (lf 1597579) (lf 94566456066055) (lf 972891874627551288) (lf 1597579)) (node (lf 11611234467) (lf 95665967775790) (lf 11611234467) (lf 11611234467)) (node (lf 14966939791) (lf 1130507970141470742) (lf 14966939791) (lf 14966939791)) (node (lf 1859795) (lf 7969741115451901263886) (lf 1859795) (lf 1859795))) (node (node (lf 94567664820362) (lf 119855827910746) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695688721) (lf 1026938369496236086) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976631447) (lf 1044959919126413348) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 990896381692985366) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 963872580610506780) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 8412670172889455689804) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 138003474776124) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211591) (lf 7969786161343779700768) (lf 3211591) (lf 3211591))) (node (node (lf 10625756950164750401552) (lf 963864884029079596) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 1035953266137808996) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 693631312187310092) (lf 614443) (lf 614443)) (node (lf 3187075) (lf 855775192826708006) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 102258474139653) (lf 8191246184813662093372) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 7896161322331974303790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632368042000) (lf 137999044509722) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023639) (lf 7969840194643703595022) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 126451354222597) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 125351842578486) (lf 3959840787) (lf 3959840787)) (node (lf 12691792317210438565912) (lf 124806381371440) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178789) (lf 6493974574551758274586) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 116554675683356) (lf 12550627467) (lf 12550627467)) (node (lf 104466222547104) (lf 963886876006727764) (lf 104466222547104) (lf 104466222547104)) (node (lf 107598678076773038304280644) (lf 1044959920871243838) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211609) (lf 7674701306558673305632) (lf 3211609) (lf 3211609))) (node (node (lf 10773348923201055662084) (lf 837764097012875308) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1663051) (lf 1022408384273760268) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 7969741114352389636108) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 94560953008133) (lf 8191237165519779430438) (lf 94560953008133) (lf 94560953008133)))) (node (node (node (lf 1646727) (lf 963872583899070522) (lf 990910678028714046) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1026916379263762478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1130500274231050272) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065690684) (lf 7010456384819777716246) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11879456909) (lf 981879282806915100) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 918836587021303866) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765696389844703002650) (lf 1130525564072607792) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178801) (lf 120956614279194) (lf 3178801) (lf 3178801))) (node (node (lf 10805797007) (lf 119855089664028) (lf 10805797007) (lf 10805797007)) (node (lf 97926681115943860034904068) (lf 1026938369496318038) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 1044956070567280672) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 8486466138791496826924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 1044959917515800588) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7969840193544191967244) (lf 8523751535) (lf 8523751535)) (node (lf 119855827861532) (lf 8560136023695180660784) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 13624254603) (lf 102263642112058) (lf 999920078051590232) (lf 13624254603)) (node (lf 97318524510351) (lf 1026922976333217846) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761367) (lf 138003474546720) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 990883187553255446) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 95665028186140) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 981886981804605498) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832845004) (lf 127558583386168) (lf 14832845004) (lf 14832845004)) (node (lf 3440955) (lf 6493992592248802672672) (lf 3440955) (lf 3440955))) (node (node (lf 14966513807) (lf 8456732700) (lf 14966513807) (lf 14966513807)) (node (lf 12027736542807803314182) (lf 1026940570264436826) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960214593576) (lf 138004280344680) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3539307) (lf 990896382632509476) (lf 3539307) (lf 3539307))) (node (node (lf 7046766629) (lf 1026915281496997932) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 1022431474152505358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 8191029986742780477454) (lf 958547) (lf 958547)) (node (lf 783720902222528556) (lf 8560262124484747264048) (lf 783720902222528556) (lf 783720902222528556)))))))
set_option maxRecDepth 524288 in
private def p32692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42361e6845509f213d2844c65721120c0484682c7059244aa355c79f0d55457635d915b8abe015a844c6570b7a08ac1169088a2b31ae4379c79b0de51d163a286f78eaa1bda8abc451091545562ef8748a2a719f43325129829608fa87ec5df0cc91df63be85a08e97195c31182c7059244a427b46778cee1e9233ec6510f621ed433e86770f461d2c87e85910cbd443e32883c30b9e443a8a8c657044e0c9c17f514f817a10ba878c36d07f91d26328875d22421d24332867d0bf643c28a6c7b30e91448632884e109be165c890466b8c9e19aa8a5c657045a051c18051498c6a19a23aec64d0f621ed433e86770f461d2c8a446798cf21d72342c0570d0a0b9a8a4c4e109be16442ff8658a28f177c31a8664a28b12d42454de7829e379a89bc5d1226e19928a1c45708b2009a88ec657223912be32b8143223512a62578615095145062f3864f0c6a0c8c333513f87aa0f44013513d8c9e196436e913b8c9e18c42f186668ab714ac2ad51398a6617a41c886410add198e3148662a26f1b7432f51358416081c2a651338a6614dc0f4477b8cfa1dec2d051318b421e8c3d9877a8e5b1cb43af86d6a25f19e43a7512d8f4e1d2a895c3d922530f5c0135127879e0f2c01351258cca2d465a8874aa2471da43db51218c0a199288fc5350a6e009a88ec3290605446e22d851109ed1cae3c5872aa23310d421751178be644563d287a70f09444e8498782a1a3175c86851118786193c887c7b50cee1d2c3d8867d0f4619642ff84dca21b177c885c64f0ccd44260d781eea20f02f4113832d05254416054842c8dbb43b43d8467b8cf61b723b4c79d0ed1440e10d8272a203085c14d8272a1ff43a413950ad8ca2086c1908135215a19b287ec65109ba17fc32e50fb85760bba87cc21b05760bda87bc5c521eb193432c46658c9e1992879c4350be143c63d18658a1df1d24876c7b30f451b6e3c586daa1d7193c10d832104f619b4874c6db0f161ee2873c1e70bd607aa872c03d03ce17ac84d50e385ca015c342c6f50abf1e043424285807a157c14281e8a1c3093c04f50df8f421ada86ec0c9032d436e07a90d981e618927a7c6170c46129a7a6cf4d1e9e0e647a94f4d87360e947a650c58ac60ec486250d78352074a86ac5d30b15434e20d90d30726103c1a383fca1a70eac1d683fca1a3195c11085bea19f17a4866c3c90b7d431601e90c4a197080417050c583d600941c950ab807e0ec4036509f813e02842eb82588d831e84360509b840e00f40d481eaa11700f410481ec8e3b1e7c38e46618cfa1e8c3304bab8c9a1bec381867d0cf21e8c3a784df09c217fc2c8866097030eec03646ff8dfe19843d1867d0df61e3c177859d0c1d1bfe2c785930c1e0bbc3c9879d0dfd2db60a18ac58652430a500c06109a51ce622684b509110be64ba8bab0c9e1ce418d8ac50c6a0be45b685090cd21ec433e87a30652280458942f997560be45c0908b0e71423e2f68432a1171444562831b0caa0ca41958b1314d6179c10d909d0266426a59cc13d0282009a460c7b30df51ce617c8b810caa25d45d588c10e7204cc09e814102862c4c1e9851321162ce42848b6d211e29ac19085e704362b1484ec64f057618d417b90a90ccd423e05e85ed085e10cc1d6838b004e14dc11285bf05260fcc1588448967325d439c81431626193c5628635063e19a43d8867d1671422e2898655211642ac8314b9fa176147a5a8c6770f691ce632a908f0cfa1ce43d88513173e144c84f864f0896115422d8b5116da18cc25a86650916179c0848a6b017a063a847c64f211e2ce458950918caa144c2794b398f4628065d4830b0cbe197484885c10b96173c3148b391401423e327909d211e1ec433e87a32189423e32a864f1182144c84783030b7a08ac1169087a10e13da864c38b004d427e32a850921362db217cc9751756193c84f867d0f460be4099813516260ca4862d0c52187195c110831505fd0be65d5897505f22c4c861830b1751431e05e8292a18b28048488ba8a187141c5d490ab2149430632783210bce086c33590ada1520bca17ccbab12ea427c33e87a30c9e2ea485682f8a1570c7c562509f8a0e1ec43a4864f215619a4332831b0b2e427c27081351625152e298854aa17f19541e684f4a17b195484d50bba1261d5a85cc363004d42de0e5806ca16b195422d850f07a613ba859c65508b6143c5cfc3d309ed0be632782c12122280417c865d0cbe189c31485c10b9e2ce65cf8b51167242c60e890af8a620db42a842f98c9e42c48488a01215e189c17c50b18cae0c041109091140142be32790910cb228042e582f985f22e7a856c3050cbe174418b8a00a15718d456250a58c9e429433e87a30cba17ec300866905e242a63da86fd8f4e1bf2852c64f0df61ec417886070cd10be611090a5060a0be4853c1d105a5429632b830521470b0417d50a18c9e1d243a5867d0cee1e8c3da86590b1a199284fc6570c9e199484785970bce13845358133044e0c0a84ec6570a06141c2848b8116da050c84dc3d308b613da84cc2bb05e9425e16381eaa12b194422784dca1271ecc3d850918ba2197c1868974a11f2b1431a82c7118219a4332831b0646176c5358227017a0a5c149820903d5423627a86230601422e281850909de116c5b6508989ea421e2308463004d) (ReplayFast.packedGroup 6 0xd9c27c847c86d3174c1b4854aa3ff1e443da51fd844e0a5a8fdc293052a08940f551f9844e0bea8fbd0ef0cb547d62e8865aa3e708140fb8796a3e3115427c836d08f9196689686770cb147be3388694a3db1a7c33a50f18ba643c28f5c2b1055e01b28f4c3c30f11479e27c91e588aa13ba8f1c5cf21e947862e9836d0a95475e877865ca383086c8e051cd8b9e468c8e4d0ef21e94706185865b237745e417951af8cf2147a8d1c45123070f0c26e51778402438a8b5c2110b15452615a82b300d944de34086e7054d444610d82f6a2031cec244442b8b6210aa87cc347072543ae09090e2a1a70f0c84a509d8c9e468a84cc2c922d5421e01491c08f67193489b46ff8c9a1bfa3d3c013235d1a4e32686928e9f194c3a746598c9a19623d0c655210d1e7e2e291108f3b179c875479b807e434a3ccc31f21391e5e29591d68f2b19548e6478f8a5646ea140c03d05011e2e32791c88f1319448bb47818056460a3bfc5e122011df618e90f88eeb193c8a442f38ca60bca29fc5290a7d155e2958556837700ac0dd41bd805606f20dcc02b03710d6e016835a86b300b41ac435d805a0d72049c0290125023e014808e812300a4048409580520252087c033021d04460198110821b00cc08640ad806202b2057c031015d077601a81dc83bf00d40ef41db806a076a1afc02d06bd06fe01581be8ee7194c84c437f806e0dfa1c0c03707010df601b837c8cd3193c33445598a561562358c7a70d611d863d387608d0f1ecc34347178f021c5a366c7810d991d7e3c087748dcb1e0437246998f021a62391c7810e4519ce3cd86728e431e6c3b947158f361c52365c79b0d951a8e3cd86a28e1f1e6c39046ed8e1e1bb236cc70f0db11ace3af86b28ef31e2c3be47638f161e2239bc79d0e6d1c6e3ce87628e1b1c3438d47778e1a1de23a3c70d0e8d1c9e38687268eab1d543bb47098eaa1c22373c7550dcd1b3e3aa86ce8d8b1d5436246898f421a22338c7a10ce11c4e3d087128cdf1e7c337470b8f3e1c2a363c79f0d8d18b63cc862c8d131e5c316460f8f2a183a343c78f0c1d16863bf85a080af1a2402b46818d0e015a33fc68100ad19d633f8056802319d400846738ce60042338c67100211c16382870f0f7a19b2177c65305dd0bde32982f685e3194c17842f58ca60bd232fc64d0cbd19b6327866c89c3194427044e58ca2139226ec65109b9137e32884de89c7194427145418a5215022a1c5290a85442601e9108850b082414250e5840e4392873c03d21cd438606f90e0a26b14c489a51078bda441a88dc6552235428e32b90a2a1af081c86b50c5841643120f3c03d03cd07a601e81e883d700f40f541ef807a07ba1c9c03f072507b601e81eca12f00f484b44f38caa13ca278c65509e10c0e32b830289ef195427b44ef8caa13ba27ac65509e906ce29b81b286a314d41a8456f8a6615ba08bc03b022d1536298854c8a9f14c42a7456d8a6615b22b5c5330ad515a629985688acf14cc2b342fb8cae0bea17ec65705f90bfe32b82fe8603195c18045518a6215428e9c64d23a5423632a908ca2df19548b75133807a44ca337c66f0021477e08e90e2a3bb0e4c29a834f0c49476e2db822d0456189422fc45d08be009a8ecc5b70b6a021c88f51d78bc615628eac039007a0a428e9c6510c9e2e2a8d7c01f07aa46ba8e8c3d50172021a8e7c4cd0951473622a86248cc3193433051758a56179431c91cc8f4b45d43d251cd83b21562876c64d21d9472e31385cb0cb7193432d46d58f161b5232ec64d0cb94726228850b09bd43b632d87b1a1da1ec2816d0370a7a40b237dc50b0cc9198633086faa38f194c10d831d05dd471636d8700a38707cc65e51b7a36e015a8e0c057236e02528dfc4c9094d1d963c587648d27141c89b40ab80621e7c34980aaa37b00c405551bb8bc6155a341c79b0d06015a221c4432317462c02b51b98ec61e743d44281850207a2686c49309360632662c19d234e130a654c73d0d3f1e7c34f47918f4e1e443074bf38c3600ec308803f095a16bc01e85bb00720a4468c8bf31952331468691b9183946968d286a2a37309a4242882ca36f467c34051b58d72067a8d9c6e70eaa1a6a8d8c65521bf2e745bc850b16c91a2e86f868aa35f0e4c21951ad864628c28caca85232a2b32375c79d0dd51e4e3ce87930c1d1d063cd8740a3571ad48d4c79f0d25469e3a091a58f361ae28d1c6310bc610bc216850306f219b48918556a3430c74566519f8f421a2a8cec1830859466e16c90e2a33304c4071806ca32f0c7c8cac3211439464e072806ca32304d46224b598a0e2d62450c8a100d91ba637e86e8a31f13142afc0570abe1d0a8c5d18b0d0546363a0918b8f361cca8c4c039052d1b0e3cd86c2a30f036c036474f8c66142c22884df0e9e1d7c38187bb05e6166433650ad8bce18cc8565185823a04942454659a12a18a42c88658a30707ec0dc5181869e0d1c23e517f8ca60c7c8a4473b8f3a1cea8bec0e700d945ee38787048ed71e2c3b550fb8ca60c7c87d47b18f621bec333c64f0cce181c177517991821e8a8bbc4510a0a13728bac7a70eb145ce31885e30cc945c618d913ca2df16d430f84f4a2db0f4c2df51218eba44828b5c2c722d311f48b3c361004d45962f685bea2c70c34819516187920ff28afc3b700d9)) (q (ReplayFast.packedGroup 6 0x42de41584b30b8a177c32f90f50bf6189c23b8a4b0cca1eec33c851f086a11e423790b726554c968898664a6430b0418d830505fa050c47b50b78cae4c82521c4b31056290c9928a4b0bbe19ac3dd8679264e42dc2e2865f21ea147c3138435265211e4995864923c14cae1e488fb07fa0c342eb898ea65311bc1608a390a62195c3228624a64f10dc28f532588ee290a991c1d10a9d4c86160853126224782920c51f0a1223d285bca43105612cc2e285df0cbe43d42ff85fb0c4e442c3dd8679216e11d492084370a3e496e2848a25061623d2920d25b09f24c7c1859241144e141c290525ba4b648e451c531f91f64c6c2e99254a483053418592bd144e13e451050b78bbe442c3dd86790966292c28f8437216e0c2c1868a211456260c858c5d72161292e28185090a0e490452550b78bbe442c3dd86790f6a44b425990b70a0e137428f83bf086a23c498d85d707fa0db447d50b791de4c6c47b90b711e14c6e477830911a9496e4c28309144142de2ef908d02660c1426784d1216e08543cc88eca16f175c3e4914904ba096404e90b6948720ac25985c5263228fc5218a23233b4c6432f90f50612189c4c38a450baa07442a8854d076e04bc2694a438b8a4c6452187bb0cf21edc39d85090c66197c87a851f060a17fc21a8437091228d41bc82c10792498c520925b02660bf418085b3233a10a2931c143060a0c0411088f3061a261a415c5c5099220ac98d4a0f8baa498a415d319063620ac31f865f060a476c511831f141d476e32b91daa63b0c1418d813305d64974511531b8b8a4c64264863f0966177c32f90f50bf6189c8858a450f7614c433c931b1482141c92d8521029a23ca98dc65508b6189416088f30616288a98cc62921e94c5e17c8b92a62b45d40ec876d0dda0b7a989c0f901f64c463238624a61f436c97e530d8186065a985c117261303ec07c8624a60f0f242f69270a60b0df434ec7270d394c0e23b92fca603168c2d88400a4a7494c2c54407880e16a41ff52ff87f60fac2df52fd825a041a399c0d10e6610fa866c37306de174c86652fb8d3e043297cc029019a19d297bc54507de0dc2756c5ab0b7a100a41dc3b10ac6435486644318e4e1aa2215c42b0861209e01b80331d59208641d8827063e2082970d2e10d7d4bd61ac870d0d214bce0738448a5e30fd422452ef87d21122976c10d001e076a8f3c3cd23cd4bae2d185b1080549c62eb9270a22f171488b52e98b5216f412c43e987d20fdc2df52e783fa00ac019811d22b54b9631e8624a5c703841f88448a5c31b1c0ee52df81fa189296ed0db020d4b6e10381e6a5b311e408352d78936045a96ac37306de174c2a652d380c6162a968c5630b154b3e23f84d2a59b03c408347538d321d4a965c07b01414b2636386bea58f0b640d381de8d2b01c48de8091233e1a52962c07101594b0e04181488ccf11dc083460ba126230433346038c06182c960d10b257f42a417752ad87a6144c27b50c988be4ab425381152191445e88b90f4a52344fc94852bd8a0e496a824c5071495290e3198669221614242f38a42a0834124820851b1e714aee284850b16e94ae62c6910aa56f03b40864f6983ea07cc7b452b5818a030c78e52b380ea46f2958c0d1018e382a2bfc6810eaa15fa957cf211ff614747fb52ad88be12aa955c6312276448c3c752a98c2e188c25550f9875643e2953c1a703712dae12581d296b32dac5ac8b5e86d3152c1b490f8a54b189c89e52a3803e027a950c63524d14a7e85d8522a53b0c3494dc5d10cbd4a6611082fea52f1b7432f5295889a11a2949c0dd014d4a462f485bea51f179c336528d861a4a2e31491f4a50f456c94352898bce2982357d14d0d5d4a1e3a184c0a50b173c32f52838c0a4a062cb84dca4ff1eec3d6866b0cd216342fd90f4a4fb17a432083910acd49ee2cf82f6a4630c5491852798c52197293bc21d04b949d610e8292a4e7064419f5271843a16fa4e4c5cf139149be2e585d113f549b622784dea3b70b048ed90a2a4d71b8c37982e6a4d343d436e8668a4cf0f24910c5e92441166e2cd84dca4cb01e401352538c7a15ba535c5e714d51d3e18581350e9d0c9e1939252a3ef173c8fb526383a215324e4c5d1139149868919174a4bf14ac31c8792a4bb0b0417e525b8eba19a292cc22d05fd495e2b88568a4ab07442a85253844e487a928c6870f45493e068915da2ba065a8a2c44d228949362de825ca4970aec178524997560bc2923c0dd080149162429072a4870d8423e524188aa48ea91fc061089148f619c828ea4770f4c277523983a217542a8523784320bca91ac633096a19a4919d0bb0a4148c611082faa3170b043124441a3161102917d12f0f7619a2916c5cb2457189c87a52298442487a913c22b045a450a912c07d013d488e0e28258a433113c90c52178c7a485a0abc6b302ad48861c88428a43f0c4c851520f8b0247828fcc32723f1428685084dd0b22165c90752198c52196485084dd0f6a486290ed0f50b1a199290dd09309ba48662cb8664a42f16042b65215a25e137a907c665226b1ed433b90f48adb159c2b685a30bd644d490781e6a4271b7432d52118bd6159a907c1a90a9946be8d787aca41b114c23e520b8e260d6a904c20b03cd481e89684dca40b18a48f1520386b21c3402b520188aa) (ReplayFast.packedGroup 6 0x4e8e1d383a31a894e8606480d117a54e7e009805901414e7601a803117d14e6e9cd8ce103ea32f29cdc20303f232829b8c3af26e135ce6b98c791902145c6394d739ae6358428c8d689ae7147428d8d72a73335942f78cd8a72f043c65484bca72b03048ad5393a35202b29c8d2fb0d694e3e6778ceb07be2f0a9c6c01b01414e2e29e8c6ca713046c0875387806e00cc61153858c26187c256840f09554e0e05a842ea70314cc29b81eaa6ff31f49becd650a3a35ba9bdc59f09c54de609a93778a0a114426f53758a6214d423a8372a6e71d5434053718a6614d42498392a6df467c047536d87da0ecc1b8435f80ae1c341af52e387664b8a9b5c5310a66017c02e858aa6d325942b98966a5e30384978534b8d064d2a9b3c1d9121d4d960a0813d223d4d8e01f8432a6c335746b98485185d4d7e078935d80f6447a9adc5310a664d6603480670b154d5e3a8917b05e14d56285850715d92bae575850915ed157e2af84bca6a7168c2d58292a5af04ac96b5351868e0dca9a7c3d3085d4d3625084a50c494d2e35c819ca69303bc0938116a68f037c04f4f9184de3e429a2c2c704560bea904c56f2412159a9a1c551041e152a9a0c5d306c6154299fc5d704bd4cf66f18f7b046a3f7299dc0df01ce1002923c0e5248d4ce601d8039031d07060e088fea66f050c3a58143266a0c0a3a5c6230e954cd62de822b045a1e82356c63522151a6634c86aca667114c31253318c66114485051f7a3ee468a997d2130cc907060e08902a65b1eac3b185f08e9713dc1ec874a8383070447c532988b6129a8dac3910c82129a37dc6330df5292e34191b491ef10d42b885f0895f12bc0a185bd0605070652588f70bbe19943da86770382240247bc50911ee23d2993c14305f923de28388f72457116c91550cf8a66433a990d09322e54c7e8bd87bd22154c6e0999255879a446a920c31905a548ae0a192aca17b032c151808f0dc3467c3704a2ba216166417749918b02192a478c8f911e2240a4c3d12f11f71eb432f48f191e22402479c5df0b8e10dc2f848f191e21ed433b899091e323c42fd88f311ee1e7c47f48f38c4e23ec298862911e617ec4c390fd11fd261e3e485030a1223d431f84c9217a05043ca82c3219123c64788a2b0f6a2404314862711e623ec90788fd22e6142428388f50992261a5b6c50722e5295e2b882990be528ae33b89011323070447f498b83a2262612c825f056a02823e2c5c524561f124c2c36106a11f163e281c110560c2c51448d58c2e0b4a415c5c50cbd1f162e289850f891ffe16082d28f8b07042e2865f061a263416087c48f8f07442ea82588f8b0b4c0e88a5e8f2f1d843c2436ba126442a0e0c5c5263207048f1865f0c4e0dac52288f3263220ac8ce82c114450dae0e091e30bf61e7c2e2865f060a189c2ff843707b61e5c2ef87c5233a0c343e3882914560dac4c147c7861a0c1416082d302061f1c52b8b6d131d1f1e18282c1061a14c40e881c913161ffc22a914b0f2a0294013863f0c7a0d941eb8351130226244c883790a1219943dc87b70f761dac39d86790ab6123c29182d9029a05440a18d9e8f8b49542e285df060a4c8488587b90ec617c42b885f504061eec33c82c111f60b4c32581d10c7e235447a92410542142425b852302461f143e3915c8f3f177c283879f0cc9496e0e885d508f6154292ac3050f9223ec98d836b8baa074492a854d06ca0dac08281030b12457c16991490586498c900c097004d07062e281c1130b0c1432f41c1930a171498c81c11446467447950b78ba60ff4202854b01c216242c3806c838326143cb85c5216e496c0e0919d21ea289c31391f1145507063e488f7130e480427c8455211a472c23e931b06c203c42eb81052292498c04e809b00da009c0e0931d85860b4a931c26104ba07141118026a4b72884478919d8616197a85bc9850b8a177c28387490cbe43d431390b7144204d447850b7a16e46741b6931f06160c344c1519d94560c244c750b7a33a0db485b519d8bae495485bca2b026a23ea51cc5730a7d26162e289850cbd261e47d91f111ed26164c387970b8a177c1828a39061a43d431382c105a6261419482fd246204cc4c791f11316141c3a44a39860a0b044c385c50bbe23c451c831b26420bf428381330e9128e62ef8a390f72442c525c63511d928e616082d30f92195c2e285df0ec628e491588fa948711f451fc6150c9528e6081853106da47842e981c90ae2190c89385f10c4a10d423883fc930b28e40e88984930f171498c865f21ea189c52282c111e620ae182830d214e261a3cbc5c52632177c4158a430f2e28fc31985090cca1ed4896919d1446197c98e82c10f16498c5204797948620ac25985c50bbe42dc92d932721ee197c2ff85fb0c4e1e5c175830b265a292c3a49328a65b11d498f4797896628945158509241e47843328a2d0ae21ee43db876b0e761e5c24582db14154ca6182831b263623dc26784d108aa42341e684ef0f9245240b1833ea64f288418f8a0ca4b717148f1865f0bf6496c2ef9326a16f290c18d85c50bbe195c85b932905824cb48f1865f0c4e0c1499090a3061a16ac2db8221045a08ac3ff898f22864c4423c854aa65b197c18d83052642428c186822113094c9e993932ba1761992994c5070e92197c099830524b9))) (q (q (ReplayFast.packedGroup 6 0x538e22794e2a9cf18fc2554dd39dba374c0a58f2aa9cb3b7c797814b1bad538e1e184e2a9c301f405047978f2e17caa6fc0df014d53761da8372a9b717842f954d98b02535e31e8568a173174c2a590b90a993b467688f18a9ab0cb4a5e4ebf9d7e053c6d24ed19b86052c768438f807e0e3c01354d381c25142a68c5731759533e042807b0805533612e94010519532e01d80390319532605e818aa173072485c514f8bda453aa63c227065a0c0a903c6fb08a2142c90387b4a98b01ec05254c381e21ffc0e98067020d488e10f9222a9831d943b18541046617caa5fc5eb051e295c2b454bd844e428aa5dc0b5085552e62e586270a8152de1e684f2a257188c162912b09ed118e27884f308c60f6401354b588c20f5c27754b38bae1012a58c1c50365262600e821f13111d862e185730ec252ba909d213221552be2b991748e8b04943a252ef81c24bba41dc20b10754a462999290a1931454864509d8a56427284cc623213144d62e29134a19b0eac86653f1872e4fc2a08c11d28214b9629992e4a76716949d952358a1248d28eec03f23b94c7e31a931ea90b018496653d7875252129aac11b27ad2bae9aa8aeaa61b048498653158c724c521b4c5d306d1180e2ca8602a94b0aeca5246ad8bbe1ab2a49c39b292551fe1d4947ea32700ec8c954ad818e4aca9ecc0cb27b152ae06391bca7cb0e8c9f253db823e4f6a049c0c701251a560608694897f04ac25f52f787764bdaa27c3cf289d4b6609792d8a85b082ca16441d87a61072953c1f3254d4ec60a593b0a72703049624b6b841a2daa95ac0c725694ac606992b0a3e718c48f949c98b8a2722937c5c524dd1e3e318878e85030824140477d8ca61df2152c0c5054a4e4c36f48ef838223ba9f1c07927c552a609692cca6a30eac9a85375876a4dd2872c1a921c9529e2f680bd052d4c7e18f931f21f5529610c831f05dd44d689a86aca8cf0b14a3354a383a248e41fc933ea94304d4270549f861624faa4ecb510cd9526e2c68593258152665648b19063a29ba25fc49d022d12ee25d8053097d525e1d280d30ce9525607080a688e711cc312549389020df2a48c033023e1a0aa47c54b03a5523628a84a8a917003405654898b5210baa43c5ed085952161029483824a1a0aa40c10700364fe40e5809ea8ff0494262547d805a1c543418007800e0d62a3dc0df28a151e62d985bd086551de07083f5259551d60979439020d51ce2d185b304b11af636286bca8e318fc2584b8184222e02a37c085010616faa36c3ed08ea0dbaa35c0e704220adaa34c0e50891519e1618026a5b706a496d5465868e4f3a8c9c12923251ba615d82df0dd20bba8c5c6572315518e88a85f4852b46a434f91bd00120432146c2950b660a3213bc5e104ed518629585dd0ef5517e3de866aa897512c1fe545d838e06caa2dc30912450ffe1ff84030ba64d42a2cc7ab0eca150aa2bc5350a620dca51cc5c3147142ee87e90bb0a4951560968107259a03d427a545381ba514603d809ea89f026c1118086a89b086c3cc544b8bae027c203544989ea058c27750cd868e4332a23d2fb0ddd51169b9857aa8874fb41c9544180e25102857c5d3215d51060608090a87f091c2df543d834e076aa1dc02d073e456aa1cc015025e0ee40365437875e01b29fac11b27e950d63a184c2a8671c9c02b53a99fa60b5c7e5530981c24ea296fc6452611098634b91bc84af095c2d5826081ff03fc96f54318a3a1312a17c6a50e460df29f0c13127c150b62b181eaa34f469c0ce542b89d213f2a14c34306f9509e1db8372a84b0ec41c9542387f202829c8d391032d508606e80a0a83f037404f436f868e0eac1b7541d876a134aa0dc0cd07be0242a0cc0730121505e1cc837ca82b115427a5413823a0814a08c10d281f0b94a06c6f70d4d502e2d48432a81301c4a03c0c1237950160cb915905c9500e07b8116a80301e406a80a0a7ff083c85553fd81de045a9fdc0f10ccd4fe600a806ca7ef004c03653f5806645721a4c34906e14fce31f863d07254fc601b834324054fbe1dd8448a7db17a42b44499893218f487c53eb81fe11540a4407d80fa01fc2df53e9877204ac24b84d28e8b13143a282e6a7cf09bc05640a380c601ac051801f06dd4f961a1855506fd4b6607892d8812701c41ef8092a7c7035404f53e181ba01b2206c40d083216fa9efc3b908914f761cb834306fa0d64389871e883b144c2774287883a10942df427f84fe0a1c2df53db890a043a9ecc23501254e8e0fb93a2a34f469c25e53d783fa0b5c1704667825e199a500c06514014f560f981a703794f4e067934a9703039c5c053d1805a0e848ad53cf87660fb423d836ea79b01d405653b5a76a05440a68bb8a797121461947618a821d843b353c997a614745ea53c782420b8a697cd330a3a34ba688d3c3029a34429e2c081223d4da69b48962a787313428e8c48a783349c0a68c54a77f4e7c9ae519b8242466a9dec0c317fd4eee2f78c72a77311dc9d553a787be033404a53a385aa0b826b6d3a31aaa0e7c6b651c3a74e470c64f53b7801e06e29dacc4302962f1a9d9c5b726be097261ecce5029a30f29d8c0c9275f01cc04753ad81a603145ff53ab824e03bc0834d1782da0a5a688cd110a3a345a9d4c3f501414e9e0ff81f9190d4e96016802b191d) (ReplayFast.packedGroup 6 0x541a437c3d32b4921b628487898c6643f2074cb1516062c5c0748aef0c661424437886d137612dc25a84b915ca1e2458990fd0f721ed43dd87630cee19e491685230bbe17142fa85f10406033ca224789962a2c0c21a87890f4648b45858b130b8a10dc493865e93772c545818b1701d22bbc31985091626171487e87b50f7619dc33c922d2632197c28f8b0b15ca10dc493cad9216226ec18689268f132c0c58b80e915de18cc284914d212619942cb85e70f1228b484a8af890e318cc85041b18a164732074c8710a2a2a04adf8453162a2c4c58b8b030c6a18fc26484ab094e0e2c0748ad90f3e2be48598141167256d49b2879502e61e8c0d881af2126529c8a08a2cab6b21c49168b0b0a62519c3ca40e98a2a56d4adf8b1516262c5c581863f08a6132425383870956044c54086350b8a21c48f38af90a0e43f43dc87b50ec619dc9168b0b23c242bc2b88589039217cc2f8806d21920a6421a80b50346026407455bf90e256fc57c90b326ca0f4c85a8ae51502145458a8501162e5704516914f2b620fccae1c22522d95706493887122821ed433b922d251a2c2ca5189baab7f2b945818b17150218d458a95bd8a0e4862addc66b0cb21ed2adcc13100da0ebc1dc842aab6f114c26484aaab6b2c4c2ef8b16ab6700740108148ab6302f428a83d316720e2c847427d841206b413e81e6a5db1a8c36592ec845b189407f84eb0291029605294c5045a0c028b2c22722c956bea5c91b9a37248b2ab9c455083954ce1e18778a5c307cc970552d8c4254b2a98c6292a614cc62839330a61b0534986552586325492a7fc6312a65425628994fe8e9b0aacab9458f889e066c32d858f0b221e4c3a69094ab5b0c6477154a38632528aad5c1ad03dd56a6280841c8e971dac3a555a783960962ad2c0bd211d568e8bc91c6ab4317742f851c78576471aacfc21b05dd5596320956496832d042838b48ab3b2e642838b86ab370d1c1b844e58dfa44b42724d1782de345aaccc0b501d1565e05e8184a9931454a64559588aa4ab2ac9d091255a11542805591886e171c2fa557b88aa55eaac7c5df0be1563637082a2a2db19548b652698a0e49a2ac5c31f22695626155958786560cfa9cbc11f272d561601a803305bd295e5078a570f8d55d623e83672ae949eeab888f889cb49ec2725583aae227daac0c5b1080955fe32985e704361de2304c5152369136e30484db2abf194c10c85c90ef1528ea5181d104464d04aaf52b98576194c283844f257155f67a181511bc955ee09992acaaf3188c9565577819e4572abac10500d955ce10e8258aae302f4ab7c32b2adb0aac2f69274aad745ec3de8703225e1144285866d0b2e1392ab4c50723054b860d392e10379559e05e82908b370cac2cd5565872212c2aadd27d05f143ee10c95649e4f0aec18f949b0cb643ecaad4dcf9b9e3c9c0a58ed8aacb177c98f415782ae1c0aab1c30712015586121824d0b7d0dae226836aaabf519c853544d8bce5132aaec5bb05250d8e2e99127004e0d8c1fe555ba936484aaacc44f06d543ee3d18599118243eaaabc217053608f2aaac1d124720fe412b47918f6a198633b922c8b2b1984177436b8f22163c2ca836b21e9554e03082b6aaa314a4928922caa9f0e2c1a851638646458aaa6c03b00720612a92c2ab2a490dbe2a5836f0ad9552e18394a4aa93086498f459b8a2a02f4aa4419b8f521e8c3c9914d0b3506660cc804b033555262f6927d0722423ca3c842b07920a4caa3c3bb25e552fe11294beaa8b1c1417b5543851a082c8fd51358bbe44d2a92c21d0f8d4ae68bf95250f6e16543c9474ba9da45d2257c1430a221d2c25747918c9a1e443c987b50f524ae2aa0c5e716a31e2c5a886faaa4b194433287b72a4a1ed2a9fc07b28414b0619085e704364b02a9ec29b0be554ee05e85ed229e54e62de8292a34b46940885101a2021edaa9bc5b304b94ae695c90f4aa6b1e8c84988c1145554ce2f1855aa37746ec32e553186161972a97c209056d54b629890d705a554ae0508256a1230f4c848552992660d5c4b142cb85961892a8cc50121694496288845b0caa12ac0b995192235434e1c886410bd2482235fd12521a50afe05e828c857b0afc15e866f0d7e06e2a93c1d90ab554963c9912d0b35051e3278146aa47142c90c522f8a1648bc3c5460f8bce442a1b5c36b0f45180e91689628b3b02f40c64147828e183c3c9917b0f6e28aa0a3c59d0c0505160a38145223d54861e48400aa3f48b458051eda3da043aa79d46f29e554761da8376aa371d8c3ad5519a256545e2da86248dff0aec31486fea2570b0c8955515a8ce1892a89ca0f12e513ce1e984f28dff113437f55118bde4192a87c5ef20cd52fe0f294beaa1b17b4217468f8dee1a3a501c9ff0ae6280aa85c63d0acd542630b864a8dff18ec37f46cd8d9a1aeaa83c1b50475541601e803f0add1af635e81bcaa0715c45078b0c87c70f0c1f1550183b21dfaa7fc3d3229d07160e282d28b9b173429f54fd811a3782a7dc45b0c4945b62f6916ca9f301ec0a454f786e6101aa71c13529c553d600d8106a9e703fc0a446af8d5e0562a78cfdb29be3782a77c1090961495e36d876304e617cc0ea9256a9db15c450754b18586087ca5843ff880e0eac1ff54eb8792100aa74c1cb04ad4cd699a874b0601)) (q (ReplayFast.packedGroup 6 0x1ad25d0c2bb0a6614c45d08bad2c9e576cacf564f8a660c2c4bc55e18c420b4a8acc21b0576098c29885332c9e45640ec8ba10b96189caf09628a2b314cc29b81ef194632ac1028333066a0cc46508c59194e033c090830b05ce45640cb565d863a03a40ec8a32acb75924475564fac9e2ebab2cc5310a6629b4538857314d1595e6708c5d18762f040a59628acab2e442b98b9aaca359446385653873a0e6c6bb536d8a6214d49b6565198b2155464254598b96189ca2c922ca98f5934a6348c790ae231c0ec883cac5358a44be564f8a6214cc5d3564d827604fc88f564bac922824475830b13815926b248b1d061a24b2b24c309060e25fab23d3f7013d591629885372911590e33b91caac832eec62e823518ad58fe1348c58ac7b082c0f4563b986e30ec11a8bb8ac73326c11a8bd8ac6f32fc6458235178532260fe8201191158c61dc812f2c6158d610080cf054d58ce651855519d958c62db85a504ba072c070806cac5f0fc41b854d188f2588a9c5d38b18ad2e9ea688ba6a1e71d8c879562d8bc21774536562b817210bab14c5310a6625e42b98972a7830c149e093fb1af9589e1059132ac4b14c429992d380ca4b4a501c5310a66280ab11c3b528ad2dfe2828b7eac4303bc8ec42498a6214dc1249489841a074a9ccd3991af94eee64293bb18b94f1612e81d28e17326c29e8d4c864b03dc9e242718242438c17280c3019e1bbc13882750e16086c192540b981634fc1378cbca30f0ee48c35321a2e6448ca7f52818b4652223adc5d50b021532330c5a3281515ae433856b007e00ec33088630eb6460e22d94708eb71984431887f0ad6016c02f84b310be134c319850923ce0f4cb1046618cc2141c43f46618cc2216c2b5803f007212cc21583c9086a10cc28f85e90eae4c8443f46618ad600fc01c842b07b6196602c805f089115ae259886710f21984431856b10b6140c32c87590a3e10dc43a4659a25a19dc8c185ff23c515ae281803f00720f2443a85c52c4610b421a851f0eb61d643b1912d0cee196487a885d0bfe4a042b5562390ea171428185db0bd221fc074874922e61ed43dd86770cf2197c290814d0fa5198643c850300b6017c259850f07a6217c269887f0c66588427c88750b8a43f42ef87b90f6a1d8c2b585a3082a0ff41b6866110d515ae43a803f007a00e421684350be215c48f0856b2c3e21aab10c86700b200fc01c805f10b65884224842ca6434c8407456218bb619945778874ac3f15cc074561d875e0ee4214561ba29e5454ad24463a96a2ce42314e5d9cba3b040b38edaa3930b048e44989931214242858b7693132d8c2838b5a838f17540e38988aacb00ec01f84b096172c2c0a185032aca586699c9336aacb0ca45855503a2822ada8f7d1ef23792c2e2818b1b16322c142848af108b60f4c8599565125203a4a81961916162a0ab0cd2790cbe2b9c2e791e715b52c2e22d83d32166559407488750f561e8c3b590932276450418d8a2f16160894ad8550396320c344de9571150628bc8a087b90f6a1dac33b9175245a540aa77c63103b2450419187b90f6e1dac37594ef29fd3cfe28b8f3eac2f14540c4561585b2077aa1bc03f286d584e06f80e71d5958461e483612a9d2c4e1608b1282af0c1c0468157246d522e22d83d32ac948de183923684f3015c34187270d2e522c1bf427184f21664138560f8a6e07bc65d42738bca09cab06c30904320c84b05c5e721d958260998b50ac0f1744186865aac0b0c7c37f5603a6421e8aab5c30b2149139628584512ad6139417b87b52a2f16643365515875a0e4a1ecc6550b6a0f64a8a44f78caa545c27b4147889a18cc0a356018c6219b2affc3d5017210ca898c5290b9644c48e555fd8f46197a1f3c0e127dd0f861f3859107c10f8e2e783e2a57f45ec3d7865ea1db43b4afe8601257d57f688585fb21d92c2ead28b0b294d57ee18f86ac91f7171447d55f98b8a196a515c635145557de18485d104321c0c3d681352beb196c30082f4a38b1b543d5865e84e70c748e381d9238a09caaf9d2db05a557c610781d2abdf0b1c1158302abdb0f5c1a8487188a2142c43855eb862e0b0485355e9865248a2952c5cb254953ee32a94faabcf04cc8bcd1790cb557960c4808103194e0e2239382a2f345e417a50578a36415aaf1c1fb05461b8c3618683000a06e2af0c30b0b29577e30684deabbb19843c255dba2f2472aaecc1b52b5d575e11a82a2a373172c8dc853eabab16f41fe55d3826a25f2ab2c5e9072255940b88432a5f74bec37790caaba30f3459c911aa437453490d55cf8786481aae6c38b0851572e18389aaab93175c1fe55c7826a141c89055c58dba19aa94ac4b525293c9e1848f26ab830c84335502da05a3dd2a77c2df06f253ba21cc43907ce032c2fa55bf8ae61e3a95cc6352571548e3199522ab6b177c3354277853609daab4c5732b41541e1c69208a93b18d479351c986264722a22c3d309ed4dce2e29318a64f0f3427b527f8f4a19728e6c4010a011ec62f3821b06420c2c3d89530a3930ca49934b17871612c258ac76b0aad2c4e18982fc96170de40ea94fe9607142ca4e878a95f3444c885457da6e615f2577c437173d2b962148ad9875e0e4a540c63f0c9528b62e786050bf647248c149bba21e49fc334912f0c0a55a2493d0af0daa) (q (ReplayFast.packedGroup 6 0x352433380eb01de30843739388953335146a883a509861b9c53480ef184129a66a885ad0b6a1b9c610803b2c56447a463c03500622fe4657885384120a0c89947978a6214cc0f882051aaa0eec2c5474780e2023a37cd4910d2d18de1ca86130c4218642998d4907364e1431b46e788fe14cc29a8483090e352456c8d428b2b00d40fc867e898300a4871437b8302129a0efc0af25da1a5a0b0c6c70dde0b82028c07921c1003e5fc80c1011200c42998537001e01442ca817302c23084636811b28121a5c36581df195e07bc13184c083bf00a467586a30c26188430c853303ee0b640ef868302220e5423f837b0c6f47746a1459581d6311c0768c21007647622acc1f705b2076a260cbf901824b1434d86e70a6614dc0f5909b231207c464795d7199101462d685b700a20d5614b9189052501465fc8d2906aa01c406084c10d2e1b2c00785330a6e07bc657805118420b6c0ed81f719d501465fc8d2906aa01c406084c123521ad434b86cb01d6022401d91d9007634a40ba815d1aa231b413285330a6e07bc657800f26ca014416a8cea80a3076c50980510a0e06721aac5330a6e098c1378354898314cc29b80ad27ce098c1aac1ef195d0a9606180cf17d509c62d685b7183648f2136c5ad0b6e00e401e829684cb0a9416886370a6614dc0f785b70b2a0c6c90f827106aa0b5416b8c13054a00ec26082652cbe329a132cca1176209c42ca831b0c26187c3108531063a0994136826b163a2c445f4817102fe059461c84f719760cfc57f8305195513060da82710b2a14c429996450f2e0c7458e80e916222c6c313876086ab18dc29985b70b2a0c6c90f82710a6e07bc651965d06aa59642ac43558a6618dc29b81ef194616dc2ca831b243e09c4b2e82a50a6257c418c964f19c90a962db85950636487c29985370c6e07bc31082710a620b4c18c88530ae20d542608ca32cba07cc16d88c714d2265c5398c170b964eac0778127022e447c03784c914ca33cc19c833b2bba0a94630962d0a3a17c2152ccbf2c6e0a949f18bec8983165413888530ae20d5431082d30a6614dc31b81ef05ae0b540fe8c13275603bc093811708fe11942648cb50676049462c82e70df21d1c25d84c10a3a0e8465b8cb326da32ba429c5b70b2a0c6c90f85330a6e18dc0f782710c26214c16b82d518264eac0778a03824e045c264864a90a7165413885330a6e07bc2ac86131946597416d8a6d182e58cc0778127022e126c32546378b2a0c6c2d685b70c4214cc29b82630c6e4754147829303d6426c60d81f105a60c648ac93e3067609c42ca86132cae214cb14864b1406590454c963a9407280c5034a9982962f0c5ec82d727722eda429c35518aa2f7c6428073046a052c85e46378b2a0c6c15583390b5a16dc310952d05a65914147455999fe0b5465e43559916327c16a8c1b190d09c65658271067214cc5638355143e17942988ac3159a172c14c86210ae617cc3c3871b297206d4169435584e21884155964506720b4a138cacb159a09c42998ac710a621542988ac30c2615cc67f8ce104022fc484d85592bc218dc19d8aa7190a192c26480cf21d6534454c83551aa92fc61388ce10b2a0c6c2d685b7051e32f41338a1e8ab314cc56385dd0a622b0c2b981d521361564af08767060a590a138cacd0ae22fc42988ac30c4e172c2d68595063616dc60d828f143e15c4182833b23961eac3b286db0ec652e429f8533158e179460d857110a621542ca8acb0be617c40fd8267073e328c1388c588b2b14cc2ca8ac70a622b0c3098acb0ae634bc3258d3f06620cd46938c8527822462697c5330b2a2b1c56585dd0a622b0c2b98abb159a19248798bf098d334bc6344bf197e25782879c5cb060a0cc419d91cb18d234bc87987aa97e314c4aec8ac28b2b2fc419c8594a31314cc29b820903d5431e863803d0b5a16dc1969189218d310e6218ca0a18f1884a6345958b2a16b42db832b218d456629b8535010203c40134ba18b8a172c5d2459597e20c645d0899714e614c453485cb0c4e2fc4182831314660aec10c859498870b6460a4c1b8a6614dc10581ea97e32e848ac8d0317e218842db830119ca4c34b264bf199ca4c3430985ad0c3e16dc31085332cc2306c169909b01de05cc0b3817d0302447c62184f718ce2fc4b31806f0242030c14880ad146629748d481352ccb1ad40cb56638c4214c429b82d316d65882b30cce50c4214cc16c8ca721360b4a986c03b007a4c328accba10c420b4c8ac965f8a661884169909b2cbe5914b309663060e559c4cb56638c4216dcb318a332c9a0c02b31c62105a65914299909b2acd30ce6098c330aaa308ab30d65f0c420b4cb2285332136240cab3c5ad0b6e559ab2fc5330c420b4c84d81b50b5a16dc3cb93b30602559cb27ca7314660c2c48147978a6214cc14c82ab14d229cc53896590b9658b43cb51598a66426c2d685b70a6214dc02e8039107a074c15582908f2f1e5ca5c4cab89b244c25d0cba10a6614dc13181ef0a6245640ec8cab06620ca45888b1d2bc2189c0da87611635576e9af805928a145665d0853301d20ca48ac530d98360b6465351598b6e487a5d0cba122b2086c15d85330a6e098c0f785e503b245d46518cab0ece1db4199833506621bf433d8ca118b2329c17b827b019e4c34055c0750156) (ReplayFast.packedGroup 6 0x53468e82d1193600ac39981f126951cce29885330b1513161cd803702de048c298800f076e327c29984c50b1607c41078cbb192913160b785310a6a003c1db837107b6509c232839b024613143a08732997700ac5254cb3819e03245e04cabaca6355c1d48d5e988700dc01a8cb097eb048c5e5c12119e529460158029177922960f8913323851a8e06893bc8b9b35dc9e58d5e82df003c0b794d10f2d05be007816f0d4617341db8c2117d62fb429885710b5a16dc19a8bf50526589c5f4826705aa287462a8a168b9b003c35185cd01ae00e41db8c210a6214d41b894270b6a16dc2d2812d08f6457c20193e3041e0cec12c45cd8d46003c1db8c210a6215c430985ad0c3e16dc2d2853326da327c209858b082e082c1078649094e096c0b28c47114a58dc2e68b6f154a310c14d8a51066a0a3a2e6d6370a62173454f96391885173631086270b9a1c6c3d491cb060a0b4a452c9dd18aa278a351c00f0a6a14c4351942708f631f2351c6a318f920be259864a8d47184c9ba864a82df05bc00786a3105e31c445285310a6a0eac1b8935117960fe463e4bcb8b6a169423d8402914b14c429a8c7107562292417c00f0a6214d441783b3193e0dc41ed8bcb0d2a2f3a5e5c3b30a6643e4a2b8c9f015233240ae84c9270920be00780a90b5a16d421685ad0b6a14cc65d46a382de003c4178bcb0d4616d41bc8caa8d471a8c298853511430ecc45083708d47327c054833d17821a8c1bc85ad0b6a058c21946a3818a327c5dc8ce5176e4acc34b86a319653396054803b2c4132ce07693db29a22f52657c39b29052f2e298853518e60ecc452cc9f06e22eec450c3db0d2920be1bc80a90b5a16d421a842c8df311eca54426d8612196a0b7c00f02de02a42d685b504da31f20b7cbcb0152003c2d685b5195e05bc136d36d085a14c423d935082df02a42d685b50a6214d4664842d076603941b8816f026232ca0b7cc4f015216d42d68cc9085a0ecc072843302d205bca6882650b6e188418185150c3e13d403a826d00da07c46ad8bd91ade30ac01480c1280e0e6c37c426d8a6209b409a885f10ce21e44358627266109b6136936b007a01742988533114e20bc45088a50ae6502a664c5b70b6a021c30985330a6e00fc87c94d1219132be054800f0b5a16d42998c9f195e32ee87c8515085d32ce30f806900ce016caba9456995f16d40078c9f195716b48824ca785ae504a64fc5310a6a0eccb174c8f9af2356c2438c2a98db0c841324c558c4e46e2623d361188e12042418c22988f355c2438c2881ef00ec07b935c987316b42da842c984314c4299916a9797003c0788bcb08f6308461c80f1179611ec6bc4c3982c631f2610c00f01e22f2c23d94d10152184c2d685b50c3e14cc2818c7d0866057425590f897f316b42174bcba8ae01a40834ac78c26187c01d803f0959231e076810e897700e4932400f801e144c25d47e18632027a3e5c4770a011b9e1fa85008ab303bc88f450da9ea027a25dc50d04ca003c2ac86490dce35246758c6d024a12ec19a833d02d235146948cc918420e9416b820101a600cc3e590e28f2f184c32546e7801e140c29986491a9233ac09284bb1a8a0e94068851d0fc61f84525896523e6448c8b9450d8a1a1566309864b176235320b0c11d05b205842ac463782fe12b2286d35b2c4a4dac2d685b50a6214cc3248d4919d6049425d8d45074a1434664916b07620cf4636842d1a8a034446391590c6e311c342814d03fa34241248c8e8a1b3514007820101a614345fc86370d0a00dc2118d428c6f16d42d28029179601e4a00911f07fa040c27e450d9a8a034c10085ad0b6a02a40188685274a4ffc21644bb824a4d6c9b5800f0a6214cc1dd840f17021e5c2c58d431992105c107803707362fe49d280c50d0909861fa9494801f35346a8800f04c212ec9fd94770ea635245e58bf90a3200a401880c118da0cd419e8ceb02ba34a46648125184218dc16b91768977003c309861f0c4213dc25d8bcb07ea13fa25dc6210c26187c27b8bb10112311c130800f1aa2184c30f85b70b4a352428c850d18da3154255833b067a3424664825d029e08dc46e42619aa2003c3738d490a1a184c30f862104c2135427b947717961d4c25d8bf88ea700e48ac450d88fe120454c8d4289773544a0487530a190986373861f0c26354400784fd158e129c2098bf92aca12ac077911f00de11fc2328d4909fe0fd45e580c104c21d0425d4ac79a9214c454c8d430902252c5af8b6509fe0fd456389db187206d4a2c4c398a622d7c2e586270a662d842db85a504be0c1432d87ab0eca14fc2b98b62958f14c45af85cb0c4e184cb0387ab0eca14fc2b8864a953314cc29a951494d3276c0468b2a8dcf184c30f86210dcd003e0078d451aa2184c30f86210a2e3524373d3fb09ee2ec2007cac718da3514309861f0dce311ca5480f127f611946a483a514d22a6461084ab272e225c9ae9159001e2f2a54cc5ad0b6a00ec192842e8dcf35146a886130c3e188409984f71762352461c8a990e7a46a434f86e7184200ec0778c55223e01e403794ab17f11b9e07686e7021d315601d80ef02ca476261cc12519d52fc6077803b223e16b42da8079085d2ec623b84fc958f2b1c08d812318424ee46a44ac79aa23514068819d0d6a1ae434f87411532))))) (q (q (q (ReplayFast.packedGroup 6 0xa9629b85350975025604a80cb064a0cbc9c28a99098a333460a80cb19aa1214007834301822fac3a982a518751316197868b064a1e5a197c32f01290c9604a8325065f03341248c7301960cf46684325865e025406580c117d6104c19281310772184c30f84170962134c23b8cd8865f0cf4192c095019603041248be318ba105c20982490d16214cb288c8518e200e4607800f06a6184c30f85310a663204258848716d24e2c106812f230d025604a8bcf04922eec1928bb5018a0cba192c2491776104c2624095976e09245dd80bf001e0d4c2da85a5025a025423f848517aa0c945da80c717a60ee42698477080a1122192c24917760c94262cbd301a60cbe19e8bc0812b02545e980d31782092419e8bba812b09245dd800f06862edc025804f065e2ed40628bc10d162f7c2628bdd02c62ee4076810f0d4a1c8c1c08555012913161bc85ad0b6a140c219432f801e0d0c5db875317720a9607685748493013c00780c901860a9426293a1176a1a2c4298bdf177e104c5e783430aaa09245db8753177203b4192838108624e22192c413179e121c20b8bdc8493032426280c3176a00e419284c501920a940618bb510a62efc9d0868b17be104c5e785550b6e18842998bb904922f1c18080e905d61a8a124c559098a032415280c3176a214c5df93a10d162f7c2098bcf0aaa003c1248bbd0a7a0cbc2db86210a6214cc5e4830301d202dc6368a668023004439393e48d4705f45e444c5898a0a9435180510fd314dc2988b6b2bc11736027804d0eaa15ea262c00f018613142e68bfd06860a943458c0b0a6e14c45b58be70a7a013c05f85ad0b6a10cc3f4803b0fde0ee49f4812b08ca01b41ae82090e222fa438e93e48fdf0a9434587968fd3030c5fe80c3054a1a2c60580c317c2003c152804d23122fa49f285550e4a1b3c9638bec8aeb012c02785748b9b030c26283ad25e23012262c5cd28ee00e407b8079223e03ac2628c2a8e8b18d415d84e48b9b01e42e687e902fa1d123f4d30918551d1603c8417032215640c4468b877630822e6c0790072447c0759309098915d6a17810e898b0424025804f001e105c2098c8f1ab6043c1a1942e854b033c06882a51966334403c930919b10dd61028203197d02568c48bbe801f003ca68800f012a1e5c298853508f6509a1b8c5310a6e4e6c5b591c2833f19fc8cf816f8296506204ac4c517b20dc404a816f033e0654014814b1ade35f467b8c4f0ea63014018807127ae1a5ca03419f812a003c1ba83b328ae11940b7819f005203240a58d6f189e048c3a98c0519ee00c41b88d7d075208148c7437182de025400783750766052c6278753180a01c40a88d1d19ee0324298853506e20f6c6108c1b05a2336465b8c89193609a411a958d27b1067e2628bd8812b13145ec816f098a0dd400783b30aea30846598c1b0e8a048c298853506e20f6c299858b03e2083c04a851919b232dc64d8d79006a08d420790870736356a04ac5b70b4a096c299819f012a25920cfcca1190e08d44704095805205bc65981230a6214d400783b306e20f6ca2b8465006a463c1cd809526ce16b42db8413052223e204acccd192208d40cf868b0129157e1cd855e8aeb0dd426285330a6e15d403180e703d617322bac16f0e8a048c2988535001e0dd41d9837107b6131429985370aea32cc56381eb03e22f6466c87e9270a43e465593870fde1d4c5fa47e982de13141ba85310a6a003c1d983710e8a2b1c5ec85332136294429b81eb03e207bc2ba8cb302460f6c2ac806f016e02443f488a0958f15d426285cd97b24e6c0b784c519661d1409185310a6a003c1ba83b306e20f6ca2b85330052327c9c290f91956310c33f919f0122510403785cd0206447a2e6c039180915d63a284c50a6214cc8c48c37007600fc56387f10fd61f7461985cd090a15d46648bce986f003c1ba83b328ae14c429a8371098a30dc5ec8cc9a31205bc3a281230a6214d4007837507660dc41ed85330052032464f938521f232ac621867f233e0244a208073180a1d4c6274c9f82de032401481230ab201bc048919f1afa32dc1d48594914322848db4c378c3e07c4aba47ef805214c48438683046208d434690d7283230da3f4c5310a6600c43f487ef181615cc3f948a1875222846054bf5805214c434190870d1a08c411a944121ae2f9a5e1c203040233fa450c5310a6a228400741db8016076a3a2c375001e0ecc298853506e20f6c2628bd502de03243a2919f0d6e2fd486e816e8e8b0244a20807318021d4c62643759ade05bc6b280d1001e14c429a85a5098a16d4201837107560e541ba846526fa048c3a284bd0e86327c5ec8d5b005200dc5e1915a993f003c29885350b4a16d42018371076e35f23a2c16f1aca003c29885350b4a13142da840306e20eac1db839500d20dd42328d7d0e8a2f0e1028cf68e8b11fc664937d193e00a43a28bc299934ff49c34c9f824603449be918e898b05bc0078c9f098a03446b24cbb989e053468e455980761562262c7970a6214d400783b706e20f6ca13846502de327c9be85331ade048c26290f908fe35941d2843f231a12f2262cd5b1ade14c400783b702de327c9be8533098a162c1cd8037024601740f8820f04224d7c61d8c3700564f4a262cd6f073600dc0b78123001e0edc64f937d098a) (ReplayFast.packedGroup 6 0x50a21eac2c1117902ee1ea80ba90670ebc4194ca183e650f2437c51310dd327e06193cc991f1174aa74c8588ba58425f4c45317d10016019800499030874a664c6d8b86530262bc64d2aa130de3149558833719440cd4c33805a4fc2413c507214100361de82112331000e1ef947d0d1a0244001800d104d30be2b191dc982b092ca3d416f87be05ba605c30b23752fd62d185a908592fb66d78f5507be3d2a5f5c3cd21e12fa601f803b09922f9e31f84ac97c300fc01d918297bf4dcc36e886c97bb086418495f4834f04bc0d392dc833f00a40cf4bc98b8617145604bc786860e5c1ae4bc1873e00b406881210cfd2efe083802300c601ac0e7948129ed2ef601480c10ce92ee6a4a80a104a601f2320c4530c7e46fa196c0bd0bda0cb48fe456f8bda19041c8856f2b4a57fc0f2913f08be04542584bb787724bca0b7c0c902dd2ed6097846f25b905160a294fa96d302043d342e585ca50340884ac784d609a47dc4a679c5638841338e4894a30aac93a828d21ca51ca11dc5c9042e0a6c11d48cf803e008c0a448bd862e0b4a450c11f023a409a44cc081029205e48f348858c2e188cab2954f004d11ae08f810e817708a405d808688cf11ac2ff846690e71c0c8bd912f0f5e138c2c8865e90a7383478482691e2d1576a2183930aba10ba424c0c7015d20ce24d92d700460e4a413c02d07be0e7c901481f8b4616cc12f48179c2e09a478a48139c5e3fa41378f9a901b16f4200480988a2138a139c21b04e513b627681488fe718a489a47ef8642086cb054723861243b2351d0fd0cdb1b7487b457588b6143c28084ee898b045c0c644bb8f721d8cac743ef8c6a3c9a1bec5df0be50a2e31391e28513143ca4590b284a314540c541e9886a4252024c3c90809011e11b8f6c808b4d5c26f4043807a00e42de85b1052d01061a1805727e21c9c23292cf06f9001601a8031104e3a046ff8047008201146cd81e90086174c86b80491cee3af41288e87046a205c40680050a7a3acc1f78ea484a30364a974043806237fc413825100863af400282888087010c0f480451b36010402380311bfe00d4740820b0a8a151c7528e7707be202411a8e8701b20ada144c1e9008a366c40b8885011a1fca021c1e9008a366c01a8e81104e435c0248e771d7a001445e88850a7a010cacd8ea483d301146cd8047006a3a0441385d70baa012475e81e9075a010c7598005110907a602385d50bae00c46ff88272b363a941288827006a3a0402385d500923af42eb80451b3600141ef8884808b011c0188dff006a3a0441384131d6601142eb82550baa39dc0248ebd000a0a2445e404984160ec4968404580624f8c6ff4043875a0eac75983df1d4901061458231006a3a040f4909b1cee00c46ff82831d0e098c0208043008a0124af1428b806a3a040f4909b1cee00c46ff82831d0e0a2c11a93e31b350a2e0f48813103e00d401b9320851314f4752827d8756566a0f4c827006a3a042b18ebd006237fc1458ea105063a1c0f485ef04a3104c75941e99092233c18f910710e5011e0188dff006a3a044138c31185e011c14381ad03d2079a002c0050bde3a1a0f4c827006a3a040f485631d7a30c40188dff008e0e446178287042a104c75982091d0e17bc4198899109218ec4678031006a0c8c2f3827b21d219b20f4c827006a3a040238c31006237fc61795ab050d06e6035838903d1011e0188dff006a3a044138c31185e0a241434005806a3a040188dff185e30c4413800504fa0a1a002c0351d0200c46ff82830412036415b82531b36094474c80311bfe08c40018043008e0014361868d011e054419e8e74800b209c0028c31185e08c425d8287048606e225dc231049a06e60dc8e7686b300a40189394866f09a41514325a1ce49d40f3424f82364e420d3c46f0c490256122922480a318d4482404f8a024c9c27e401184920044607804f184a034c19e8c14809f0254309861f0c42013ca3b83f509fe144c27b404f9856004604a8051002252541fa93e3034e0c92008c0950c4214c429b801116d6093c1694011801e0cdc23284bb00a20254025804f009a18842648a99002213141a1831905a658c49cf83db06b21c6437b82e7197e03145f644c5999a03145fe401180a20cdc25d84c9153211940088095001e14cc1529401082e05ac07583db017a192426293dd090e33ecb078d810aab0b64a0944c59abe34b46538cec866f004425d813100a20ee419b86130c3e134c19e8325082605b425844bb80a2184c25d868b0c9512ee0088337001e0d4c30f847d0976014404a80bf064a16942db8259280204b4222948089770cec008433780a2025430f947707ea4ab427f432599b2031460241a7867a0042028c011012a02fc31081a70036027c92080950022069c07880bf00360c942d285b5001e0d4c05083fd0a6214dc5b580510c26187c31084fd02da13da192c103034f18842988537054a01445b5833705a501469d68beb018e3342008c095049214c429b8051049212ec61a80ed012a0c941248c35012a14c429b82a517c6031403a8c5d16d61a2c62b9189065e003c1248c7106863214021802d18b2069c00844bb8492025426284bb18e5131612480c70ea62f8a25dd47718f90cbe2078186864b006c9848c7c80a331cc06380d317c631745b580512bc1)) (q (ReplayFast.packedGroup 6 0x13f21a4c58300d9024e1cb834301260dfc3938690850b06a4142803d076e152486b9561224e0d226eec13109a5373696d820b103936ee2f594d89b6f019caa94db5896a21b42848b9e95df12d4436850915dd139609a84e49b3713a40c249ff8bbe261a459c5ed13fd22b645688b29aef06bc0f54d55920e24ec18f891a9aa30c7448c4d4d9c223c3c1348f1c9a930e5c34249f393b227cc4f349f19296142c4ab49e5949a142c52a49d993ca141c28489d893cb27c428289e4954318d43188633154135161918a749a8718d446b4a91863a0c8454848b39166270269fcaf50a0a2bfa694c0d900d9349eaf2814899670f242f4842c9953086c98f4b5d8eae1482535c03d041601b24ffc0bd23f527f62fa9113221927ee5cf95b4934b34a44d249f38a16276a023d33d008e08cc11c8dcc808f011c6dd45418c5615024f4c32311dd27764b08921063e24324e8c239138f14f4022406580ca01ac15b49b98c7e56da4d2cf77046a37724c1c0bd26a522ce4c18323133122b645688b2931f00b401580291b69262e4c58b0915760c74532498b931628a41918a7c93170c8418f8a14930f04d45a848e38c6a0b72462c4752a39200609a880091874fdc9fc8148917f01ac03384d29177414c833853d1f0115fe29e83a30afd22ce4d6831d132d22b6190831f130113762c885ff09b9228e0a19334901f10dc94f4045901e26e41948044901f27f447189ff008a2694195898f0436179c185931e895f47ac03681a3067d01164fe89f311c627fc4d284af13d201144dc88a302662c4a257c4af13f6274422a880f086e271c27c841c901f12bc4e8926f13f6238c4ff880f1152277431f84c90c9615c4ac787850cee197c8ce830523b626e2454c5df0a1221b43dc87b50f761d8c33b86790bea197c2918299060a49ca257c62913fe269431a880f13e627ecade886113d244d44ee831f095e26e2451c9ff0c6a4af41918327131d0116022850713e50bce10d832105e5011609a830b008a0c7c4d240459756011492482f3225e18349bd43d987ae0f623d2c5230f4a197a44dc62508fa0d4c00742fd859204ec17e45e58bca549a448c96b12fa10dc49d488d827e009a443c5c7086e17e23bdc5e10ef5220e0a190888dd31ba4243855a90ef01a491f48698b8e10dcad048658b9e261c8f448618cda21b242cd21b0f45211e284850716b920c62f185df14d5209610f945c8f0308d49d8434b876e0d2c1b9400b818a1b8c36f86c323521e0400580ac903b0b4c16181e6903300a4065915a902b047c2618ca908d520462d485b107d601f4a10480b924a0c244b84807a8360f7c97a480381da04e2400c6070a0e48523f6c5fb0c0a349a397c31323b51cb628386070cd219ac89792828e5304cc3c5454d8baa15320efc1f503bd1c0e097847928391b660768483021d1b5e190928e8da3083416946078a0e1eec33485070f7619ac36b85070f76181cada93170c7a176ca8286330c6a1b4236bc5070f7656d42f3863514351b4e15d813505ed01163dd870305e2183402246d18ade2a8a303c5e32c01011602282f30c0e545a349c0b503460632328c51f2a3617c22a1c1a3034201b2271d0f908590f9614d94da87c31944a9943bf86ca040c01342ed87960d42120c023004a0d448a18106844f0b6412742158c8a33920acc3130442089c18c83050a5600a4015802d042a22cc3fb88771032194c10c88c90bba172412086d30da21b5c39b877b0d660efc0ac8133026a22a4846911b1122226c25a8466842b08543df8803103a0bb42f1931f10010f0e2e2929710d90bb601485930cbe1e8c3d690930d66207489d82ed02b10856016800f00560f0c10a85990432085c432882510f618c4349945910c221a42e9916c87871744014802b1a89089e1828319005200ac1e183e1116621dc46488190432171c113872d04810f86014802b005a173c32f87ab0e561b541f2859f0482202c1138814878700a40158887100e21644e48d48844f00a401682268603037c15b4227886e0f82110c8c3117e089c1108300844f0f0c44185c5005200b432f87ab0e560f8421b88ac84430f0c4418227114600ac01683050fda03a41109459058222ec8a585d513150f0e1e18d4301d10f0e1e1832710610f0e1e187b9118a450442343c3879200b4007876309c6189c45d85d3078632cc41844e38daa1d941e485c5005a003c01585431176174c659883109c657ac40844e3805200acaab43c38bc21714314888d23c257ac2b8953d10210c0669f8810844f350c07485c5005200ac01683c307ca1ca4397872b229a1b643d5865f23c60c142ff84e302660b04562830110220854113823d053620c26a1c8bf0b8a1fb495f8d428fdb0c2c3f64d43917e1714014802b1a8620c4ab888111a9308646a2d1c50481350e8e388469a7f0c343f64d2f823a0b5c97d4c9f84d6327a581c5e7160534a611b82331b6d1a3e34782e69a4f475c26f4d09ab8a57e267dc3b922f933ce08e810c99d701ac1f880a3039a0dda2c7c64d0b1d0af601582bc97bb17445ee4337818a0cda127c0ed049d339609792dc995f00dc657416183ee0582664c64d2261139631984e4960718cc58149bb8a0e26ea62bc62718ad15be28a856e976b186c5da4cb38cae4592399c3bb0e6509b62e8826c99570f249c148bd872e) (ReplayFast.packedGroup 6 0x359a1c3c387107e16e42d78c0d076210a2606c6110c9520fe6068c27070e35d419e83350676348c67e8cdf0402034c1d285b90b5e20fc2174c31805a480a41fccfd024a34f432b815f02ca314c0028c3105d60b5c41f90e2981b0cec19a8387184e16e42d785171a6a34640d081a3085210bc8a7803f02be0594606806c870f16e42d7838702ca10ba1c3c38718620cd469e8c3f01d64c0c6bd4c3f99fa19246538d82870f0e1c2dc85af085210bc8a7961d007e035c0af816b02ca04c4036833b08ee34e468f8c0da17a30321c3c387184e16e42d78c4b0a2e339c0988c3e99cf195427e8d709897195427e8d7a987f58742694c1d8c3618441de83b1094d0e1e2dc85af0c361844217816502d612ac32a90e10b7248842d78429070e186c3089565085e035c625806d229e05940b5815f21ca303461f833b183a339a61fc6550cae2ac4543833b23222462606d0e905d6303461f8acd0616246261fc2d7187d43a6182861d0cae59244e081cb05a5439630d8611095612cc0c8865721ca34f42908c530eae0cec8498d2322e60bac07450e58c3618442558655217a43865d88d389897186c3088129026212aa613d0a102be312c0b28c2702d634c46b586550b72453c85e90e521c22ac409a8918a1cb35ac85e8c270cae2a1c870c2d719e142f632a86570a0e42f453d8323144d42f618f8321142542862dc85af085d425e2d285b50801422616681a69907320c28b8c7aa0a752b434e88bca04f033433a91a928113b0e6d6814f1d853f4623c93aa9f4f0b3c3124e09806a00c47044f9b9f363f3c7b9c1fb1ee53e6e0fe82011ed53e3e7cd8f8f040607d47d34f8f9f363e3c0fc8fd09f3707dc10282011f353e060fc82051e113c5678a81f71e653dde78981f71e5d3db60cb91ab0159307668282d718393d3e0ba84a683cf08240f34beb83fa0b5c9aa86ef0de21a7c36093b7021928e692c8026924f2c2c4c448a9a16613ea2b7c32926890abe88391f90ade0cb4157909683bf09a40ef4003873e000a443c50712911dee10d877a8f2307444a04527858224ac1608923058224b4482827f0586188c30b85270f721ed43b1867712524dcc48e8791123623cc21b85710c9612cc26489fb0a12247a3c8c2c10f22249431182c304fe241449685270f6a19dc4949373123a0b3c85747918582188c161827f120a24b43c885278c6a183c3ba88ef0a12221c48f427f858209fc482852711de0c8c49648918f5243da443c92d0fa6141c49095b12559149e160827f125224143e9831b125a24ac49188871122247445489270a4e247a493c92b125a218431389250b02162445948a9858209fc494892b0b8a0c6c30b864b0992247c4308627124a478448d843711512246160827f120a18d449487d3058656f4314892110c21a8c48f85031ed9221e495892d0fa6185c14c82b1055e221c325892723d6133c2658890924f13442668891923a2f7c48f48878b8a177c2b885f30f0a1e0c33b90932632451c436891d0a06247c32095b70f67044c8554651a24e1002293c5ed017a15bcaa1427f859a09fa1c2c3b3089109fe1c2831f063a240c13f957111d509fe13f833d070a0c7c4be85c9043209fc0d1819112d61ff41608617057225fcb24865111221e9432f85030f461eb4460867905ea149c09984b32256192c27f93ef208519461c2831f12fa25ac4bf82c12c92172410c823104fe068c0d0831d1206194c18d82b90cbe1e8c46082f50f66260c32847b3858a041a328c2c1058a1ff416191270cbe1e8c0c886510f661e9428191e713ba141426c895528c215bc4bc47b38c42187421a8401283e17b403e46518ffa0c6c1a9836106da0d9ca33897300da02dc31391cb051a1eac0f18765147225e213fc31b070a0c7c18e890312d60b0430b897f067e0a6415882af055625f447585c52c9209fc6aa88910cbe1eac3b188870bea15c42ee864b12f204bca1b921084ff0e1418f82c1063a240c18d833f055623acb24821912fe25f42e282af053225ac3fe82c3058a188c310861705721874893865102661ecc4a3865f0c521ea439b8ce5020e4eac94a864b00d206144aa80b704fe12b41c790d48f670b143fe82c3224e0b0415588eb2c9225fc4be85c50532185c32f87ab0daa08fc044810523d60d9c267864b01760ec412080268ca308648bc82f50c52189c3808947124e25ca1c2c9151232243c48b85c50bbe0c8447687cd06360b0c1c28907086e1ecc454890d121614447b64385921e17142ef832111da1f3418d86170f6624347bb86510966192c1c2890b10c212d44548627121210d448884f917d50e1616186230c2e144492a95d11e9e12ac1c2942d022605c48f5828c8f67243c19088ed0a0e1d24175957111ae1ecc31886331226166c4854f778a2615c43e682c3058a185c89591e70282242485c8629122221842b9890b12260e3c9084651858a1f341619127064223b4328890d0a2644ac8f389090c522184ad8890a8ca317142ef832111da141c3a4865105d610d4ab8914f11ae14543d9863312153db6ad8912a9e4f0524af680269e1f449c8684ebda4da43bc945472384321c8a515c8c121260aec18f8a2a9d0f177c73b4e818ba2583273bc21906124c7a73ad261228138be1d992f2902b03b41d288149c43188c23e4dff8b5e16e4216469188e2))) (q (q (ReplayFast.packedGroup 6 0x13b236cc1230db10f962e483e4866f07d419b41f383e64b1a7f7c0dd1fdd3dbe8ee8bf886ab16b41aa4d7584023dba647c0cf1ae920462dc8810976b18545da41cd8b1207321e8c3d1191d495e2f092568873171c21c419f8192067a968c14b17b1125624a935506760cc418c93e326b91256264833b26aa4dbc324939906624eac23f8189092a4b429b7d35507724dbca3493df00b2036c28a8187093a03bc24d91d921124dee2d785b908654dbe264847f0c7e4dbc968c12f2756041c77f80eb25a242246168cf9023a043c100940d05cd4dd62d385b908094dbeb119272a6db083c0d94ca781da329a9b3d4dd26a2117622e84b0a6c341e480085ef21094d760c2849703154d5e13591b3818a02bc8d982a2a6ab13249204bf98b6a2fe29a5c51508554cf6135839d1779200e03a88029cff0b5c16a8e7ea577385434a8daea3fb211c5c54f018792512a77fc61d0c424222715c9f9053629926c0c5ed2a72521a6b4c0c3019e38aa4f9c9f313b227e266ecf011dfe07f478b4a21944247f25bfcd6919ba17bc6c04b5996b24aec5bf8b90a22744347b0d11306f92b9629a85330b6a16b45724b31966e2cc42858b2a9eaf416ca878fe69e67168c2d5828e984f3d8479185ef1ead27c67998f2a855b4d240c342a9855a0aa40364887910e25ac6138954910f27c46138886a66b412c77d814d1eb94c9e7ee904f0bde4112992c12102363a3a005c00b05453db667e8e5b200237cc8158f5d02423db28c4d26b244217bc8c44d89818603246c44e8b85ae3a2a961c297065a4b0a990c11b22b14c7668f814d18a132ce96d931d03dd28865109043029a3bda510ca21029a41342f78fda94433b542f78efc89c732cc271454d931610dc50a8a3d063e28820e6c1cd0a99452e01f93ed071a452a986c0e527bd4bee2ef8aa125eb4c942fa52ed8b86172402252d199b633640d350c3a186489417f44e387924bac2718406a00703c40a44fefa71a4bf26c3d1e70291274680189d11b9533f667e8d869ed70ee420349d19fb63dac4e88feea59f04fc1638026a58b0f24a43458f8c52163a95fd63f17c533f60678cfca57b175c201847508014ad62eb825ca263168cac04e279c4e44c27cbcff71f2e031472941df818a077a7c1c02d00563e0a7e1d39f2292537a7cbcfc31fed37d677e814b1be905867908e731c2a3c4c797826902c12b1e2c2806c94cf2b1c5338f971fc94a7e1358bbca51f39040a68e04a4cb0f2487852219fb649947904f05846a3c127e1ceb120423f0c729901b823a4922406c5ab10193ef61e780869d473a8c7de82d92035029616080a4a407480c9108de102963b9a910c14d24414a0e2d285b507f949ce2d285b50809459e893916722ed28e69a282fd147149ae7aa904302a237b2932c1511b9549861ec9414a4b3312c7ed43558b6e0d527cbc26f1f2d493627484fea4930b640ef5241825e4b3268cc0331a3139b601b80331cd948fe27584fca47b0844694522182a2368a901cf3b1b5e053c76251fd9ebe3c842f78f54a3f708346944ac7958e299a8eed3711871475e1e494b2a38b026c04e944aa3870b5c87151bf84ae46448c651bb82421a128dcc17f23b146de2988479231a15428d2c24504a616fa8c8c5a50b6e09728c6c2cf034d46267af8df502a241328c3d44b0141460e2d4924ca0bb168ca9b4093801e59445f18c7318e2024c5dd44038bae100a812d403031908a61468293007a16f4112822922ed3ad682e902505ae3ad28bec5ef20992856506843714293e769d48e829d133a2480382db1f39095612a943ea2ef009c8a18350a2db04aca014e8b824250126c6cd8d1d15346601b8d189d4f00dc0198ea683db07c40f68f8e9f4700d40198e629b1b033c6c64e8b9b1a034c0658daa9cfb39f48098e9b05b23ed273ecfa31d160b5473e4fa385ae0b6c7d14fa585ae0b6c7d24f0985ae0b6c784424f85ae093a8b2c5ab2ba9456603a8c829bf300cc6fc514b835e009a713c0cf1c4d44ce16a8e62a26335d47135123823646940cb4f0183f608047804d7581a635d27b6c07121ba3db435b829b26dd155607685549edf07f41028f6ea20b08cc0224f339e2e17bc799435f805614f41d1835e977b2ef48d493929bf300d40188df8a1e710ec8ad50bd806642f2875c03d041201b2874c0311bf943966b581cf04f9438628d851d1ff93d3e7a784aca17b00c46fb4f8180e252aa78acf811e2934a601c8d289b8f02fc6c2803900d9369601e806c9b1b363406480d11b8d36366d280cd1e39361e6c38e0b018236926c2cd8d217a03340638d84a17b36ac0608e109b1b032406880c31b19420601c80d500d9389e95a92b11c4d361e06480c31b0d1226228863b091117e641b8851289a234a2fbc5f90b1a17da57cc5df2b1e2a8457c444985860b14a33838f871e0d42024c049089141ee2d385b9080537ee2f595049b0749ac1514d75818a38426b5c03f075601b26b1d07b0a3a4202697c235008934660188dfa99fb03140658d8499cf0ea428c800522b5320e8de91a92cc931d60b19478800f00b417386f10dea1c4c003915a98a703842244c4b81da34ba41fd127216d0e1e1c3883f18ea31fc6418655176130fe16b8ab0984f14242828960907f195441f8d6b0a3a35d45d88d7a907f195428c851b107e2ec46b1483f8a36) (ReplayFast.packedGroup 6 0x5ec0a4856f282642648b3836105f6103c8b2545f86164ff2729ce530a3a3852a09c56f05fa009a9fecaeb1a7d4e565c0806d26ab0834a1351e5a0023fec28c8f209eef37cc6f785191b5d0a160fe8f771ac60a147834d458bda0a4a51eca3d15223512888d4291b0a065c35a91a9222214747588e5326aa4082888cdef2812395a860c0c901863642848c3212221290e7178b811485422e494897b0612239a0b0c16121212096a2f906282c3058486041e5a82623d49ca830d061626f20b0c82507a6058419f8513296a118c2778a3f28d602f42f681e52c3523d648a8929063e25f20d2d57d2065058641294d307a610d4099831b02e60ca40bd832b02ee507423184ef23ca0ccc0d28a3f0ae20584b2d88f52116160457c8e818b8a17244744161a83a4b340308dcd02c123d6b2d908b25da12ec2848953123e23d474088dca117245447f944d125105869fe816102a214646f74825a18252ac19f82ab2982144c20e94c708c6188c2c0908b1049531e51f932309de0f3471754c1a9560cfc32a94c1079a175c28984ef23ce28fc1a583bb22d6101412290cea9830cfc15a93ef147e1072a55d4ab02f6502aa59c28b126d52b63218624a9570ccca55817b08c6175c91154ab90ee522eab992cc897712ecada548381c24b2aa31caa10cc9504e5d78a0706122c6a0f2c22503ca0a5a7afd4131b5d358e6b18f5ea6db4db49294295852a1ad2a30cdd51b2e0b646df4e29a8c2033c0618e28a8c33c7c0628e1294930a6c524545fa0be14647a142db9d760b6c7e4545d823a39c2a02c06525e52ba6a0281511eb127564ea830715d1515e1758ef8a183144ca0541c383860b4a27ac2d311aa188c1ec84f4a14b429418f90c111d9512e82f90590a3a3d0aa20c6330c6a2a7235fcaf715da2b549f68b0515c6177c31986bea87f39cc7a884851eb150f696993eea85f42340bd91e6a8534c944508e72a84f5424169541da08e3cec28c904aa833411c79d851d2085502ea0c940b0a32146c83a54199eb23d7428b8f548aff07fc2bf54138a3a37b2a06c21f004d502e83c851d20fd501e0619158a643501c77c8e5726423adaa03c1230a3a3bdc8ac8e52a80b37bca628ef8a7fb3d740a8933528a237ca9fccac502f648a29fbd1e9225e181a9f8c84723fb2dcc28291fc828f18ac15d8146a7db2bac584435f801e0d7c6198c90a23b16dc310964d2239468653991a116394fa69c5930129e54f9662893d998fe052c5ed53d79caa3fe48118fc524923aca9e9cf13249238529e5c09b22cd49fe59b808d13f1380693f826704d6380293fce0304d23b2a51eca3d15222b7a92acab9172a39d453151ed865206227b9c2011ee5431e2e890b5843245e27b5cf6b1e42032c6d74f6b819e03246e54d5f876a3daa6a4c00f07460e5c6af4cb7973227d45828e8114c12d062da936522352cd64c58d3a8927003c0168011185600cc08e80ed23d9051659a90b5166a124c92a85b70c4218fc1988303028a13a45f04b35a4aa125424984c9067213f466c85b70c4214cc29b90c7065207bc1818d37196e593413388348a1f0aec55b4493892642d426485010926143c92a84930a6e14d45f095d08927132c264925528ae12542498b0516922ddc2988b8d001e0d5c59a84fd12ce4a0c9398135189e0c64a69449386320ce492a800f005a132424a826509fa336467b8201168235e424b8493002230ac9c38d5b023a35225a0cb4124fe141cace89ed155a18a41f753c1a2f6517a9dbcd3d0c494ec601c803f08554eb610c88ac89bb197c26e865ca753193c31891ff22e54c6e5838a63289a2ae293fcb05275a2c6a92ac31326364f2c32484c90c7e125418284b306324edc31493a924aa4ec493c87ad0cf21e8c849914d24fe571c314949d2a322ab29dbc94313a64edc57352558c5249e43d187ad229a424c33c93a924aa4ec658293a5a93a2ada92ad27f293a571c4d48aad0ba20864a7d93a524a949fe9d8927f0a3645ccaad53a98c5224a447383ef12294c6e9e584c9092a0c145aa93c124f21e8c460831312fa0c1458d931b0632281c10c93a8a7970c4c24a864917324f2c5d78b19060a0c64502954915914f2e5d785e32ab54f062648501092a0c145d78b55167a25f431485cf0cb61e8c8a690b51712538c1898b1aa77b18d4ade895ca76f17448ce87a314562a5a9d8cae7160a49e43d686790a422c2c9d6c50715f54ea63b98acaa63704d498d8b88a74b0ae4af3527fa4fe2c2c28f527f95f62c14283939724fe1d5c2ff85fb243549fe93f9396a7432bec18f8aaca72f141c28f539596320c7c5645393a7c6061295ec3c925794e462dc94f2a71b17143f7535585ae0a528aac5c522a922162e294631055125619c8495110a4d54309861f0a6e14d426484fd2856559459c538b8b4e16e42004e6386860e5c1c04df79bee09a473148858c9222129b3d3e328a2063a9aec11b032d221619d88849a1b03b49c44885892a132428084fd0c7e53ec32a935d066242cc07f82c30a1e2f8485983cd099218fc0a08d0d217222140b893669a1b34342155383853627029b7ca130a0e287a9aec63f092a132427e845b26aa50acab294fb0a020fb40a083d128cd4d5624a84c9259f42cc27e4f059b563c1478e4003819a000a684c5df1a114b1ead890b2a3bb04ec96744ed810a)) (q (ReplayFast.packedGroup 6 0xd8c4b4896b1296255ca91893e86e7175c46795b301e20524893807b299e101493183b301ce4e520cccf5d06c625ac4a5892312ae066449991a30d7244bc379902b12ce1eecafd93c686c73d740a880f129f237ca0d5c07b20050466048807d296a118c1b187db058655cc9d592cd05a601a403081a9039206ac20d811928a20dcc1e68407226213bc41d8a3f26da104c0c68333244233f474b900d1f5e4924720441ba98a412c8238de11d2e120c534894a86c7024423180af85860712055c7db2095024603e80af012202ac14ac329162502ae05593e3240625ac491817f017a2bcc57e40ab8fb602aa048c0af00fa2b14048817f2ae2262c57e4091a69202bc03e809101573b9c8238f3b1c82048c06180ab0339024628980af030a0cac18d850300fa0244901813706162bb45848a7d14522bdc581814d18fe39cca1f8f2f160a103c210841b05b246947898dcd144104de3a28b9c8123474c4b5894b1246255c47c86330dae2c0c3da8137225a28f4a1491a32472429c499809125c60b14161809b06c502be0bc8bed026601f40ba817b015e220c6178e9720660a5416b900c985f359c1938c2f061a279c4ed89f9134630344c64d6792d6252c4ab890f064e303447c40af82f61f6c8238f3b1c8240cc09180c3033a1ad48d4898b04c602ba3edc7db1aab3554186830b136d35564fb8307160d2fb60bc93f917d930be5bc8b65173a2ae45318c0d86462c0a5f6c07d02f629444c5905f1e8639240618123033a1ad48d4817b0a265024a418de49773189c89a4295a08e3cec0918f3b1d2e3904061829503392e564fc89a3063e26da57ec4170306108c82c8eeb20be3a7c82a848510292bce19088f895d30c2c9c6474596f22d945838ab9026a1d1251ec9691296248c487896712ae258c228863305761e24294862723fd23d61959596917b0adc19f483b92d225ac470892312ce3a1c48747db92d2516c470478d93ee0864370cb07173a2e6455c85df0f311aee5808a5f289a2aca2a6c96b121e4da447c8e7512c911ae5ce843197322e5492a8573171d079607381e48807047c201416184aa03840b094948807049473343f7805a00ac78142859c523c7c7098f2d1ce2406c78842278242046c746407da69201f20f5c21121564b1415b408f9ca6395a03ec08f00fa07ac199818883d701f404781eb030a105c213841f050a0fdc901807d011e07ac0c28427083e105c14283f701b2565c113840300ca36dc15b923d26a90fde8d293e2850b31fc127c54d1acd089e04781eb030a105ca259401044e2c4c6aa843711e9089e6f690211dee3d5475880c9049d07ae199807c83cb2ee48d28161a44a0fa203ec08f00fa062403e941d011e05848f291ed0656079499a945f27e10796a1488871df63d7483f8ebb2056033c0768227032e3f2435a86bb25b61a7c7c69389096e4b9a03ec33f011e060c195807d28324abc71382852852079496d8f7303d63b147aa8f591c2a3c1c959802b235242f4a4b41eb829a3be428e8ef683cb079473993d31e5d0796947814d0f1901f60c1808f081e01f490181e480fb10542078183011e1b841f881eb00fa07920f5cec51eb239cca1f8f511e9603b445e843108d501f61fb83f101c24c741f4807d244a091c0f5478d9dbe398476a92491d990796a1481e51d8a3d647978e151e4250fc7a88201018a4acc3ed8caf0d2d1b8620a840b01c252549f79509181a095416945f7a63a31fa2a6c51d1ae10a16a1493211d8a3d547ac8e731e5e38541d2820124924acc789869725b652440158f0683cb35a40cb86b523521a7c0f28c832566002477c8ef327b639820f5c2d30c460bb4a3341e59c0a395c6fe8e4f01da4f6a047d34902c203c40f2941d281607ac142808f104a3ddc2a681511eba4fc4af2818d07921064186814921a227ca2a6c8871d763d7483f8d7b2056032416b8e8b224608140fb8485210a3f2483983bb0c8609fc617408f811e5072142c16103ca502c0f5941d1486023e7bb80f1066605dc8f2823706520524037808f02a23d747ac8e7327e2120c1858aeb15e9023e7b588871eda023c7ae902b0dc258d20f5c0f100f6534caf4814883cb03c4099816102f605e4a4181e52832512c14283c925d63ab4203907b09c6100c1a390cd07564fcca558473027e542419f81eb10764b0c13c88ad2c920c1c18685df15fa2d44579428582c2520c078817903ca05eca25941902660cfca1481eb24d60a14574851d1ca636bc7398f2f28120b5c34b86f305c50a16ab893f904f210dc51e854c84f352641858a83145e0c8c58d41eba852444463f8f551b5e4aec7ac8e15217a3cbc1d2802917da409c102828483cb0584a4180f102f205ec2818435081e102c20a8d1914860cfca1483db088a0a64a60801f003a01bc09f808301220694a61810700ce531c6db8263294e07ac2a9863d242e48441b994890ae2263c0f2900d1c82411c79d903d1b1209e47bc41e583ca17dc3c686790a3e148c0ca81511b2237a46dc8dd704f30e6c0fe8278a98f475c99f81d106e5530e2228447272b04149ca409181224aeaa60c0f1029252ac8688107064e36da048d0c1032e1adc8cf8c8301223642521c33f10ee290c966548382f603c403d81490ade44fca4194c129560d8c91494c2a9834fe4a625483882a534c8689482a957) (q (ReplayFast.packedGroup 6 0x4d9427b416180622ef2002c335000903064b38b6317362e64582874f16ed02ee16c8fba800b0cf400283b928d20f246ee80bb018205840af813b027e1534164803f06760fa632293452286462a164c3b928d20f240998ddd23ce10cc2ed833b268a459c44b88b916a2227a0b0c65702624ce488e8161031e4c2c08b86170c7a008c1818ad928f10586af78ac507720394a348ddd0172104c9f1916705920c0c23b87030b560122060c00507720394a3483c9017637748f3813102c2057c46783e901811b8672590191fce3a847dd8661818a406a060c3b928d20f242a68ddd23ce0574099833b0c9219148f080c10822262c2d190351a7a1f6c2eb94f28b47262c9f6888703322d6410d86e10c4e302a060c3c928f219842198d1926f6433c07f81ed029201ec82e87db0182159481a900f1c86413c74c8de3207e047499e456586c6066414d89f2818334647418fdf1b863e747e58e251faa0e7401480c123bd0fa615f908f2c36078ca1b422584d609bc7cc4161800a0ee409880e501764ce403681f128d20f246ee833b0c8a05840c782250a9a0fa49858d231a7a337c60487db04d608c48d9454d8b5a2a6421943e9a3ce4fb4443864923c22d641b185c3033217841f4846b8c8a4c2a1f4c21b23620c2c66487ef188a13645bd4225857e423c0f1883282c3001432281310c92039419d83b901764ce40369469079237748f38165017a104c20c950b07d22cd40b0898b1a7905868f08161131615341128de71dd90fa6a8593ed110e4784112830b08d505860b083e92b56084a002c649000915565828b77215a29821a7cb071612269457b4005867602ec9d8800505fa4d1457286451626057c09f842b004e0d3c8c5400586760012221d38d16f1001622180bb067a15540af815d0009155619e93b1034604c42b284cf2b2a01b46178ee9264e15522b2c645067a4ec40d18131117e56e45bf80bd1736259c5cc8b0516921ec4530444381764ec40d1833d0c8a110c0af95b9117e15949a791e72a7e168c82e87da8acb10ac1d78ae5119e510c56c8565085e16a49c845a382be55cc84a934f23ce11d44c585a30bd254fc2a590371fa640bc82e8cf30bde32da221c645067a02ec9d88ae5034604c45f684cf00da07c46178443031e4284985444382ca02f44c590371fa640bc8038e91074e17bc0698033023a22bc2214bed8c8a0cf405d93b115ca068c09888bf2b7202f46818ca713164fb444384fd06161d145f64d0395fa262c81b8fd30bde40ba002c0051a061f6c1188a511316392c82d90671fce3d5c75080c704060e9c4578b63156e042c89b4d03a06a403c9938e9905ae2ada5bfcb7f194e13f49b04ca78caa4b72617c7db0396095c974847726921c0c8e29401031d226e0a0813d08c611d4793455596ee259c09a8b04817719240b1833b0aaa0ee46ee80e5081e51a4589841502da05a419e91e10c8a542c05d889b196611dc2a6846b0616299c514489baa160892327c64f1fa508964c58ca71a0a340c0d340bb851a226c05d8293007a16ec2db8225228643648b34c0588aa11dc9304883a27e45da2aac1631626144c324833d03460cec0b1816d02d2140c61785551bba22fc27e83af180a2fd43ed9223064a262c7cb88832a223f922aac5550fb6283c579898b08ee2fb43a2830b160a2ee653e8bb916012cc631388708aab133c0988b3100da301427f847523c2262c2aa4cf3acaa2e5a2aacfd30aaa40dc81782070bde40b45c64ca7931644242aa4c2f8c920cf419d816302da05a4ab88d810fb60ebc6ee84771809155677190071d2240dc2aa8fa8980b41348198ee7201a329c74b4bed94863baa5bac62716e92cc644f88b5112e22c445c8b038cfa1e2257ecb9b16c62e645a48ab72c0a2c12579d1d3147a25aa534c5c5252d290e5bd8135161126965509152913755c42f692250525220e5338a609007003c1a990968f3b46447d382568e8f188430f889a8d33080410190108c9f40b47ba8d2f1bb513ce1db8a6a883726947fb42ad806a00c471140ab90061a64959409185ae33ca03ec07d0a621864310861f0c26003c132889b0c9e024468e8c7d1ade092409183a1015644740ce87db0d6e1ae4118919f0e824eac2618c2b055a120c65d8a3c855b09243a9935f180a2f640a88746815701f46b78c7d024609249be85191af2105c60280ab189e32ec8ac40ab80fa35bc63e85191af24df4007835302f64d7c9398a42812301f429b8535167245ba03ec09100fa02ac156841b09e60ca409f879d269216740c6888314d24b349148db7067d29a609f8329282604ec2b78a692132459c1b082fb08264592534c88702662cc4af489f3185e53f2441d229013d1e7603094030d2513ce44180aa88374d248f642ad8156024403e82ad22a24cd44b5890f03820c8c1949062855b02ac048807d209604cc44195e9185d04668a191688157024403e80ab023213cc9f690df110e0c2c15680bd0332411c773813516ae2dec24183211d2e05f481941198122412c03e80ab01224cd44a5896b0c66248c77d82eb20c60cac9a4890f11f23aec0c380a920560b643ce40ab80fa046405593ed21be221c18590471e76048c801806f00f6020472090c1237a0dce8d5819c86c726245cd419993ca2992055c09100fa02ac048904b0232024403e819906e6) (ReplayFast.packedGroup 6 0xd8c4b3896912d61e243da867710560a543ed4647800a0d8c0608ac50a0625ac4a589670bbe144c4ab95cf052724cc8588af2800b0a4c5b3836309662e740028b4d0c52113433189f9061a191c945466389662d342268b9d0c522e6c5628b090cc6191e3d4873708d111be28984fc84bf18ec15d8792800b0a4c1328b670182140c00289f90a26097c23788ae88db0a648838e2a84bf2e745bd8451113d00161b18ac508da0a4c5b383630182097c38191d706c611b400280c105262d9c12f8b9d16120c2c1328503166e480c2898b7b148647dc628862721122e443238a0e84bf133c2688b9d0a06226c0448b9d16120c2c2818b3704be2dec52186af234511b61b18293112e27e42368b9d16ce03042818833211a2dec228889f04ca22be322918a913f2dec5848a43242a57da44bc363158a0a4c5ce83630182225c4198b090616133c2688b671172140c8468a4316f64af4228844709be01b489781cd0f5a472c5c8489785262e7426784d116ce0d8c0608503112e226e584830b1172423404e8a4316f601b422881cd09be2e4489787ad2395225e06088338a2613fa3d7cc7d25a2313a35fcb5f168e2c04b028ab2860718cc3188b6084bf50542de85a922de115484686550c8a30148448fa7273e097a149c29306c60a52149c303052613f406088bf14020d8c28180050f5e1afc381812f28ea143420346bf9aaa1afc1f493ab11e91ebe27e87af0792175c45f8a010e0651d41fe47af89fa280400287ae8457262c11547af825e041c18c801b0142480a287c50f25811e2e2aa878b0bf618cc6848aed064229323c5c5550dfe17148a98b75265d0a4e1b1829505251bfe2ef928885270304281830305260c6c19581370dfe2c1457b8aed14fa177c3198789226a443c8a9862715aa1f6c8588b008dff0c2c1f4429381820c0c26784d106c6140c002954d0dfe0a4c2aa83e915ee2bb45818b0687d315541f4813516f24e3452a4293aa9a134447a85ed0e9e02f414986450b7616dc98546ff8fb6452423546d78402360a1b1c3631296259c36b814312ae25ac2ef96088daf0d8c4b5894b0c6603040bd81330a06001436b893f12d6177c4b485c50c524cbc3ed846b0556176a36bc363129603040bc817b0266140c00284d1099e248c3f2896b12d21e243da86fd0cee2f744709149063211ac52890a48cc70c2c2e2866286c70d8c92043e98aaa0c541f4436386060304099836316c62e6c5cc8b770f1644bc36b830b061a2c149fc89f48daf1eec3d68b9917362d8c31980c10a061994349c58d0cbd0d8e06083030266140c1b1869316ce2c245ce8b7b08a2137c89787ad27f227e4186882a8d270304281813306060fa42ef84d1099e1b5c34986330266199437f878d96a22de237fc30d0eba227c8a489e68d27030428183030d251b5e0608503060600140bd846b0d2704cc1f481330629168e189856e8acb0db485b436386c62d9c5ce8b7b0616114426f912f11f50fa62ef83e888d70c1419f43638bbe0d8c1f4cb5716ca17143a443638bbe2d4418a830b16f10c5631985df16a219945348b788607144c06042f38dae42a484842f1a2f61ebc41542c98c3e184c16440f98c1e42a417940c181f20ccc32480c0845720ac3d1909304562d9c5848abb0dfe2d32115d10d0d5a18cc54e40c181f20ca4195831b000a08ac18a8a01117e0bc4097810728ea03d432292ad009e0c0c060888716fd0c5611580f906520cac18d80052b2a474c1788477060625ac41d8887141e28f2181c137266a4fb40cc83630616086c2f085c521da290c77342f1866203e2115c13301f20ca419580050c8a0cc42ed92d927f604bc07881072ae611bc0a4808300f64884115904b0fb61e742d3825c8457168c9918564835f4c6c5ce40fd8cbe1e8c84988c105e22c2458286ad14f903e632480f881f740940c540f9825e03e41dc80fd25e6039c00294cb19f6134c875820d23ce03ec0d781892bca063409d841322ce08ac16381b2835f0014a65911d0cae11aa07dd3490312579480140f981fa00140d780f9025616749148db681f306bc32b8005062a062408b80fb01f20c0c97285b30b7a20cc2144315800a532c0d780fd22da04ec09f859d0d260fa445f84d3286e0adc1da831524624d1431191dd227e0d421f4cae506720fa20d7c12f000a06bc07e8005299645b42ce869313164b34267914921d601b43ed81f1041a0ce48178f351f523a447ba9037200e0e9c06880350056466a3a7c4d1099e47aa05dd01901763a8207ec649000a03f403080b50d26500c0c540fd800a03f40d7d349031103f6002833f0c8a06bc9ef878d22da57942ce80fd09fa0c4c4c58d370e9d03f6002916d2bca4784189813302924fac4c585a301fa34ec9db478da3ce22fca3a45db92d623e4487944d124506be00286450bb613440d7889703122b94a9d930b0cae262c3c6455592ce2d8c5cd83630aa9225e0d780050c8a0cfc572953b22da579444b86572111225e4c5814901fe1e366988d3d198e35042f78362859718cc8a941af8bb6134400294cb099e01b4322833f0caa4cdc22a82c90c4a1e3409e8141212a0b2c10981af1136452c0f7478da99611541648655261606222edd2410bb51d3e4c581491a7203fa2edc005275606222a6c78d10561e8c46082f105ea08645ca42c98c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x487c913918a847f196c3d1914d026a138426f859f0c1a45e207cc5e929ad0016002823f12ae03e44b5894b064e0a5447c81332a8108fe8e480f9800a20ec00280f912ae221c4b4896b1296259c2ef95232b9e0a4c49f40f9800a03e4491927b000a259c4b5894b0c660c8430787b50cee5654002896926e624fa115c32b14a103e600281332ae2176a059c32101f1001605980050529022e18d8b12800b02cc0028b67069208ac09f813b026647245bd8451173a27e418685d107b622e45cd882b0f561e8c1e4846d0daa1b6c3b1914d1012137c2cf85970a0608fc2fa85f3011610d41d3843f0ae2453c39890b914ca46a467994090bd209d40ea94d6869300140598b6706922dec27f95e906522e744fc830d24fe2cdc5cd85c70cbe1eac3d1846d0e561b548a6823f29e20f8c8d18217067210d4281953b14c90d260a19592862b115c92143038a260af2165c13305290016059822b000a2d8c5b289db061a20ac3d1909305960c9c52642cba2822a72002c633045602cc17480051732249c4fa85d1061a47245bb8451243657f2002c0b3064e02cc11585df2392001414a81330f1a0c345a889e6800b00141948b1302660c54189850b13ca2aa4191903109064d2474842bd82865862115d5e90165051e3098746826f55ec3b940fd8a66260cae1886f0a260e341f440b3800a02cc07e8b9d16120c2c0a38b9706562e6c5ce8a65026e2e4455d8a65238e09cc380874b1c55051e1958b9d16120c2c53281370d5e2e4209bd1cb0f4623041b140fd81660c6c07e8b0515da219c58385df0b8a18cc88587b90f6a1d8c33b882b21ee48b41828d550c522c0452b923915c6087c11183be81fb02cc18d800501fa2d9445a8b990c6644343dc8765026e0c146aa832b057a06bc3a281330c7a1abc165864b171e44ac2b895950b860b4c5a581b50a8104de059831b01fa2e645b28633221a1ed437e832b14c6471c55c40fd861602cc1958136816702cc0a38b09173a2e6c2e2830b15760aec2898a4301fa1534ab8898a828f02cc2818349028e2c1457680e90f121ee43da876b0cee29f41158d5506062c04a928a0f14520d3e2b88e74860752bcab88a28845720ac583414786920c0c0598503028e2e6498b830b0bc6454c2898b76828f0d240598147060608aa1a4c0b30a0600141658b0515da2c1c3c487b50cee1abca8f42cb800a0b2c5cc8ab70616527431386af17190b2e0a394410457140c2ef86650f6a19dc185882a828f2ae418f85130e8902ce059814704562c241858b9c845735541159571057b10c4a769254845755c418580e914fa262c5148e7529da08aa0a3c14716ca2e745cc8b07157218ec2ef82bb2a924b044fb957114c5051e0598147057a2d9c5848b9b15762e5c31d82bb0a560d245a695710596290c2a643498c9a18a422692512a610af60598147057a2c1455b9317293a178c3139549171a54944fa42bd8166051c2ef83490ae20af4314834f098a2b8a1a7c0b3028e0af430085df095e55c41658442869302cc00281470bbe28fc235834915c603a41a78629057a15cc580886f06d256a21a4c5df095e0af4a4e8349156a21bcad4857306d21afa257c629095e2a54a929549139d11ae2ef814708d61316165834fa7da0d3a235c5df028e55c416583490c02110e22181350a99110e554954913cd0d262ef85c5288252749978a9d0a162aa2165c0bd23ce56544379095027a21dc1d694690989051e4c5813716ce2c245cd8a6515762e5c31d82bb04361784acf81d904e61c04715876b06321ba481a4137a88204dc582850f14c104de37f9441131629a488540b3826e17ac31e8dfb000a051c6aa82ab043a49d4235828f0166192c0d081e30691051e00286af028e2e6c5cc8b05156e2e34313949c828f001435781370596110c5b28b9d160e2ae45a58b8f063e051a221c0050d5e12bc2218b6716122d3455d8b91089a18ec15d8c568887110c576949d153912be3148627168d110e2ef94410b8a18f46fd95f9057a4cbc3d585710a161d8c9088a3f297e0e341f493ed293a2aa21f4cb3928890b2e00286af026e18f4325857108860b2c1f48b6688872e745838ab90bbe5524ac143e9800a18f432585850b0615c435781371bf614cc32682cb16122aec5c882bb0c7614a431391cb0f521e4c2288b7b0f2a041416684ae8597171415e862716022acc51595fc857b177c2e295f90f561d8c1be85f1053210d4a9d413787d2262c31e8533000a1abc09b864b0ae208ac5ce8b990e8a2e3c0d794410caa170c09991132b2a0a64987846a84570c2c5828bb9161104de09b8afd04562e745838a6315721bfc6544199809e13c209bc0050d5e110c099898b0c7a192c2b895950aaa066415e813714864bb43c582cb27d9110e4c581af08862c245cd8b911576171431382bb22f2086c5324443a8821bfc35d85cb0cc50fa65b18b6516ce2bb45748a4c85970fa43f790de857b15540cc85e1057a2c245838af727da0b2a0ccca6314ca06643c542bd857a290c09a8442857b086c2f08231106622dc5ce8b9116f617143138cc92b5e445c8bc83c5078e0af2419c3212b591abe31e8990857b07ec15e46638c4e484a323c185082e06221b1d1c715750306195859c800b0014060896906c624fc4a5896b2a46144c4ab43638182140c002894b0c8e) (ReplayFast.packedGroup 6 0x122043c5b7023e1e5c0b681630b6a09c404385370a6a4dac01346a5823e1e5c0b685330a6a12b6a128c3884e31e5c08f816d0c4204b406e833b05a6083c9ff87331871047e2d685330a6e14d413884ad023e03c43a9879717f21ccc1dd868b00ba019c0f8820f041633f401392cd16d24e74232847f270a05cc27b8bd518f2325c6008d3319aa002e11a800a89ef003c01683a117da4a1a08fc4ad04e2184c30f85b70c4213dc5ae87af09fe013c40184650f2e1ccc0f8820b023e47442ac411f801e0e84309861f0a6614d4255801117ca5094623811e895b09c42d685b5095a1d4c9b1935e895b09c430c8797095a1ccc1f3820f0927051c9d58492895b2fc430985ad0b6a187c29985350956509421442718c4209c42358797095a1a949268803172b1ccc5bfc20f05a51a9607886210c3214c429b814716ea041c16980692be230849d944ad8f2e09c4235800f0a6214cc168817b02ea00445cb8c1b0d4a1a2c9ad840f287a12b496683db08ca30cc6388ced179e32446118ccd16fe34b2352c79704e211ac078800f06a616d430c85a5080249340a3935b020d047e007802d250e048c08f446b8c324d7caed8b75028e13a49fc81aa84e311ac138803b01de46e2256cbdd17d509c63cb846b116a0b4419c8331052a0c6413886470f5e2d7400783530b6a169420084ff0a2200145ca8c692c8222b2235c7970c3211ac0a393ab18fa124c1688cba8927004400785330a6a35bc6278c9b19ee30ac1d081fd25ce03b4352849327b611fca128d5a88d71e5c1f3800f0c3e188429885330a6e58949ad846b05a62dac10793ff067e06040c184ad000a344463c8c71186a31cc6078be3090a414a235c33106324f8c0c2851526910fd68ca846b23590f9e1fa83e6980b32ec63e4bf7801e0d4c2da85a523992fb6092812318c12fae6448cbe823f047c6074be5806a00cc6094bdd83f607d464348b5a76a22d45dd814f18692f4e22384451185285650a8a1a96eb005402d8106883f107c05c8b74977b0c8c41b4bb982ea1eba5cbcb9718c204746074b978236048460b4b958a3a4f0c0a58bd29723335c1008cf4971f512c135808e87ef00b40158f8307ee14747c24b8d806a00c47048e1d0a3a387a5c2c03700663a9c736851d1d512dfe11a8bea91f70e9447d4b7b829637025bcc47b07da14025b2c12116c9002e061826b00152dde1cf90e289cf139c3484b75884645da5b3c6171dfd13862708ed0938f271c6e74b65823a04947384b639e520b647854b5196a23f6a5b0c3970742355a5afc403044e5174796489f913e3b0c0a8814d1b412d7663c8c4d02962f525abc5bb04b92d468be9042968300c494f488d998e2fdc6748cad0cc2307a42cc88d14711e2e42c878a966f0e9444d4afd8c7e2bf257bcaf71d123a4416c8fa8966b4e0c5194b17a57e3172581ce9d1c8e40547db86611fc52b1e563902a9603362c6de8d950cc23742531ca6318bd2bf64dc923f09552bb606f8aec95ef3a2416b82d51cf12bce016802b1f0d2bb604a94e095d3158cb1e4ac79cb6400475d86611f912ad67d28e7f1d1d18de31b8ede9553403476f814f1bad2a76198920294d32d04ae192c6938f29a44e38da694d305340a88d9e938f053c7604047a09e3dec81d8047138d21661338858912f401c44b8fd294cb3ea47e982691c751e4e0fd820103ea3d8a398d0410f261cc2531cc1117ca318c3308c5a94ab14540c34a4d807e0d1c59c4a499fda14747f542e5823a0b9251ec3a907463d2217fd33914720bfc1c5947893cf009c22f8b168c6f39847028ed50cc23b32253c637094d0b9616b82e493cb3d0c0a58de493b737bc0a58f5893af38547898e731e5e198479049278a2e3c7a47cc92711f241dc1d1906a934b08d40dd499193223d4c1d08f4693230e941cf8f48924f0e94493443f950610fc56544038246100a44fcf39113e3b9247ac3a511e909f620984b0838f0d1c13e939f039a071c9008d6a9297382c2f78e16924f0e7c1d3906e91f70e6c1d0906891f30e841d4906c91ef22bc7ec48f5874240e245cc4cd099601b22c1c583158d22de8998e66916b4ed46334833a0123a4c7eb88331c7922be8058e951c7e19847d6489f8296377a44dc1231989225e71d8e910cc23ea242cc26b1c3112b631f864926b242ac256483b843e117a419c6611f55203e7d7903304de3902404c037006238ca3c9c5190a2e3cda3c6d3452b651e2e7c88e24812b037c04a92fe8f1304a4985475b875a51a23a5c63515451d1e90d8b5c8e8b1424407886c8e63411428e8f3c8dff0c2c1e146e986424f04acf46bf8536221229ec53d0af5066e228850503351aee43b80fa8bc7178c22888588d2729244eb46638a26479a32dd22d0089183e8f088f724c9178e34991528bb709a48d945c783aa03e215ec329057916167208e97201a3f6c3308fae8aab02e4a27454d888e0274acc454182664dda287ca5d170a076455844f19e423b540a58dca89c33afc0a681511b39137e2f5950a898b15c41f244af8a564ea2236c32b01f511ae8cb91a0871317a41c485832a15078e0f1858529ad10fe190843e888702a4084818e887f0c7c50d43e3863e18d41f1443183a21d6a1f1c2bb077f0c2c1a443698616171488687ef06c71ed433b87c4869328aca4d95fc8527120c2408eaa84eb)) (q (ReplayFast.packedGroup 6 0xee42db85310b4a14dc9ef8c5300c64f121b8cc7d237633da1abc0030c920d54164c08705910d563e5800284b7096c29985350006051456c8087001e00b463e8d5b049200dc1cb864919ee35f4102812122b90b269cc800f0a62250c4b78357126d096e0018145000604bc23b81070036280445f94390f961f8440141fb99de32fc2f78cfe81ef03ac08b400380061e5c043800f06a616d430c85a501ee051c9668b7500ce4d7c3998401101103de3cb80030ea603c416480870a6214cc07b87330d160f9c02e806703e2082ca1e87af223e4b349ce83db00de11940fd8a9908fe13dc63c8c83180107ee0078c3306ea001c67640f780061d4c07887970ae20b24043800f06a616d429885a508d610046c2924d0a0235cc2328525126607ec1aa40038f2e000c07b8733041e186424940f7800618640a38087001e0d4c4524003800603dc3108197972a1e5a07bc62100061e5c04385310a6e096c61083b1082e15641b886a5001e03dc118819718f231cc61a8c71274e01cc1a1868d100e1c3c25a9416832f08c435282490dce467c35b82c9032d156612d80030fd1105e20b825a8a4b258cad78968882f1e5c14c8571010e14c4299896312ca259c2e185dd0be657744b4425b8b6e188400187970a62169429b825b04ba0dc212dc0030c421e5c298853704b60dc6af882d284b7096c001842905921e5c04385b70b4a096410784170ab20dc4630820118b90dc69e1837102060a94a03852486e3083c29985370a6a4eac5ba85011496026c04e80ed004e065c08086b5213642ac34f83708ab307dc0fa8cbe882f08c421480f705921e5c043800f005a105c6308c5d05ce360c37a826322b6589c01a8c58882f03dc007802d27ea292c2ac812700f2025c855811f22b9096e00180870a6214cc4b18965067e25a418d92a504c9000e3cb85710592021c00785b70a621694299830505a2000c21a87330d160f9c02e81f1287a1ebc12d83db0d1e1e0423281031866476420b84131aba355c28c8c708f03187c237c46f009d1a3e4b488e112ca259c2e8929b0bba4cb2001c339000507ee0fe938e80070b441648087001e0d4c2da85a5085207ec45a84010a02119408183550d4a000c6398c9519de3124668868f0f010d5604387e30fca0d54037911e916b0c6416881fb085203dc1648087001e00b49f188b50a4a00c48ad86f515ca03dc007802d0062457245ac2d103f610a407b82c9010e003c01687e322b61bd445a8ae585ce318245ac7e301ee22d2525cc250a3a30a245ac00f005a292a235d35f08d635cc3f248a5a50620269bf86128f5f092462e80cb17751b9e00793af274e3122352d3c91775184e00785312a5224fa292cbe317fe14746004429849231cc0698c5c86eb2d84007437199624f6c65a435581ee021c007802d0cfe463c8cf8d6128362f520fdcbeb191207ec64542c997da2f2c63c411f806e00c45fe40f7801e0e7c1d08d60810f003c1a985ad0b6a18842d285330a6a021c25980f7032204c408f82c9086a0ee407282d3067a0cd4132946906aa1014a4084c902062b6400282a5045210cc418850306bf14943ab909328c50b2608f80f7010e188429885370c920cf416982c9232254b40e9805d223a0cd4ab3826506aa34749cc82791a6d0d569fd83548593021c310811f05a603dc0078353059209941aa928325263fbc9cf81cb099e4f821aac191096616b430f85b70a6611dc96788bf009e001455093810a06345c138c52110624caa08fc33b01ef021c00783530c2616d430f86210c32169429b811f077209c407b88b527f610143248bb705a61e74a478063009103de138811f010e0d54602935f01ee2fa492040f784e2021c08f8355180a1d4c07092cb07b603dc00895db04624d7c01e812f0772003c31085330a6a2b6426984650c922e5c1698d4906e251f46198c150dc62ff4658833719990d5623b86e684e3021c097811f077205142698103022e003c2998535010e051456c812f023e0ee4269847704e2356c1cb82d106a616d42d2840508ca00b40089387172e19245db8d7d06ea0d5433f8713178d0d5600783530e1509c60438649025e047c1dc814509a611dc299853515b20b4408182a5000a11946a480e118a60ce41ed83192c8e07c46be8cd906aa09c40c98c7c86ab06540628be284e3003c1af80071011047e0438271099205149208c05010e09c40a284c9248222d409784cb023e003c1a986210b4a14dc169948100c6523c04e850084e309c42998535010e2b642148ae5001e0d4c2da85a50802021c08f8d6d005a0b443e587af177249043a9817b00224e1c5cb846506aa22943408d5b0dee30cc173938e8853021c08f86210a6214dc1648b5d05a62dac6028429178614cc29a8ad9001e0d4c6b6802d0b4a14dc23b93b9117e00449c38b97291e1a0411886a48593003c1a980f127f60b225aec08706324f8c7b74ae5916a1d4c7b746a5a26e1bdc9dd82e7187910a66618c3b029a3172164d283277d09c65728086823f1924043c621023e021c3cb873306762dfa043c6130c96021c00783530c2616d430f86190b4a09c4200936b059213fc0a393ab095600142808d6f1af2145c6b24271823e021c09685ad0b6a188406e833b05a64ffc2144087823e003c1a985a50f2e09c404381030a2a1a9407283bb08de) (ReplayFast.packedGroup 6 0x168e4118ae310b204fc002888b0b461b9a42cc823052a2b8a411cb49152a2d342ef8b4b2bf639dc3da89cf0cee208ca928b47293e472a411cb4d16922a545a5831f0c6a0da449f481d8c7e156240dc30b0cf9204622d83d9223520260999592877f2cbc4048931165a2ca427f881110362b44185881d1046271418c83bf2095208e1858bab043257dc17a912f2bbd2076594881d1655206e27f8b2912622cac596829506520c4c1608327245228dc4e2830d1036412c40ec507165d206e0bc95f3101d20464988133026a0a5456843bf89fe22041df8ad10cae0a5418982c102c60b4c03e86450b6d0efe1df8b2e901347241df8ad08e8f141c3a343bf951618d418f82bb165a0efc4984807a2e64c5a401c63f0a49070648181c111e223b4399913511fd1f5647f890311de23c448090f70f46424cafd88ec85c70474a2382e28f971f2c3ea814f1da6397c70186611d951fa601e87e915ee208a3f4c78b112d1f8e428887911a61ebc3f0c2bb044d1f566e28d951b1619846de47cb9ba2053c76d47af86160c1c40d4797a5b6207237dc6330df6142c22891008f2b0c24ab14789844650323c0c32706a91d7e4a1952312b91d4e39989031aa224b2399c355120a0c8447647238c52189c5a7470ba27e5734013436f8b0217541b746e9a1a629b235fc5e10d7d1b9e31f845f04b51a962ef95ba812b28448698a188007000c04a468f80062bb2345c0030f1109d600182748c4b000c7d346218006570a0f2c00303c9187e00194ac8c33000c9f44613800642222dfc00329c1095600182548b6f000c8c645b580063c3a2d6c0031021085600182148b4b000c5da41a78006069a2bfc00319c9156600194fa845b000c116453d800651ba29bc003260d11ce0018472881b000c20640ff800603fa143c003050d14d600192de8a67000c96e453180064d32292c003266513de001930e895b000c9774493800649c2235c0032625112600193108853000c3ca44178006436a1f4c0030b7d0f5e001862486eb1714ac74371863e245a1afc343070108fe185823e86af17142e7893686ab0c7c4f442fb8bf643da164c36503a50a963af94348523007c01283d70f4109c69a2885884cb177cae2882a84b7000c8c5425387a65432052cac501490926885913b0c6a244a120c25329bd07fe0ff853c844f179c37441fb8a260fa200cc01f003107e6091822683c717ac0f1419fa21e28b487e419784ae27420a3c12319cd047e0338bbe812f188c2244093805615fa00cc0190481021e7998c808083174439140118a2a12aa007c0e911ca0c244bb40038082000c043801100b2004c02f800f06a616dc2d2833b067a0dd402481b5213d010600880391ede0102043c041002200549818002808300449b587968023000c0498131008203941dc806d0966169404b84350322021c00783530b6a187c2999449067a01241328011040e559c418811f0992520208fc005110e0d7a008c00301260cf4324801106ae025e04983710081024e3108011032e0106001833d0126047c00885a50006021c2db86210c920104267833505f6025c12e8d1d2732422a04bc00f06a64a0c09885b50b6e169406e9187014e006c04b8258823f000c19e80110126000c09884b30322003c1a985b50c3e18842d2853304ca11dc9fd8501009e0b4c92384010a06520484d84cb2ace001455082708127024c3cb8d651ade003c1a992830c32051c00180870c26145c0cf8d7881271e5c008800f06a616d429885a50a6e58949ad80930802047c27e95e12be24ffc08193ca833f14cc29a816d0a2a12b208fc61f26ca4ab2049c4ff0a024d94aca4041801e0d4c94182c880230cec001c087001e00b431085310a6e000c12d811f0c92067c02f803b005e00f401f805b00222e5c0fc8d4905a62dacb22823101262edc1ed908700822f3a049c11f0c42096c1699645046214c429b8b6b010e000c324819f007a07e401f8d49005e00ec01c8093001e00b40088b9722b9067e08f862104b60b4cb228003025e083467d85310a6e2dac0fd8649010e067c96684cf2291067e00783531ada16d42d2840518fa35f467b8d6517b2313c090820507be1f540cf41fb8006047c12d81fa83f3092410281f91945092667f81f7197907ee23b812f0c4214c429b82d316d6083467d8bf6823f096c0018087001e0d4c2d685b70c4214cc29a835503f64a0c93983b901c20b4c09781b50c925204264810315b20a941ba806d040e0a4408f8b172ca223f208fc355001e0d4c0fd928324e60384001825b0c4204bc1dc82d3036a021c324837500da07c4a408103054a1324299853515b2047c6a4802d049245749a48b9686eb021c2d685b70a6214cc8ea87eb0ff61f343f887c90c4e1d843fa41fb800607ec1b8c477077204bc26993fb259d07ee00184770006096c32493b927f6021c30f85310a66013c9b8938703f625ec4ba896f12860cfc314837483f707ec1b88bc3040a33821bac5cb063644f41324371801e0d4c6b68429005a4eec8dd81fa86ab096c001862106ea0d521abc5b70b4a096400783530a62347466c8d7d19361c2c882435580061924299853506ae132456c8d4909a2133c1aa825b0c4210a41698103012e54b49cd8c43001e00b41b84097a322072c9cf806d012e447a1abc25b000618841ab837585a6))) (q (q (ReplayFast.packedGroup 6 0x1f7e00989e68fbb004c45145438026150a3a7c0130e9d09d6009827483f7004c0fd47d98026220a2b2c0130ac903f600980fc8233004c08c47cb80264f2a03ec01300f913d600984f48553004c15447c9802628e23d8c01322ed025e00980968b6b004c2da47af80263c9a3d2c013107d1e860098cfa801b004c00643d980260f62231c01308c51d2600995d08dff004c96346e5802655d232cc013294519460098b388c6f004c892460d802644aa302c01328cd17e60098b808b2f004c8ed458d8026498a2c2c01322bd15ae009929088bf004c864440b8026117a201c01323d50cb60099148854f004c8cc422f8026449a0f2c0132285070600987a0804f004c013406d802601b20a1d0e11fe9017e02f8f0916c5017e45b8e6880bb43847fc405b8c0a1834811405980b2418428e905a80b3146482b4043802611ec0818650807f0aec178403d89fe10a4280403b8b92167a01cc0130792433c10f95070f11005e79189271e39004e01c803f002e004c215402f890a27ea009c03d002600ec196802e8077004c19a8163162500be00993f900ba016415b832900260056189833e8027016c02f80130382016c18d80430a0607943f188368027004c19d802e8027016c02e805900860adc0e08013013e00f400a80390076144c0a487e90f9622b418387c910fd010e00b832b0085016e01c956f02860a9c18d851300b60014281822e854f050c199831b03820c6402d800500b2004c0f2830b10ea21fc42f884310c21fcc313885d10d642c40e8952a83cb140c0f2887504ca21fa0f2c1c10a0607942e28265107a20ec42b41e591a2212c3f08834828700bc0e0831900b6001401e803903220cd419e87e502860c2c43a887f10be20a4430874514ce189c42d955510d5050e289805b000a140c428822f177a234a02fc1c10f5e2014186887880b7005c01c803f269500be02d8059007200ec02e805f030a532c28988c2802f070402d805900ba017c32c802f002e23444588875119a0c2c0f288c3114e050c28381350fda16348a941e5838200fc437866303ca20d200bc02f054e234c2ef88790cb20f2400b803f0072100c8479339026617e2201c1c10a2a144c44e898711550a9e0e0802f0cb210d401f803b080615ac43f8867291a217c1538db510c20c3442e8627100a42c4435440383820c2c153c02f0b8a070400b8015002620ac3d686b3028604cc0a48513299606440aa4143802e10d499c85030a2a553400281910f4900be1898059002e01740179229064e22f2017c03f0072487c63a8b12802f10d402d805900ba017c00b86590fbe05ec1e4803f2b4a04cc18d81430cc61f740e0802f11a221d441a88cd03cb1ec4447402f8382001401788d310fe20f444a85c50c524702017c1c1005e222444986ff10b900be0e08db510be20b43d8889c802f0cd40e0803d007200ec00b8319030e19641e48415005e480c2fb81e513ae18dc0a68584805f0c6c194801700b600540e08319020e00e401d81870a06017c2898515000a08bc3ec803d082a00fc02e86592162494c118802f00264c24333889f0666100c7c789c704ae33f427081b50dae0b9c37a86e527a20a9c2e2883b28b221aa117c1c111a621e42cb88aa802f0cc400a81c100b2004c04f8329063600f400b8039007601749018667030e0cac205822f056e19642898515082a0fcc1f48bf30f5e298c431885f10fe05343a447e5807600e419e87e88b0b00f401c803b0b091f7e19488c28fbb14445f047d98382210c42b859710891f5e2ef92f48fa7142443688068f9b170cab447c990520c8c42147c3973e19923a4c633245d010e01f80390086521a0e0c7fb0ffa1fd42ef85c5038204cc3ec87c30fa6050c3a487de8f871f5c0e081330ffa1fd42ef80390f9a39dca2687c32ada1f223ecc7fd0a061f9428385090fbe2f843ee47d7838204cc51b87fc83830a543e687d31496140c3fe87f50bbe39dcafd87c30f721ed43b5867726e61f6453687f10a2655c43ef81c1033e52bc3eb90b10fd529b601f9217245a1faa525c0390076061c19a9338946f0ca419587d3038251343e64a2d8ba21fbc0e04a19a35e197a2f2c6390bc92806324927c93d332cc57b49d19a4e06224e7cfff0a3240124e2c5172001249e28d892692cb568c32e49038792240a49fd46707ad24ce7ee8fd90a323c6210fc5d7043e0fa20e1c01d28ce070a0f0d0d322720e441c481e11b4a044c8e7434386862292498c391242d240e2eb83e890770c2cad1919c8447175c1f4822310750bc610c830905e20bba480c6db2a0123fe20b87888ddb149c29246d392ee1b4c5c1444385760c7410d867b0dda09ec22182de8d7f0c3435f48fda0c63f24133900091e337946e582671b810bce15d863505e523be23d83f91fdd17ce10082050be523b603085be91cb0c4c3ff48bf8a920b3c3128473069522d60a28702914b4c14959488b859a0f5a08dc2d902364ada40ac4830a2e2052440c3bb14d50d3600f834d230d2006a00849327c5183628e90288c0b146c28c901e8b3f085c14d92568b2f04d440086070c0a183489794a10b3e165caa24705863e18d4303912f2942167c2cb87050da5216631a92689047051454041dba3521b1c0ed80ac8f2f426c0d490e72a151a3e759902305b23f12120c2090f2d000e34780030481) (ReplayFast.packedGroup 6 0x1a5c23f8741098504ae1a38d010f9254ec4c5411781c6343c7e88d150a2e0e94025852d2926120407bc71d0e7a130a071c03119820ecc0718c65232605740f88c4102ce05946808bef04d6031403a80ad0d2e1b0c36581dd194a081c4258c8c81c7038c68a812b176603dc08b80311982033c0718d150a56127468d83ed0c92231469286990ada088441f411781c63454a368d1a81c70ecc0de80e300522f1409380e100d9038e0d68d25075200c46608203037a045c63283b300960a94685840f1a4214649a4847f022601b407080db178a2fbc1ac874301c506b608b8c65006233045d9826f041232940d68d0b054e0a941d5c20119c50a9e5d9852b005608846468561117d0a9601b80cf009614b429586750e3a0e0423f9348835b0d1c20892f7035908260fa820884df00c4660811718ca033c0258bb300aa0e6c6858347081e104497b8d210a3206b4652826f03b906b6a1681ad08120fa20eec52f0a5607720dec0311982045c63280cf009614bc295806300ce07c40de8d2511023294104839b1a16103c6908519033a1ad436381dd83ba099c1348d0102fa2fba0dec1f10a5e14a41d48209194a081c6718c8d108a1dc436081bc8413033c025852f0a5608245f7817f02fa3484680851904ce0774137c6cd0339082601a852f0a5609a40ee86c70d9619d434b8001015904a603a866e822f0ecc8c980e502ba31040f8812900623304297852b02ce05946808bef018a09ac9e686970d961c840ee8ca509e6338c4228d2481ef14d408b40318062346c1f68e2e81c7012c261405388fe039c02581270bf201b46718d2503e2083464680531a2a0ea415288448063343c0718c6501a200c468a83a50a3a03dc23f804b275611948d340f781c6319468780311a2a1474002403181c631946718d0f176604ac1da80311a4a084491e858517de037c5e280f708d6045a07bc52d08fe126c6858f810d3a505a018c12b01a2012c297852d040a0e9c1048c8d041a01b469480df17de2f14018802925f201c441f80f70cdd0826102802b107e4d22071c52b0a52038c68a83b5054e08241068ca5191a059c0b28d0117de09bc9704053805614ac2948053107e173439240e381c604a46718d0f00960e941d590eb00da32940f88211041a00d46928c8d108a00ac3bb8057018e05945f743ab8a5a0edc1d58d251a1621143b7871d292605a4690484b8a5e14a40de48458a5614a410283a90af5210e1dc84d284130824153483f8936342c01b804b00a60e74a19483d81a2033c6878cc104121e82029c52d0a5611fc24d8d0b073a0e02025c04b18ca0484671404b8096057460c811d19c5012e02580530a5a31046718125023a345460c934902ca11fc24d8bef114a342a41bc1bd1919069604481a4906b20347de4603921e180c3ea896712d6177c41a892312d239dc47088372a4a258a41bc96712d620d449195fb0f6a19dc91689688c0720d4491896912ce17144b587ef0fb60c1419085df000a243c15d95fb0c6a513431f87b90f6a04cc3f287630cee255c61b85a306ca180a41ac005121e259c4b482a90b4618a44b5878122690aa631f845304b50876154821d0bae4ad412c809d039601b217dc7ab0f720bec87e482d8a2a0e442cd94bb03c104de496821923961e8c460882d12c204dc48c482d925a472c3d486270a521934228825f123120a64aa89510bbe247c414895311ba39dc485427185fa09c2414c90b105225342188a0f2a4a253c2b88e750fa920a6af48953123e242c313958a86cb48e40e88a5706ca204646a88078b761fa21e3cb3516350f161e283c70cdd1bb62f4803a8d4b247c376891c899b28043044363945e0d8c5118a33099a282c3f98a3086c70d8c512863f0d4a289c26484290fca0b0c0a0845e8d4b28cc5148363144a141c51885150d4a114c26487d5236a1f14b0180e88d4b28c45148a330a0e288c35284cd86c628942668a3286c728c43ea8a33145228bc1b1886c899b28c45118a0b0c6a18fc40384cd131656f451386550a65201e5188a23141618d431f898b2b7a289c22d8511275612aa257c4510a1612ba402c09b0b191ff63fd87890ad51fee2f4950680b7016c7968f2b0a2e3cc23b2c7e108bd0dbe4c48b890a0a2dc210bcb27164a085c51a8b23064e2b3c1b790f70f46424cafd8a8886df085c51a8327159e2c9459185df0c4e2c7ca9289c31cee2a2210bc21716462c942e2836f0ae2098c3b28acf0ff61fba3b2c8e525b603e21b7ca8906de2b3c1908263164618d45928369125d0dbe10b8a8911ca2c940da8b230b8a18f431a83232282444c3dc829b0eca270ca5c836f163d085e590880516422c8c2b98b1f0ffa2b3c2ef95eb1386085c14d8a8903b20c8c87f91408ffb2c8c5928b210bbe0c8402089c3100e15c42b987fc900f2c84402ce75151115d622d83d90ae91ff65078b1e8ff70c2c49747f58e0601f23f8cb45168613f449e87f115c22a4c194832724520c4c520916313991fc61858a930c6a0c7c15d8a2b29361e8c8ce47ed8a3a145c61347eb8bce5702177c2bb05dd004e009893e8387004c0e142238026088a3f4c01311fd0abe00982ae8e5f004c39747e5802620423c4c0130f111c2e009870a8dcf004c373429180260a42138c01304e1107e009841e8fc7004c53445838026160a3f0c0131171)) (q (ReplayFast.packedGroup 6 0x1b049ea400d801a0024683805308f22ecc0168d25073a342c24c857e805b015c029812f0012341c03983b30a5e14a4016869b009601b4026820f0d92323436089a4805b015c0048d0700a611e4097802d00e60ecc0188c19006614bc29686cf009a036c5f7807100961a5c33980eb020d012e0638072801b015c029802d0012341c03983b300623064019804b001a46a436380ad1982032c34087550186349402680c781b604aa061c0570a5614a42bd40ad80a604bc0048d0700e60ecc0188c190a56039c3d090eb041a030a006c05700a600b40188c190066012c29585290ede19d406480cb18ca3304006857b1a49015e029812f00e607c43d0810c80a701cc0048d07006230640258d15015a014c68d83ed28ca4f3c68580230736038c97e871d0e4e319439e86a91a1a310427d84c309d2015a056c0730062031c60c402d8012341c01680ac818f120c2428d21081e342a056c0091a0e01cc0158c8d00522f1403a83f10a5608841d986af06ed01d607083b3025e11e4675806c80e700246838bb30a5602b468a8073044211e431e857e80e701cc05680f71a2901ce687803118323104076807317de01d406340739882043c0378073178a0354004811b1a0d043e0878c650062306407680091a0e00cc025852f0a5a19c435b8117178a035403c811ba846346a08bc14b21b9043e0048d07015a34541da8d0f0262043c6208117178a00a4039812917de035c08d806c825300c460c80ed018d046e296852f006230640878c4101da045c5e28029006601cc33886c91a1e03340048d07015a34541da804b00c607c433f804d074e349208bc0091a0e02b468a8d1b08ea0fe4280410f8012341c0568d1508f252a2056c0ad18ca343c0048d0700623064019804b0a5e14b468d86f908f623bc97e8c41178a03ac01480730ce2031c3508bef021e00c460c8483022e3482063c0c700623064019852f0a5a47ba08bc031183212142118d0a815b02b468740e38a5a14ac2428380815b147406883a500a6226c25980091a0e00c460c847f090a342c87c86af26a1014e0048d07005b11ec68d4009801200b468a85290a5a0e84029835c80af1464690405386b6346c1ed84650a0100b667186491a4a08140298c650a5214b400483a306ba11941ad83db025e00b40188c1900662ecc2979241020e15fc62080eb00ae343c1ef8bc1178a19c4a00807517dd015e1dc80558c7e134a029c5290a5a00243248d2507460d74232835b07b604bc7f794a9178a0f7c6878d1b1152210a004c7190e221b3c8d48009072a01541d0839f074634546878d25009a036c0708bef28122f12026c031183214bc295812f14d6338cb0a8ca48013014c63287110d3e1c6436280311832002468a812f00ae02fc41e804d194a310408d8ce280af00b43868031183200cc0258057021a00c460c803300961c34016805703e2002468a812f0f42343c0048d15025e014c63287150d1a1c4438e802d015a342c07180df178a05bc62080f7a7f6346a056c52d0a560dfa004c52b00623064388871d0252342c016870d00a6319408b8c410d3e46a438c87550d8a00cc02580f700c2338c4228d25009a015c0fe81f7040232346528cc10352158c574828104c60a0c6808bef012200240564129890a398a026c52f0a52013406780c919822f14a288c15046206ec64640f7805a1c440298c65022e3104389873f0252119407b8bc51a3601ec632804b261250c468740f7805a1c440298c65022e04a423287130e7e012c0b88d210a3203da0b8c053005a31943888117188246a40bc812ba8122fba094d2cd1881045e34f8031183200cc297852d1a1a03b436c84850cde3484685807508462fba086c3ab1981038e386871900623064019804b0a5614a41d7943703e2015c06380d317de330491e85cd1a49030e6528ce303e63232029c7110d3e00b40188c190066012c297852d00a603ac078866f01863102029c0531a2a4c0c68d40c380ea2fbc0b5810d1a020b5c6714053805a1c4402980c31a41014e388869f006230642418052818700c460c80330a5e14b40b1816d18822fbc076812880a700c460c804b066a338c08882d71a0100c60258bb30a5e14b429480311a0e014c0618d2101de4d2423f81171a164b5c25284a11a2a0e84071835d0e321c4c362873f097a145c68783ad232618940f8883681c703bc0718052822f014c9a4847f01de00c4683852b0a52398c38f8713178e038e23292fc818705a4029cc650062341c295934908fe014c690849702fe06040ba84a31a2a2fbc6808c411a160e84061807506be1c3c34b93cd193e4f9c1318cc104823292029c05318ca14640718d1481ef12f423f800480a700c468380e31a2a0e84025852b269211fc0298d0b01ee0d7a029d34918ca045c06780d11982343c1d68052822f4d2425084a518ca012c5d9852f0a5218946468ce303fa1af40ce40e3a69200c46838bb30a5611fc248849d0936342c1cb835f0e4a1d543248d2503fe18946464031806233040718d0f01a6012c7e8811702ba05c40b9817518ca2fbc680873104d60dcc42441179fa234540188cc101c6343c069804b1882045c690816902fe06046328bef1a0214741b98c9e822f310408b8d0b01c6343c7e88d150a2e140c1d280311982034c025812b02fa2fbc03a91bd2692) (q (ReplayFast.packedGroup 6 0x5004a5b807582da01d202ac2eb005200c4064803727c64a6402a807502da02f41b1898b064629ec2838ebb067a030a03ad40100f2035403a4037a7c650042eb807901aa4d2407781272756036c01b8c85065a488c0134055805200c4a00807901aa015403ac6472c2e1fd4780405585d6032401493e300624a64a0085d700f203540b68055000a038403a810f0826033430280f680eb488c03a8240821f4f8c94c816d00aa0384a00810f0223105c3e584f6821f185c07bc0bd2be503865438d3f05b501560b693e300f2015431f845d01ad01560b6841327c650041e48425043e015206bc6050026071420540cd868e0d32064c02927c600c494c94010bae0354308861b0caa314469c85f71a3e0bac0b68165034235ec0648a43070e09f469f40c99af6195430d86110b762bac25884ab286e0cf4ad340b9985a312c67c4075a4460a0ca58403780d6131c372403180524f8c18c940100f205ac0c1817d065617dc018803724ce32cca58840b28e20156a0083c927c60c6403c842504aa01c43854037a8020f249f185d700f201d41f88413088a106491183d10952088c0138013025e040c02a4031a80205ac1e493e3063217dc2eb807901aa01f40978703230e01d42068413088a488c12384d300e21f2a014c0b9019a3b149018edf02420b4476381fd059a368c0648c5100520b8437a86f30d7206741988eeb00623bec0bf8e6101c24b9c25b8ef90b4a22d42248ef107463bf2018cec518a2140c28c81891df203bc25f86128053033490180b91d8a3b7c1688ec703fa0b346d180c9005200c41988eea8063048462882d71cc24eac0bf93490a6200c42328efb08fe3bcc77c80370a32157a066c0b902d605947758e61019a0b5c76f40cd81ee04b406b816d01723bec0b2816b1dbe39840198da300520474087848709063bcc77c8413286e1c0c77b81f11de203345bb410f9cc2038477540f781720594730816b1dd611fc76f82d701c3047408886a70dee432c17093a31daa03840878ecc81c707c41728ede81c307f41688ec6817302e454e8335017302e419d80b901c20b3416893ab08ca4f6408b80e329ca00ac01889db01ee04949a4847f0a623d4419c803707363dac9434031a75600c49a440f7829603849ec817f01720b44071802b29ca03dc08b82cd275611944ed8f77067204847b5819d0d721d04657947f1bd237d429890c4822f045ca7240e181720cec07089e5067213c462594e4822f07f416880e28173480c0b280f70172043e141824081ef03dc0b2810f067a02e655480b9016a053c92c9032821b04347dc410f867603da086cab51d3e0b6480b40f781ee539408682d513c9043607b920305a2038ca7281fd059a4f6408680e127564d2401889db024a0b8437786f10d8e1b0465092a7067213c411a88f0821b03b4a0840f796f63c4a071cf07029636e2070cd99029639ca06ec2d705c5036e30a84530a6502e605c8d98818f0ef4535409181da0b5c08e940f0121030e8008c4b205502e60a78e96816b36646e58da31bca312c6eb40ad8402001a03ad40127c6175c122840c80e30b14169400b80e2187430d86110b7616bc007864b26b24b4c005847d0dca13cc108820f05a60cec198828f00ea336c69c8657115a31fc64e824f046a4b8c5ed40758cae262c69c400b801e1844038864b25a64d6432a861d0b76169c32b83c900ea0ce4198833b02b202b423d81032a420b440268881036607c400587b10292104c207818a801716bc2dd828f0b4e548432b83db08ca474405c8cfd016a4d240ba847f0016031c69580c31315031e32b80c70742262c44d8c6a8017335c6018c9917ae31ec0058d34818f0e840638c630197049400340c78a32048c15692868187352c63785191aa502d605c8cfd0b5e16ec14786572bca2234531840f115a07e405a8c331a962fec5e68ccb07362d0205acccf192608d45e840ada5a616bc13093e3013e10b4217801f0a2a509203ac61d0b4e0b4c23d820f2be2013400e809f2a4101ce97192f108f901c626480710c3a169c00783c900e6111403a847908ee04bc202806d27c602b416990d7041a4d2405140ad825e01b404f801b003a4f8c2d782d10c920ce41988213045207ba051cc2d19f2301c66d8661197101d6039844500e216bc2d383c90826103c87c87a7013e11dc202407380e2169c03983af21f20e4c951952080e7169c6ff93e32a4211d4a7540718b5e32ac2d785a70992111c1e480b5085a11dc3cd4057932e4a74539404d8776111c036400f8ba60db49a191e1001e0eec223810500d9012e7e38e591d723ff43309028801f0db40258477215e174c9a19521020a040c0e491e105a20b3c02680990fb2009c1c5837901be03749f1847109f215c41e486430c3e096c2d7833f085e0c6c0c080050656426c5318053001e22bc28e8d1280a7334c28e8cd6801f003cb2492ab05f203a414d8794801f014c41892ab01d2003c4f5898713bd014e4758a0906160f1a026c5872c8d012e2e9836d268647841e4840522c203841dd81052c8d00c624e8524805b0094164400d87723772004c0091a0e01cc1d9852f0a52014c097847900ae00345e283f101c201d41bb806d191a028c1188a0f03764b24026400d8012341c029812f00e60ecc294800d1982039c3d090eb041a02b46528c8d0d92) (ReplayFast.packedGroup 6 0x1f94163847f051a0b240bf8a6705b60b840df82ad15fd06fe26b913901d218e40ec8f9f1f26386c6568201018a4acc9d580db0c4a1a5c34d85251eca1b0c38482b9046606fc62b830e855b179c8a086350f721dac89c80e903b239d42ad8379073a4eac23d82ac85c329ec53e8507150d0b6e14a828d059204d41858aaf1716179c8a086350f7a110c0ec913917050b261b181350616296a163c28d1dc638ec8038fd31f5209a41008363026a44e42878a130bb620c4aa442ad9d963e4c70d8fb31f6203141a1404d809a43c2124c249054f05a40d081a3269204549d5863f0c82280c10590aa8493180c19d816702ca05740b4833d051a1f540bf82a7110e44e407787d5055a141c41882491242256c48687bd0c62076422142ada3a624b44bf897d12c225e448c821b0b8a1784295863903b23b2c22184d90b410a9e0ae8655043e4ab430a868a854b3bac6f2814f20650a0e37f89830c410a0655f82679586099c3d182811221099e4888283229a424c133831b156618fc560872f14fe571c1908aab142e0a3e40e82c30dfd0a0e54f800510da1ed433b828195822f248ce929d14fe57a402242678bbe56d489d910b157a18cc54f82891556141c559406380d6018c5bf806c805b00b40134225844a388c1338e2c805b00b4a474205840a1424824412f825e01f213ec611100601f2137c5150c81097e80781511bb10976318882684ab0c6caf7424f8e6a1cdc84987a92439091e10082e4845318f484d41df96be0a1447b815128c237246cb8d8f03be36fa111c75b0865088623189d0843f1954288845b0c7e1f941eb8141027a1814161838b0fbe19049d5405980b23d0479f8f448413100c19f420594ba141452941ffa95203c4a29953f00f6058c9148d86806f00dc69c41fd806643a20fcc8eb001607e4283860283f3070c02288e90c4e239c6a186a2826f25fc4b98919125a189c15d90b48017002c0459572801725840e1895d11be022c2ef895f0c0607e443681371292190415484c90c7e0e44490920d0016010413f847283f3256446f895f0c4e177c3dc87b50cee472c1828c6d0612149c16985710ae6435c07c895a826f140c4ae91471219022e27c808b00762582045c03b026e0ba4293865711d6200c4aa860312320c9c47281f90faa11c431287670eda18f4896867b12fa25e49bb95010266022a0fcc03b123204dc32b832711ca1f5423886250c7a25f44bc94af038625ca0fbca491e3504de09b803b12fd07ce1bc85e4826f00ec475803b1232070c01d89730076189cb25892d12fa0aec4b282f10faa09fc09b89550c7e14942cd800a8077180c01d81f303ee18d40fc850703fa070c49286270d4624a20fec1f903ee180c0f981ff038649bc0fe804483ff070c30181f303ee07e42e881fd0a0e0aa44a681dd060a23942b7832725b657c43ea835501f245044b6896f12021ee20fec5070c6a189c916887110b21a8c3d18355212645cc17c859b12a107e60fb863503e600ec27c892111be07e4154888683f313e40fc86650f721ed43b18677064e48b43ea895923c213144ae41f98bbe25720fbc4f9121a180c0f9850703ee07e432b81c31222189c91688710f46242c849880322e60b1c869891283f300ec48241f780760c9c48241f3807624ac19388e909f2257c30181f30e5a1ee43ea85e703ee254c9038591122e1b6c0fc89770c7a17a42cf897a83f354044bd41f780760aa449541f3807624ac3c0891683cb0d5448b403b8c0613e40f2895f11d200ec0f9872d0f6a1bf4a52891683e707941b8403b83ca245c0f288e904320aec18f860309f2257c283917f0f6a1bf417b81330f721d8c36d82e9079200ec369800f101607cc3ea9501029507ce05e85ed029615cc3e68435213900ee2f483890c7a052c01d87d50656166c0f185432692565a0f2c60309f2079418f81eb0612237c39687b50cee070c32d41eb863e0aec31a834883cb180c17484f9121a141c46b80e1145a4a6c0ee87a31052424c2cd91731225077631985e2838b0c540e281030f1107162eb922304b209740e5809b013a079437241c3a41e003a0dec391140252320ddd5710fa906ce14e829f22b506b61e6856509a247c20d4cbdf0c0506766fb8e6482ff3eec7f382691c9505f61fa91a081c3035407041718ca6097a0b7c6530ef505ae01281c282970154845412b80524a3a094d1b70afd04962838704824700943fd411b840e1e5a08bc5a504b504461e58984808f095c023410f84ae193a086c5f903d503de30991be81df145417f40e3899e134403640e1920a245c18488d681ab035418595ca81ab26641868a84819b276418393fc81934b6c57b40c3956a043205cd453218501d60228307061a2c3a02ac05506160c1c5024055937a0c3458c40398bae00e201bcc510172336a014c02927c60c64018c03100524f8ca0085d700f20354064803700ea06240d080551dd63a7c83180c30a860cb40e59223213e235408887e908260332061c4451e0241641da881520bd015601493e30062032401b807503120684061929900aa398477d80bd00f20354a00898b01c242042228f011dee0ed428b8ef881c3038c76f85050a1230fa02ac0290062032401b80750312030c03c80d52802015474b904b01c2150c0f88091201903862228f0120860ed440a90468187))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c56e87d30f6a19dc94e891a81470c8c1b140a1865622ca049cadf064655c41b14089aa4a283c1a7836280ab2b74313866c803b007475b82931d75007600e907f090e41c200ec293248900360d1801d0c060cf419a800d0112195c32a838717620152044c21508ee007400680ef067a0cd438186450c92069c2db827f20b2414474f8fe5202e3dfc83280d3006604742f78092801b03bc2d2833b067a0cd400e812d001a0ee423b80e30c8a4c343248117083a02240d384170b6e0b0c13f809103f202841194089910e35ec02ac16d04921d4c69c4047a7f6066200ec335067604b404680ef0e060cf400e85a509660644044800d0772040c07186450c9205ac3d28117045e10740488047040e16dc9ba93e30145011e21a800505a6084c30e80a1226210144c18cb30ace103c052805506de011a052c0a5008e043c10289f30d7e05f2052c0cd2c96035431a90ba81434894256841526cd02462eb81cb043a096410983430ffa56aa046c477011a2ec2044c703067a007404482cf012257242dc81648123101c04f83cf07fa169c0b24089825a0cec19e801d0e06101c0ff90c322ca03bc00284b3032201c484f92fd01364d9c28184cf00da07c4324808916a2592c06a8635246643f2044c05520663a5c80680911dcd00c697e811f00e10076018953f067602840528fef08ee007423c92932802022400280ef066a063c9ef850303fa08c425981910a4229443ac86b102b6054c05a80c719660c9496d855303e22bcc0a7819720a23a7c7f28e4920b241941cf811d018a17bc2be419785d602441b18dfd04d63a120a7ce39202e4d5c7e74031866a1694018808d08ee107205acf970186299c50a408d8caa0852018c33b01de04b404684ff259a4bf46ee803101e60ef41d782d30236028c10a408d867611dc046815f00610236046930d0b4a02d40a1c64504b502d619d800501de0e1c0c7878d0206233c0a4808308564a042b58ad8811b0cec002847708f203bc25981910a06058c2908295054a02d49ef8759225a19dc071864929d2053c0be9353057e4d0c1038197068e106c046823702862cea1a3c0b313de26fc0928a08829f272494e865f233a26d40a791212c9509f630b864504f90d0e2d385bb04b10cde58c82bb15910c3e161822f09fd095627e84ff08b2115c2eb878907d108e66cd818c833f3cd428e902e826350642748730825f04b409740c78262031a059c9a3135a01144cf819f1342095405989ab0512269c070823922e502ce12a8999008a267c0cf89a10caa26b428183d321660a2409989a701c218c405989810dfe5694011832b058614c42ce4255808a267c0cf922b134108e636e830e833f26a44d68507135601144cf819f22aa0bec4cd81330ed609544ce8629243208e4318859b134d095622981c304de133414083792b7e269a022c9ad135618cc2848255134256f4438899d0c4e26a4022819f0386266a12ac47f11ae26ac2898255133e26b400283c313510c3e94d882b1351095618287dd01a908e64c085e1135643dc43086a30f46267c3189093134e1fac33590d304aa2662119c30f047237141198db2847308e411b8f66861f3dd47e982351bb5050e2f782351ef9017628482e0802f005c02e8519028500de01b88d881af2b1409f86e6804b009400e80d685ff3fdc4e28ffa85f318fc15342f7889a18ac0b842e58c7a048a171cba10b9e2cf40d6c4f903590b8618f94a521521dd200dc021003603fc0e042db8c7a25e216ac24b06010b26013840b071d0b1e32e865f0bfe18042c9887305e903961dd80e500d90ab65808dc4837b06f428e851b1cb10a9e28a93290716116c859823b8282004a0fac78b14c9076e2e5896e82ff08940bf41bf805238520ccc4770b4a06645d841bd9caa146472841698a3a146c2f7908282cf13fc04584fc80bb017479141658c8a069a0aec21909b60bd209ed5b32911025611186ba806f07e446d402381de068c19d863f0a2a26e40b287e1004605ac0ae84fd259e04f40a087de804705940d187e101de14544dc80370c7e0cec19e81a1012a081c0b580230bae09642dd85328047145419a81a301de4d9c0b284cb0c9226e401b863f0342008c3a492d509fa4dd4299402381de145431f801f00461f7a04ac63f066a0cec2cb81650c920cf40d187e1042603bc19a833b036a11fc0de82bf0ea605f40b581cb039e22b4186929d13d21eac140843f0daa56bc11d85730129059628a863f067603bc0d081a3095612a43118a3f27fe0b4a01bc5150c7e03bc4dc8575295200da0aec33508fe03bc19e90171d3e3f9408e820105ce1bbc34f88c71dd6058c4dc94a8806f0cd419e84fd006e13da077c33b269205940b3833d054e0a340df815d02d203bc3a9416982ba0a540b4934902ca059c19e82a7051a06fc4c5817d0c7e1f940ed878b14ce0c3496784ff115a1324a58944f08bd076e1b1936f06160c7c52e81351db20b547644169a69205940b3833d054e06fc0ae816906760a3414a822506c61f54859822503b60c7c52e81351d9e0b5477041db942604d47038ecf1dae3ba40fa81da849316bcaae41bf837e4d220edc0c503b60c1c36f8336837f05940b3833d054e0cec0ae824902d206840c8863f0fca0a3414a8109058e06fc7658e5d1da63804701820106c60c1c2ed41bf852a) (ReplayFast.packedGroup 6 0x3b62848633018e1a8a05ac60303320c7c31985090cd21ed433b816f001501de0cc831f0c66002c03b84310c7a180c28486690f6a19dc05a94b312dd02d618f86330a1219a43da86770f721d8c043922d1269021e2ef88f3086e15c405a407780ee021c3ea81992af65132043c65500160c64155808728e6095c97488010455021e00582ab0632426c195808680ef066418f82bb001601dc3ea9525018e03b408e91351285047615d8633089a315a076c0c70c660dac4a040c78c4e18a44a040778332002c18c9141289a0d5c3da81330cee140498c922d0f2213d202ec5290c4e05c2007c50b03b9002e0fc86030016003c4bd8e81122e25fc0cc821912f6177c3cc813310da0c7c87d82bb0f6e194c02e897724be12bc22592ad12bd017643687b90db61d8c01d87d506560c143db873b0dd6177c28486330ff21fdc31e81e300ba075447182df0be6047417386f500ee15c426f864b06f20ebc39c8543128a1d3c19f407786fa12ec15090f280bb17ac31e8dbb0ad225c42b88c6c80770f94a80877f0ae2171c4bb400f801607e401d8199001e0c248fa87a311821ea410c86031232031c15d863b05de1dcc066819b1012277201dc19903f2002c00785d104320c248fa87a311821ea430189730a52246409b82bb0c7605c417781330336112c95689dc801f0c248fa87a32126180ca4e886d1229002e0fc86030332003c00583090c4e0172005c00f033207e410c860312fe25ec4b885df1d0221b431587b9128a081c0998917063e00ec03b895f0016564a03bc7630db61b542fe821907c20cac3ea829b04ee0f9434a853b047900ee0cc81f9043218044bf800f12e218ac4a2897b1d02194c2fe85df0c0621b43dc87790fee1fe41038917026617ec2ff8077122e11fc07681670076564a076d349018501de0cc831f00ee180c43687b70e761bac3dc876303f23a042ef850903aa435c47182df0be6461407682e70dde1aac09c84d5078a059c0db8f7e801f180c101897f12f621b474081990ca617f40fc82190bbe1ee43bc886d0f6e1cec3dc87630e563a042ef85090ff21fdc29c85fb0bfe084c8a2848b091e2514344862d096612e425b83450e2e1abc1ae8977001e24e447984390aee19fa109c86d0f721dac28487f70a7211fc10986890d6e08cc25984b9096e1214357897729fe1e3c2ca82a1087a4bea119c86d0f7619e428485210a3e10f49ae421390da1eec33c87b70e761cdc28485fb15de12d439c8db50a420d1421e843b26ba1adc9058466840f1e6448b42038c0206640fc8603061218a4101850905c20f0c48a4203833207e418482190c06251c94d80cd0f4624ec8a688c123d20bd4abd896083f3180c47488e70f821efc4758bdf0bbe171443686330a1200dc3dc84370ec61d143e187d70be212e425b820280bb25cc02e828083b718a41278468835b283c4b841a58b8a076a0ccc603125a0146494892b00a224940fc80e90c62066449081a50f3e01520ccc19908ca19540d6891b040e20a431f86a4840f24ac21b85df0b8a1f443e785090e8a0bec3e187d70ec612e425b83750407080cabb41f980a224942ef8199241e18f42c0891b24fa10dc41485090c6602d641787c280a324ac3138051124202d4074828910c220a205ac051124219544958199016a15cc02a800b0a6e1f5473a8904834b0664490892900a2033449240519256141c31380510d45066648e8199105224ac314886112510666028891d125656f410f8920832f55c43a9416f82d648b44b7416baa4a10c450787d5069e25d20b2c6590a01056e41d80b282a73f4c0d2947b1bb5053e4e78f24823f086c19085e70c15044e896867709b9043e7f98e85090a3fea066d20f2162003a012c657062e0092063c97f128e18a439b92950c0503162a184d101c60cb42a640b58ae60312052c97d0c06024c26a865507a6029405582da814b25f4049865509aa180c1e980ab12f202942f485710c96542c0d3838d0c4602d2055c97f0ae602ac2f68493127603164349115051502ae2b985dd12320c644bf86270faa1d848ba81d9036a1d9c3b6876907aa0b4c37e867b0f0e24b43a982b90f9a086c3be931504f610f405540a592fa25fc313889112fa024c2f48655063225fc2e586270e3652e429f81b507aa01c449695710faa00e405291e3127502963d587630f4617a44bf85cb0a52098c2f0816f007217c41ee893a8127246418c897f0b9614a44b0922d0f561ea43b5873b012656bc0da83d505a62354038892d0c3a0b0cab887d5043617848ba83e112f224ec2eb87fc812725842b8857312f218f42f4927d0c96542c4aa888709660de4244405594ea2b7c56e8635014a2b5c3138adb15aa0314569805517be44d41df832301260d8c2ec87e280ab2b7456f8635014a2b5c3138adb15aa031456980c701d20a241df805510d9031e56e8adf0c6a029456b862715b62b542ef8573018e21841df40c788fe48b462a87ab27ba2c52062c5070d45029656f8add014a24c431e9217077e0de41c686af09662b6c56a85df17be1bec10b8ad308aa10a405ac2c303f5029656f80e9011226bc0748adf016a15c42c485871cea0d8c56a80a5077e028456f80e91cea0d8c19e833308061454089859c816b02d41df80a515a902d656f863515ba2a0456a84c9042e56f4a8c8ad2814b)) (q (ReplayFast.packedGroup 6 0x2d430189f5251a1e8c8499503173503468b880b4809b42bc0e491e1041e040c082822f009902d65d780e512f602d40688b1901ff18fc39740d1973203445c38125159103964bd8b9901a22e1c5648329163204945d7406380c60392068c21f016b2b245d780b516de03445c38b9901fe29bc1918607225e1ca414a40ff864e02d2068d1c9016b2dbc58c8baf063e02d459d8b990a124fdc5c385132b260f4c09982f314de02f42f68253044621dc23640b5800a2dbc58c8337175e0f6c05a8b5301a2198c5c340d196320c7c19b84e512f502d631d8509063e19a43dd86790f6e1cec37587b90ed6232446584b5016a451439c92350a3e2e8c085837901a20e6490b8ba9088247cc0eb82dc81cf022c19f40498672022c30e861701fe000c1608149010653e4199833d05320b3c082933f024617e40cd8153067a04142fc80e7086a0ccc16086170c96280c25984c91abe11e43a795e5000a01240be85030b8228620cdc61706660cf4325874f01a9048e19c808b067a0ccc14c840706ce11e4201810181aa50644c5815281ab55f4051c0d52c96048c05140038cc6188c95682c50202188c16283cd0c2e13bc9d58667059e12ac00141018672040430b84e90335050e185945906c60a041918b1081bb0ccca5e95e905821b4415b408b81ba06c40a1800b08a606a404584c9150211f41b3836d0c1245aa0d4c1430016037419e86030992087c54084ff2a8e06a20a1c0dd055203741998271036e115c0a141b7820206c419e816700f906c606e8333067a0acc15a80e303624d1413882fd020248c422b86172a1206dc03e84ff0b6a04448558421084a049c0c641b7803e1d920d8c0dd05660ad4071800b08a618fc540851504de1ecc255410186660c0a06ec33301ba13f410f83030015037606e800b06660bf408394bd2bd236da06ec3330c7e4eac06e863f043e0ccc19e872f020203ae28a89d081bb4eac2998107185a34e467c80eb01b906a628a940a824705f418488ac8183083416a400386720cf403e84fd0caa140416988d5284e14cc108806900c2000c0d881a9285603041f992810bae02f415b40c18a7a181406081232682162a001c21100060fec1fc85e90aa2162a0d4c339067a01f40d484fc8363207c2f682b6835355e416941a580e20b4c46a87ff033718742bf93ab06660cf416182210a2a01f20cbc483048d05be6d88dab0a2e36b20b5c03500663e8c0a88d9282cb20840b28841064221520b2c82106460c7443e415d8b8a172418c8a0882af030c533936f02730d8c5098a1b143e287409a9154826f0d8c094830b13d22854419412986c628ec0be815713290426418946281db42340b191e681af0c2486340ab8cd656ec8878216804b035c31f8024814b17940744093826a571c87782c68017002c41440779d0223a498c8087006d01763c18763212657ec48b890d0a0e0bea008c00b1052087c0cc800b1052246415d805d0ea601dc18c87d50c7e024c4b985d5141e10c4853857112f21874311931502520424008407780ee25fa02ec19912320aec005882912fe171402e89790a56177431c80a50ec602ac475965b04320bc4aaf929b04fe1e8c40e88c112c2059c0ae877307c2136462b893b0b1e25cc30789468157180c31f952512e6024c26a865508b60f6405540a58f5625fc916882b12e65494b25407785e223aa02ec00b0b3620a2005c05d001611fc052831900ee25cc32481cd0b0e150c03e925b02c901de052951280bb002c02e891701da25c4a928a0f086201dc3ea40ed80ba245c0cc897b2bf61ee43b5800b01da25dca5781ba81db002c0dd805d0332245c4bd95fb0f6e02d44a286030a1217a431e85530b8614a400583190e761ee43b1831f05761fe43fb86330462098c10d92c12afe0b9492b8311100e0a6414e829f0e0e1c3c062893911e60f042b885790c961a0c1bf84b302161232062c5d7256a488c04d8138816b14a417b4077869e25da02ec05d001601dc48a80b50352242205ac9152162099c31388610c0501de005831900ba18cc48385cf122a177c0cb910d0f721ed43b18677240a24241b2828b04cd01760058199063e01dc05a8357018a017449b816b12ba25bc31381b080bb06640058319063e18cc2ef910d0f721edc3da87630cee0d9402e922d12b1017622895cf00ba24d2062c75f226a177c31487f12b9e085a05ac0770332002c18c831f0c6602d43af85df221a17143dc8763023a0c7c0639134816b002c0cc8077063e18cc85880b5034a25744b786030c4e49a205ac19900160c6418f863308fe44343dc87b50dfa19dc05a80ed018a0acc19e82b50482038ca58813700f903160cc800b0c660c7c03b8319221a1ed433b80ed0dfa02d43dc85d7244604dc0e2922d0189009e2eb9223100a009a062c4cf0966066418f82bb0c6644343db86eb2b0a1eec33c873b08fe002c85888870c061f9c4ac845122ae4e5c3a3810b087603140f8924e826f1dac8588471245a04dc2aa81398206009a09bc7d505ca04440f9896c81db175c18c82ab24ee488c04d8103020a1f2c0138383043902d6005819902661df40dd40778332002c18c831f0c6601dc2eb80b50bbe44342e287b90f6a1d8c37e811d01da423427c81330efa1f5415592770e9a071404e81cb01c503b60768602823b074452b93411021) (ReplayFast.packedGroup 6 0x1bf433b802d105600bc03b829b2a960d8a03bc109137d00b6194832b063600b40178051137e0d1c4ca944d0266053485989e3246a1d144ea942f1395014614d830706c500be3ea829b11d100b635687b50cee1ee43b18635005e18fc0438051005a087c03b850711bd021e31f93730b8a0c2c3e2929d21ea26c430084530a2a1334a7780e8805f1ab43da867726e617143dc87630c6a002c18587c5253a43d491689b31362180403a8509005e03a431e920f010e0152017c5090d5a1edc37587b90ed618d473a81d90bca17bc01782de81fb0c1407e85df01fe0a6c1b190fb0217010450e40ff816618d435687b50dfa03fc1b48109a38e265207fc9b3078626fa07ec305166a057407280fb90561e8c46080fb02b6265a07dc29b04320bbc50f40e594120a6c53940dd8c5203949b940db82061f2a044ca5f148a12d4527405786520c4c90f8b13268a020c37391c906521f5400282051626487c041831304e248a416095f3016a06440b1833d02be03bc006941f01b6037427e83610112203421a838d0a461d643ab86772126042402b40dd862a52a206dc4ff158d02d6589921f0626472491480151b6e02d403280d901f6036c926807d09a609f408b40db8b7a16acb09933b08f613f2068cf5f1bdd033632a82f88193195415340458a2a011205ac31301b9006e32a801a8127186c06d408988ae044201cc5e9007101162cd81e0805b0c24516402591161e72004c02d004a002405a80450b462d542838a970112044c3da914122e603445234089801202245738a97004a141c182809322820abc5234093816a0094165875c8113002405a80890616250a044c009016a07ac54b4045805a114c31f825b0112011404a857109920094137860906f24c5c3c787690c061edc5b640458992114c0498044812b13245404093816a024c58283e3156d024e01280b50a0e45cc3da881b221e19dc916811e8113114c31f825b0992009405a8b1b04de18241bc9317159618e415d897d061604d416387ab0f461dac4608a8105ea15c42cc8556808b182498b402d800a009426a836f005a25f45b88025016a011404a886506160c3458d95e9140d011605a80250b96189c916823f0f462c6c8a68541052900b6002802509aa0dbc05a8009005a2cfc4a880450cfa024c396917315e20c6c98b863d04e9011605a830b061a2bc4af489e0805b009426a836f016a002499881dd0c4e0c14022800b128625bcaf482950652487c2b788e504ea04fc09d85ab039e190c0164045816a009499883050c4e0c2c1868045161a052c0448a82808b0094af494d5052a01144c98133181902560048b55167a03345d24025804a472406440258216009400480b501fe025459f8ae716aa18ec15d85a30a12527496082e10e46291ca9289d2812b03fc085800b01fa009415d80b5019207ac171865f10761e8c53888c10656025484691e7026605e417a82192ada281a04ac32b02160f4c289809481fb042c064800508aa03fc0128b0b15e22c6c09187a321261dd48a087d306360d8c1c48663212a4bcc07e4123816a472c942811f961a033456d40ff8192042c01280b50016052c1858b0b1636022458685cb0c4e4a84ab882788113022421880e8819302d40648123016a57a408f40c981fe2bec085802506520c9c18988e52692032207fc0ff05d24e845c440ff9712009415d810b16b618eca9a80fe8247048c57d410b8216002410f82a90fe1048e185895c8217087c57d8025016a2e241f1895c804b00945568009152e14448f382bd016a2b2c48a8a8d15060c2c2e787ef051e286a012c025155903fe00487f1016a472c9428b7d019a2cca012cab723922a0c05a8009152e002c551802509f2565428983d302662b2c284956b063610fc04ad095017a17b404a4025801255cc54b4009816a009400480ff089a12d4284863303b503fe085821f021603fc05a80090246054c1858025016a18a44ae92b91229054e01280b50c522bec541844f0c6a209a091c025016a0ca4af4872f0c5e56f408fc95d061a27b2085c025016a0024314810b01fe02d48e48af10616254207fc0b5001218a407f811f23922bc4a4e8aa2823f03fc00480b5004a18a4085cb5b089e1d2c41340ff8216002407f8915016a4ef401240ff801202d401292790f46424c07f811f0c6a4504ade8a58823f02d401292790f46453455680930a0e49b41658a8281ff0024193811f01fe2ab208fc025016a18d40f595bd15f5042e00480b524f21e8c8498511057a042c0f5914116160d8c8b980d08217119428882bd001202d493c87a31506047c50d832b02160ce4141410b804618fc40e833f000615d207fc025016a0024314844f04ba0342004c0b501fe57a458d897d00121ea4a98400982162dc422680ff063257a458d80b512fa0c2c004862902e22b2a085c0ff2bd22c6c05a897d06160c64314802315962594ac48a7081ff02d43148a0702162dc456580ff16360c2410c826d0f4623043b981332166574c5c440ff82162dc419480fe8217281c01280b508fe042c58d91c9052a0dbc5c4897d02660c3475e410b940e02d4314802504da03963d48737252903462cd9316804b02d4314860301a200145cd8025160a0c2c9d240d181ca298405a89f50ba218a4002863f1736166c55b8b9307de03443978b0481cb))) (q (q (ReplayFast.packedGroup 6 0x4b419e8191006200fc8588027003201ac0318af7061602845b98b8b026a4de43a882bf22f61df453940a186f20014423831f22fe049405d87b902da1dac146838d14b617945c1406380820c2c031406ba7fa01ac53d8a79150a2a1c598828080d702848a38b11163a48b403587aa81431ee4035c76b06f20afc1c680a506c500c601893fd001e0384b2591470f721dac15f81c306c601d4a5780e90b0603e2007caf714f629e4542800f150d00c60188af70082018e41587ad0d66055409a8a9b07862ac2020caaf159a27fc5524031860e0c2c1a34021808202ac0118005001a068c077833d00c610d40358021079a4234a2a4021825a0cf407781a30046003400280410156018c21a806b0052017405081070062048401083250a19028602681c5014101ae096815f295207fc076804d038a101c02e84f300d502ae011800d162615bc17e94a9027e0462031c023001a068c077812d00c6057ca5480ed009a071402e80a1a1ae0b4ca1384f31c41018e096810b0052063c207806325fa03b402681c500ba2204035d0d7284d018e014812d01e603d40388063217e046c02ec28d02ad01060118005001a068c077833d00820174a34875b070a4fbc0358389014228fca13811b08fa1074a54925d0052055a020c023000a00340d180ef025a0cf421e8437077e010400a80551522033406380ab2952085c25a8122818f00740b180d30246043c24280c68247515c82340d39d2e0bac73040cd8972228475b40ab815628fca1390e508f9031e81e901d060e1b5a020c437077e3a7c7f2905f090a17bc25a905520ca0104055d1810b06509202ec023000a0034077833d021603bc0b182ff20b23ac48109075032e41e200dc5130035014632a84eb0475006e00d805d0c7e0144023863680a3014419f81450199017e21a843b00b62e3434240518006207200dc2bd0016017427c8655086a001402380ab0e62006c00b80090666000c21d843d00b60b4c06393ab031257942758c15045a187c31e909b02d601440a8851b0a3a37c2028c05b1e2a017c260816e8037034c14c843500ba011c00280ab0e620af400584f9079a1954ac38009067e016c21d8051005a031c10086d705ce1bbc37a91a9023a190c6e6801b004e0a44230817702e637e40d9943b000246f401281bd07f2383a08ec5ef053210d43f681691eb502ae0558008818f4eac5b240ab80ba10d4002804700b60ce400b80d30662016418c8305057a13e421d81e9040222b40be81650536193441583630f46022c3498a1f1072294c25a844d0c5218ec15d91bb18ee1a1a045c3c321f6284202ec513034213e496692fd01ea511202bcaf5154e0c7452940418b4610dc10b403b89fe174c02140379296384200ac31b06760cf419386572bd2015c0118271001600141608b132be647240af8163295207d411284570012299c4f984ff05ca0a6c186861f0386204c4238ba68017002c00440118bd218f4904400b8022002c8e4831301160c9c3ea95e9052a0ca416095f3002a059c443816311f9004631f80e7002218fc0738023043e180c01d803706361ccc4ee850722aa04cca6440378bbe18fc07381990046087c301803b0082017409d88df0a0e56ec4dd803680bb087c301863f01ce066402e85df00761714198832b066600b405780ab012a0d942b888f3018e1cb43da8677245a24d464288070189031e3ea890d1cea434c4ad40ab8c0600ec055890d0fe61fc2055c5df0076171428395bb0156242408e80c710b1039e194872e807725fc301803b0016066410f802312be245c28391470f72048c195813b11d243ec18280e682770c640d8833e82471dac01d81990016245c15d80230faa089c182808b067e00b4057812321a625da091ce75295e15c40d6403b92fe0c9c3ea95e902461ee436d87630075048e8a08916807723a43ea81e50076245a090c3c907fe138a08fc31903a242c432c8417034a4d040134117902e3c92089cf690f263e52088c1110a2e2c0a088ce9b1f6a39147f086612025042e7fb905920423ac46258ef6821319141eb40fb802e13a495740e586560822043c5df154227f203bc20f0b1500fe2d69182805b00b4194807706362e7455d89f9007e2c2203bc32906560c6c2ef87db000a01dc04380b3136e32a44c640878b8a177c020836314fa0a6c31a87f32226168c2b8809480ef1f6c4fb8b072a922ae2016c32906560ccc18d8335066200b4008964b00ee2cd407285c501f501de7e58f19005e171403b80b3138220ec4cb40778b8a197c3d188c10f561d8c36a819500ee0d8c43e887b0bc21afc2f9843b237501de10c9129246d00be5048a73163a2b348e382730e0204245d6402d86520cac199831b005a00bc03b8087150a0d8c35687b90db6540407481098c7a1bb2043c5c9005e177c10c80871f963c6498f860b02424f1c426884f122e1e0c37a81950bea17cc879408781c20c1c356800b0faa087c3dc805d0db600ea03bc02f0bbe23a405989bf068e265431a86ad057651343dc92c10266053436d90b309c23c5c88193e326920b640ea819c805f177c2e2802f01661ab43dc87b50ec619dcac89373006e467432f922d00aa26c40e18074805f177c0208199061a2214132851b1e3100b62ef832906560c6c01680b30536042c1b1402d86520cac18d86ad0f6a) (ReplayFast.packedGroup 6 0x60018615255a005400c80030c22185c30a863d0c8a190c46a8013067e05dc01680af0ca201f4274814101e2072c853823121363e3c007934916be001401287af0706006c082806d017e0004018805b28ee00d401c403185ce00c437a40019bf213a45af828503be012ca3b851b000100c66fc93d1006214647868e0f1e361984735401ba69237e400a801900fa13a419f802d04620c6c7c78b5f0a02006c000947703be33f401a83630112170c01c86d71266053c043830b174d00e601c8f172366383201ac1df1f1e2d7c01a88530073146412f403599fa37e417386f527a200c428c8f1b022e28f440c8da880633efc7528ff10cc23932000cf8f00b603ec71388f905ce1b5c37786f51a9a46a40d981bd000246f2012c4e916f229342154013801e01f40da800526920ccc36880130472036415b80af214e093412192ad01e213b42748651081a0a1c098805906a205f41a981428027030427f84fd23c2040c23d89d10026061406c841f015e0ada009c1052b662f4c0e985d70085003e03e934906560cfc155800f09fe13f4acb91e10279003e03e93490069000e9a480150032000c195833f0026003c3258025082e00c401ac0bd047100c6195833f00260ac4155934909fe13f4acb810508f62264a2880310bf24c044068296804b003c32585a70c3a1954169803d09fa565c60a810508f617e430c401380fa1d3c92080078bee0852001d349002a000c003812f0bee01f49018417042a069c32484cf0586004c0128333065a4e4a012c4cf0c920cfc016809d0122038a009d2031f86314c5104007800e003e3338bb10caa105a003c00f0006001c3258dcd0026564c27f40138c9600549a4818709ce010419f802d015e027400985bb0c3a19545bf84fd020a036c062801f870601b2009c0152692061c2738041067e00b404e83f9289e0f6c32583e71c4e37e45af8231000a189400983f706820bb41d8801f003610ec27e8465020a01b40f8868322b630c437186f503ee0b9c1518e3104d23e8200fce271bf22d7c0898833003e1bd41738f2b029a3b7200fd15b1322053477a93d11ddd001e00a800f067e00b40578003000a060c023864b000e0b3c01e801f0082460c82e92b50c3609542308806803f01e41f383eb070e070434883d6800f006400a800f067e060c023864b1b9a15c49a48b5f005a0c6c001800505a601c412b83430c461834a0083e70072013c1ed83f90cb20fdc00b873100b6119410082e70dea007c012843d0876001c8ad40258d1e2d649fe85c306162be48fe401f9792007c57c8a8706162b3200fc43d0876438c003c007006a00cc73d400f80064d2400a8333030a003c6db8065247a47ec32580710ccd003e001801526920ccc0c28189001e092ca00824505a6109c30e8902801f02bc00a93490666003c2d3861d0caa00f427e86470085003e057801526920ccc0c484e7030a105c1eb800f08f6107a007c10709fa01a401f4003a692005400792d900fa192c23d8021076e13f4280865500760fe41eb80030049003e07880150032003c00f802127f651dc32583bb008217e4a3595470422041491c858b09fa195401c4041867e00b401285a716ad007e097807d259a007c19f817b005a01040578462808303c40d588cf0b1a169c07b401f87720cb4a0287a100921b42007c0150032007c007812f00fa4b3432484cf008206ac46795b32312079ca214041825e522a007c01f000a4d2400a802127f62d7c3258dcd0762003c32a84e907ae189402d83f7007608c401f833f01f605dc64787930dae017c6a693d7037a14641348fc0807f000c19681050a0100ee0168239067e36dc91e400f803e00649fd864b076237342b880f109da00840999349002a06ac0a488cf2b6613fc27e803b010250949c58619020a15742c1959900720f5c2e0850302f60a6415c800f01c2592c7b09146801f003c57b804101660a0431380d6803f03c400c801f004213b41a880510356052427f808117ea186200fc0f1000a4d2400a8019025e01f496685a50c92133c00f82c3085256ca00fc7af00f602048c4926b080e0cb419981e7086e030c06a880f1419006600a801f29aa039c00c402188e248fa00fc0150c2e18fc8fc8019865202d200ac335025a0cf401180ef0346003400280210062006432b95e9002a2c4c05c91c904e20b04851816302be1be4a54845707ae16ac3708897055a187c31e854b13e60c3411b8847174e3fa200cc12d0346008c00680190c7a160c3254019804603bc0d18021025a00340188019000a064400f8a3f00c601540358501007e0c2c2e2865f0f5a1accabd815480ab29e45428a870e8a037402a84f914ed018e0069427000a018c035c4f929524ab2031c33d0a02040c23d8af70322564c28982bf07a604cc0af953f0282018c3ad82230f6241740e4964b00ea01ac1b1830b025101ae191944d2c3e3a8a031caf71cfa10bc21b905d00aa592ca268136803f008c07781a3004204b4006803100321954002833d0322190c27b842901da0b3c9f78063003e508412b95930a260afc099815f026e07d40bf80e12c960c8c08840638346008401180ef025a003401880190caa190c27b8429058611c40fd403f951e2b343a28aa4806300c42c1820b213635dc16940318c9608a4a13401989fa11ec08184ff000a)) (q (ReplayFast.packedGroup 6 0x418c802d04a200040018005092a003431f83d7007a0ce418c802d00224b3c2538413001d00461ed92cf08ca18fc12d847f04c20fe49f18e2705a2062c0c282490946004c008898b1a6a23ec44d401398f633746318f4d019631ba008c0530326004447d851d19e202b46a34011972235646198d4a800f0034002863f07ae0004001800727ca0cc418c93e304a1001e011800580020cec9a4800d000600041988319030a4f8c002808d27ca0422002c00100064d24198818500520004001800d06620c649a4818527c6004419c846f0002192c31e815926922d7c18c8003030a4f8c0c482d1000a11ec32380bd0846363447c800703da2e148ad86f505ce27c46e9851d1ee2375411a8fcc80234d24321861f0caa4f94323803d09fa003e23d938a801b0b340004007863202cc1898319060a22b407f8a09132e27040ae883a80070004189800300020c6419c82cd01e204cc18280070c7e208c2ac83310ae20524ad98085010200349d581750a4a16bc124800f0f0a004c88c8010802717242e2834713ed003e33b800f105606ba008c5f12b1e17842ee86e8801f19dc358882b02aa05f469a85191a7900360788001059a001c31f855906620cec0754007800e000c9a4800106762d7c198831906720b441668005001a10d421d800f1f364abc0478b8f0bde05846b180d10c8606aca2884292909003e002843b00020cec19c92b1086a0cc49a4818d00062d7c16882cd01e2008411c924d285606ac0a488cf2b66010c23d806f0b4e2fd49a9898f07ae187c9f9863d037207b46fc868322b61a5c37a91bd05ce00dc28e8e36801b0004198833b2692001c0c6800316be0c6419c82d1059a03c4182800f004208e4926942b0356052446795b3038611ec67e806f0106263c6a2800d002600cc0b28e9a801b020c6a292ed2b66140c09983f3081e1054008853d03de2234456817d0cbe1afc0068138802711ec021938b17ea0f5c30f93f30c7a23e40dc81ed0cea39f48d490e3237a38d2007c005000e000c9a4800106762d7c198833905a23e6c0fe800f20423ac49578e27289641d47c582d7048e00ac25b90e2801f001c9a4800106620cec0c68005067203c428981492b660174041840f1a8a00440f7400780020cc419d934900060c640788133060a05e44e88005000e13aca058825086a104c05e801d02fa22b402b86bf01160d8a003c00106764d2419889d10caa001418c93e316be0ce416882cd07ae187c31e81592476001c00b8d8d00b604746ba82e70dea003c0598f05002614640a3907c802737ac11a8f88801f016c02c8eb505ae39bc0a38eae800f0014000831905a20c1421a8b79017a153c9768007001a20ac0be80fd010e00ba006c7ab0f461dac460800d001e492c9d68772801f03a41b194af162100368498a2b22820d8a003c0b30502001c35f83630116287a003c17d154a2b3428488ba800700040a288b50b4a45b49fd8b67001a0b4457983391f360ce41988649021235fc6a78c2d18fe33e466d8d39074600cc99280cf2385000600a8019000218fc003800f000649049d5864b0026006ca158afc80370ccc9d580f1034a0b3c2ac80ea80274eac920847f067e0cac31b817b02ee37340d584fd2816077c67e8f97166e275a001c013001e001c000863f002a006408284c908a602547a783b1003601ec0d580030c6e0cb419f401b9e9e0ec40728041066608441968dc700361f6c28a80a300b1006e23f801b20623cd40cf88f51135006e4c585150e61004e0078007000218fc00a801925b2192c1db8013020a11ec00f80e505320ccc108832d06020402009c63f25b2192c9d5801a801f001c000863f002a004c92093ab001e192c00dc01b0a2a152495482d2802718fc26480270129003e00380010c7e006492093ab259a192c034806700c221dc28a80c9008a0f2457e81ab21aa1012003c0010c7e005485980070c96004c012800f004e4eac967802914a9009e1dd810508a601cc2fc8040804b16e420b8025241a0c3c29240258b72105c2d885a927564b3c29992030052018403f81850b7e000c19983cb004d004e000863f002a42cc003864b00260cfc016801f259e006c2fb92030f8e151408f85330b6623b200fc33f005a18fc0828453020611ec02081c5038e0dec5f34013800218fc00a90b3000e192c10880130036041423d858501be480a00dd3ab26a20d2c5f34013876e152400992cf0349004e082847b009a3f0c901400f800218fc00a90b3000e192c00781152756049c229920d09fe004c00d801f10060b4c2d785bb2136009419f80c101be092c14b80b7013d009601681812472307403b401f802a000485980072756483427f81270c7e192c16782c3215e007c04d845e803f4b4c27f802d27c6043419f401b80824e2c200880d26020ccc10883d70bae43546bb83b100ca129c14b40138b06006c1648097015e007c401400f8002003c4168012803f000c9c5401b813202c441a400789922ec400340138002005431185a5012628fc22982d300c24d6496792390a8e480c1fe80a6801f000400a8515030e539c0548047025606fa001c02d268e0cfa000c01500324d2400186110c2e1854322864311aa01f4009833f005a02bc0e5800109fe13f42eb8105020611ec1178027119e0d440078043013a007a007c413065d) (q (ReplayFast.packedGroup 1 0xa40c2400580020014003833b063200b4001934909ce0622003c0050006000422992cf00520c64011802d0316127c0c24005800a008c0028003000e) (ReplayFast.packedGroup 0 0xb0012000c0038001063200b419d80052692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32692 : (runProg 6 (evenMask 217) (s32692,get4 s32692 0) p32692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h74 h78 h79 h90 h91 h96 h103 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s32692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4129 u91 91),(R Z7682 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R Z5183 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,Z6082,Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z6919,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4480,(R Z7844 u46 46),(R u65 Z212 65)⟩,⟨Z1160,(R Z5426 u91 91),Z1160,Z1160⟩,⟨Z2194,Z6338,Z2194,Z2194⟩,⟨Z3352,Z7224,Z3352,Z3352⟩⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R (R Z4782 u78 78) u126 126),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨Z1498,(R Z5566 u112 112),Z1498,Z1498⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6533,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3594,(R Z7400 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z750 79),(R Z5058 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5828 u120 120),Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6702,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3823,Z7536,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4195 u91 91),(R (R Z7719 u46 46) u92 92),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z5223,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2020 103),Z6202,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u121 Z2943 121),(R Z6967 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z4628,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1198,(R Z5476 u91 91),Z1198,Z1198⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨Z3424,Z7262,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z563 4),(R Z4818 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,Z5667,Z1568,Z1568⟩,⟨(R (R Z2477 u46 46) u64 64),Z6557,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3645,(R Z7430 u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5094 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1833 4),(R Z5856 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6774,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3868,(R Z7580 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4315 u91 91),Z7754,(R u4 Z143 4)⟩,⟨Z1101,Z5269,Z1101,Z1101⟩,⟨(R Z2053 u39 39),Z6253,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z3039 121),(R Z6997 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4696 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5497 u91 91) u126 126),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2266 u60 60),Z6453,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3489,(R Z7296 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z640 79),(R Z4862 u78 78),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1659,(R Z5764 u120 120),Z1659,Z1659⟩,⟨Z2582,Z6596,Z2582,Z2582⟩,⟨Z3727,Z7456,Z3727,Z3727⟩⟩,⟨⟨Z891,(R Z5114 u127 127),Z891,Z891⟩,⟨(R u53 Z1877 53),Z5982,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2753,(R Z6814 u46 46),Z2753,Z2753⟩,⟨(R Z3979 u78 78),Z7618,(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4389,Z7788,(R u68 Z168 68)⟩,⟨Z1128,(R (R Z5294 u112 112) u120 120),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z6306 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3183 u46 46),(R Z7184 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4761 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5543,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R Z2319 u46 46),Z6486,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3546,(R Z7350 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4882 u78 78) u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1743,(R Z5797 u112 112),Z1743,Z1743⟩,⟨Z2648,Z6654,Z2648,Z2648⟩,⟨Z3776,Z7486,Z3776,Z3776⟩⟩,⟨⟨Z947,(R Z5161 u120 120),Z947,Z947⟩,⟨(R Z1946 u46 46),Z6034,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6844 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R (R Z4021 u78 78) u112 112),Z7654,(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4143,(R Z7691 u92 92),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z5192 u126 126) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2004 103),Z6092,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2926 57),Z6933,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,Z4556,Z228,Z228⟩,⟨Z1167,(R Z5444 u91 91),Z1167,Z1167⟩,⟨Z2210,Z6354,Z2210,Z2210⟩,⟨Z3359,(R Z7238 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R Z4803 u78 78) u91 91),Z493,Z493⟩,⟨Z1509,(R (R Z5571 u112 112) u127 127),Z1509,Z1509⟩,⟨Z2407,Z6538,Z2407,Z2407⟩,⟨Z3603,(R Z7412 u92 92),Z3603,Z3603⟩⟩,⟨⟨(R u79 Z754 79),Z5064,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u103 Z1797 103),(R (R Z5834 u120 120) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2707 124),Z6721,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3829,Z7552,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4200,(R Z7724 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5228 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2024 103),Z6214,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2952 57),Z6977,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z281,(R Z4641 u126 126),Z281,Z281⟩,⟨Z1209,(R (R Z5481 u91 91) u112 112),Z1209,Z1209⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4822 u78 78) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5672,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6570,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3671,(R Z7435 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5098 u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R (R Z5864 u120 120) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6785,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3876,Z7588,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4355 u91 91) u120 120),Z7760,(R u4 Z147 4)⟩,⟨Z1113,(R Z5276 u127 127),Z1113,Z1113⟩,⟨(R (R Z2082 u112 112) u120 120),Z6270,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7005 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4713 u120 120) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2271 124),Z6462,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3500,Z7322,Z3500,Z3500⟩⟩,⟨⟨(R Z650 u78 78),(R Z4868 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5770 u112 112) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6610,Z2602,Z2602⟩,⟨Z3733,Z7463,Z3733,Z3733⟩⟩,⟨⟨(R u90 Z899 90),(R Z5134 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5994,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2757 53),Z6824,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z3984 u78 78),(R Z7627 u46 46),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4397,Z7797,(R u68 Z172 68)⟩,⟨Z1135,(R Z5302 u127 127),Z1135,Z1135⟩,⟨(R (R Z2159 u10 10) u46 46),Z6314,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R Z3234 u64 64),Z7193,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z384,(R (R Z4766 u78 78) u126 126),Z384,Z384⟩,⟨Z1447,(R Z5549 u126 126),Z1447,Z1447⟩,⟨Z2325,(R Z6500 u92 92),Z2325,Z2325⟩,⟨Z3574,Z7359,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨Z2661,Z6662,Z2661,Z2661⟩,⟨Z3787,Z7506,Z3787,Z3787⟩⟩,⟨⟨Z966,Z5166,Z966,Z966⟩,⟨Z1954,Z6050,Z1954,Z1954⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6865 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨(R Z4027 u78 78),Z7658,(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4169,(R Z7695 u92 92),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5213 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2009 103),Z6176,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2935 121),Z6940,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z250,(R Z4581 u126 126),Z250,Z250⟩,⟨Z1178,(R (R Z5453 u91 91) u127 127),Z1178,Z1178⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4807 u78 78) u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z5576 u127 127),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u79 Z2440 79),Z6546,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3632,Z7418,Z3632,Z3632⟩⟩,⟨⟨Z758,Z5068,Z758,Z758⟩,⟨(R u103 Z1808 103),(R (R Z5842 u112 112) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2724 53),(R Z6727 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3835,Z7568,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4233,Z7736,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z5233 u126 126),Z1076,Z1076⟩,⟨(R u103 Z2028 103),Z6224,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z3010 57),(R Z6984 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4660 u112 112) u120 120),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R u96 Z1216 96),(R (R Z5487 u91 91) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨Z3452,(R Z7279 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u68 Z590 68),(R Z4840 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5680 u112 112),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6580,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3689,(R Z7441 u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),Z5105,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z5903,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6790,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3880,Z7597,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4364 u91 91) u126 126),(R Z7772 u46 46),(R u4 Z155 4)⟩,⟨Z1117,(R Z5283 u126 126),Z1117,Z1117⟩,⟨(R u57 Z2095 57),(R Z6280 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7022,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4720 u120 120) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 (R u74 Z1331 74) 90),Z5523,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨(R u124 Z2284 124),Z6470,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3527,Z7333,Z3527,Z3527⟩⟩,⟨⟨Z666,(R (R Z4872 u78 78) u120 120),Z666,Z666⟩,⟨Z1706,(R Z5779 u120 120),Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z6618,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,(R Z7470 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u90 Z908 90),Z5151,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6004,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2762 53),(R Z6830 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z3995 u78 78),(R Z7641 u92 92),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4404,(R Z7823 u46 46),(R u1 Z176 1)⟩,⟨Z1150,(R (R Z5309 u120 120) u127 127),Z1150,Z1150⟩,⟨(R u74 Z2169 74),Z6322,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3319,Z7197,Z3319,Z3319⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4772 u78 78),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1470,(R Z5555 u120 120),Z1470,Z1470⟩,⟨Z2344,(R Z6512 u92 92),Z2344,Z2344⟩,⟨Z3582,(R Z7373 u46 46),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4892 u78 78) u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u66 66),(R (R Z5813 u120 120) u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2666,(R Z6676 u46 46),Z2666,Z2666⟩,⟨Z3794,(R Z7517 u92 92),Z3794,Z3794⟩⟩,⟨⟨Z970,(R Z5171 u127 127),Z970,Z970⟩,⟨Z1963,Z6062,Z1963,Z1963⟩,⟨(R Z2880 u64 64),Z6875,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨(R Z4032 u78 78),Z7664,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4181 u126 126),(R Z7702 u92 92),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z5217 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2013 103),Z6193,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u121 Z2939 121),Z6961,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z258,(R Z4607 u120 120),Z258,Z258⟩,⟨Z1182,(R (R Z5472 u91 91) u127 127),Z1182,Z1182⟩,⟨Z2223,Z6384,Z2223,Z2223⟩,⟨Z3386,Z7254,Z3386,Z3386⟩⟩,⟨⟨Z546,(R (R (R Z4812 u78 78) u91 91) u127 127),Z546,Z546⟩,⟨(R u96 (R u90 Z1537 90) 96),(R (R Z5582 u120 120) u126 126),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2461,Z6552,Z2461,Z2461⟩,⟨Z3639,Z7424,Z3639,Z3639⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5088 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u4 Z1825 4),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6760 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3847,Z7575,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4249 u127 127),Z7742,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z5252,Z1093,Z1093⟩,⟨Z2046,Z6242,Z2046,Z2046⟩,⟨(R u57 Z3014 57),(R (R Z6988 u46 46) u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R Z4672 u112 112) u127 127),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1235,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1235,Z1235⟩,⟨Z2249,(R Z6436 u46 46),Z2249,Z2249⟩,⟨Z3471,Z7284,Z3471,Z3471⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4847 u78 78) u126 126),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5698 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2560,(R Z6588 u46 46),Z2560,Z2560⟩,⟨Z3716,Z7448,Z3716,Z3716⟩⟩,⟨⟨(R Z885 u26 26),Z5109,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1862 68),Z5966,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),(R Z6802 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3884,(R Z7601 u46 46),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4373,(R Z7783 u46 46),(R u68 Z160 68)⟩,⟨Z1124,(R Z5288 u120 120),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z6298,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7028,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4756 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,Z5527,Z1349,Z1349⟩,⟨Z2310,(R Z6478 u46 46),Z2310,Z2310⟩,⟨Z3534,(R Z7343 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4877 u78 78),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨Z1734,Z5790,Z1734,Z1734⟩,⟨Z2635,Z6636,Z2635,Z2635⟩,⟨Z3759,(R Z7479 u46 46),Z3759,Z3759⟩⟩,⟨⟨Z935,Z5157,Z935,Z935⟩,⟨(R u117 Z1917 117),(R Z6014 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z6836 u92 92),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,⟨(R Z4012 u78 78),Z7647,(R Z4012 u78 78),(R Z4012 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4416 u126 126),(R Z7837 u46 46),(R u65 Z202 65)⟩,⟨Z1154,(R Z5422 u91 91),Z1154,Z1154⟩,⟨(R u74 Z2177 74),Z6330,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3337,Z7217,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4777 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,Z5561,Z1485,Z1485⟩,⟨Z2379,(R (R Z6520 u46 46) u92 92),Z2379,Z2379⟩,⟨Z3587,(R Z7388 u46 46),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4897 u78 78) u127 127),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5821 u112 112) u126 126),Z1765,Z1765⟩,⟨Z2678,(R Z6690 u46 46),Z2678,Z2678⟩,⟨Z3800,(R Z7527 u46 46),Z3800,Z3800⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5177 u112 112) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6070,Z1968,Z1968⟩,⟨(R Z2885 u64 64),Z6904,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨(R (R Z4043 u78 78) u126 126),Z7675,(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4133,(R Z7683 u46 46),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R Z5186 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z6923,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4493,Z7846,(R u65 Z218 65)⟩,⟨Z1161,(R (R Z5427 u91 91) u120 120),Z1161,Z1161⟩,⟨Z2196,Z6340,Z2196,Z2196⟩,⟨Z3353,Z7228,Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4783 u78 78) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1499,(R Z5567 u112 112),Z1499,Z1499⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,⟨Z3595,Z7403,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),Z5059,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u103 Z1792 103),(R Z5830 u126 126),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u124 Z2700 124),Z6704,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3826,Z7540,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4196 u91 91),(R Z7720 u92 92),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z5225,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2021 103),Z6206,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2944 121),Z6968,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z277 u66 66),Z4629,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1203 u32 32),(R (R Z5477 u91 91) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,(R Z6406 u92 92),Z2233,Z2233⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4819 u78 78) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,(R Z5668 u120 120),Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z6560,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3647,Z7431,Z3647,Z3647⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5095 u91 91) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1834 4),(R (R Z5858 u120 120) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6775 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3873,(R Z7582 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4316 u91 91),(R Z7755 u46 46),(R u4 Z144 4)⟩,⟨Z1103,(R Z5270 u112 112),Z1103,Z1103⟩,⟨(R Z2055 u39 39),Z6254,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6998,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4701 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5498 u91 91) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2267 u60 60),Z6454,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3491,Z7302,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4864 u78 78) u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1663 1),(R Z5766 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6602,Z2585,Z2585⟩,⟨Z3729,(R Z7457 u46 46),Z3729,Z3729⟩⟩,⟨⟨(R u90 Z892 90),Z5128,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u53 Z1879 53),(R Z5986 u92 92),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6819,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R Z3980 u78 78),(R Z7619 u46 46),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4392,(R Z7791 u46 46),(R u68 Z169 68)⟩,⟨Z1129,(R (R Z5296 u112 112) u126 126),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6308 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7189,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4762 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R Z5544 u112 112),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R Z2320 u46 46),(R Z6493 u92 92),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3547,Z7353,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4883 u78 78) u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1744,(R (R Z5798 u112 112) u120 120),Z1744,Z1744⟩,⟨Z2649,Z6656,Z2649,Z2649⟩,⟨Z3778,(R Z7490 u92 92),Z3778,Z3778⟩⟩,⟨⟨Z950,(R Z5163 u126 126),Z950,Z950⟩,⟨(R Z1948 u46 46),Z6042,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z6845,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7655,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4161 u112 112),(R Z7692 u92 92),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z5208 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2005 103),Z6094,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z242,(R Z4564 u112 112),Z242,Z242⟩,⟨Z1172,(R Z5445 u91 91),Z1172,Z1172⟩,⟨Z2212,(R Z6358 u92 92),Z2212,Z2212⟩,⟨Z3373,(R Z7242 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z503,(R (R Z4804 u78 78) u91 91),Z503,Z503⟩,⟨Z1510,Z5572,Z1510,Z1510⟩,⟨Z2413,Z6541,Z2413,Z2413⟩,⟨Z3606,Z7414,Z3606,Z3606⟩⟩,⟨⟨(R u79 Z755 79),Z5065,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u103 Z1802 103),(R (R Z5837 u126 126) u127 127),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2715 u120 120),Z6722,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3830,(R Z7553 u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4216,(R (R Z7727 u46 46) u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),Z5229,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2025 103),(R Z6218 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2954 57),(R Z6978 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4644 u126 126),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1210 96),(R Z5482 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨Z3441,(R Z7274 u46 46),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4824 u78 78) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5673 u112 112),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6572,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3675,(R Z7438 u92 92),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5100 u91 91) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R (R Z5865 u120 120) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6787,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3877,Z7591,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4356 u91 91) u120 120),(R Z7763 u46 46),(R u4 Z152 4)⟩,⟨Z1114,Z5277,Z1114,Z1114⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z7006,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4715 u120 120) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1319 90),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u124 Z2276 124),Z6464,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3501,Z7323,Z3501,Z3501⟩⟩,⟨⟨Z654,(R (R Z4869 u78 78) u112 112),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5772 u112 112) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u122 122),Z6612,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3735,(R Z7464 u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u90 Z901 90),(R Z5136 u126 126),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1903 117),Z5998,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z6825 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7633 u92 92),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4400,Z7803,(R u68 Z173 68)⟩,⟨Z1137,(R Z5303 u120 120),Z1137,Z1137⟩,⟨(R (R Z2162 u10 10) u46 46),Z6316,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R Z3235 u64 64),Z7194,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4767 u78 78) u127 127),Z387,Z387⟩,⟨Z1450,Z5551,Z1450,Z1450⟩,⟨Z2328,(R Z6502 u92 92),Z2328,Z2328⟩,⟨Z3575,(R Z7366 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1752,(R Z5806 u127 127),Z1752,Z1752⟩,⟨Z2662,Z6664,Z2662,Z2662⟩,⟨Z3789,(R Z7508 u46 46),Z3789,Z3789⟩⟩,⟨⟨(R Z967 u91 91),Z5167,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1959,Z6054,Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6869,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4028 u78 78),Z7661,(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4171,(R Z7699 u92 92),(R u65 Z24 65)⟩,⟨(R Z1018 u92 92),(R Z5214 u91 91),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2010 103),Z6182,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u121 Z2936 121),Z6941,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z251,(R Z4584 u126 126),Z251,Z251⟩,⟨Z1179,(R Z5465 u91 91),Z1179,Z1179⟩,⟨Z2220,Z6376,Z2220,Z2220⟩,⟨Z3382,Z7251,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4808 u78 78) u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5577 u120 120),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6548,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3633,(R Z7419 u46 46),Z3633,Z3633⟩⟩,⟨⟨Z771,(R Z5069 u120 120),Z771,Z771⟩,⟨Z1815,(R (R Z5843 u112 112) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6751,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3837,Z7569,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4239 u120 120),(R Z7737 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z5234 u127 127),Z1087,Z1087⟩,⟨(R u103 Z2029 103),Z6226,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z3011 57),(R Z6985 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4665 u112 112) u126 126),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1219 96),(R (R Z5488 u91 91) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨Z3456,Z7280,Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z4842 u78 78) u112 112),Z599,Z599⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5683 u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6582,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3691,(R Z7442 u92 92),Z3691,Z3691⟩⟩,⟨⟨Z859,Z5106,Z859,Z859⟩,⟨(R u68 Z1857 68),Z5914,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6797,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3881,Z7598,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4365 u91 91) u127 127),Z7773,(R u4 Z156 4)⟩,⟨Z1118,(R Z5284 u127 127),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z6284,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4732 u126 126) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),Z5524,(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R Z2290 u112 112),Z6472,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3530,Z7334,Z3530,Z3530⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),(R (R Z4874 u78 78) u126 126),(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1712,(R (R Z5784 u120 120) u126 126),Z1712,Z1712⟩,⟨Z2613,Z6620,Z2613,Z2613⟩,⟨Z3754,Z7474,Z3754,Z3754⟩⟩,⟨⟨(R Z913 u66 66),(R Z5153 u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6006,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2785 117),(R Z6833 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z3996 u78 78),Z7643,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4407 u120 120),(R Z7827 u46 46),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z5312 u126 126) u127 127),Z1151,Z1151⟩,⟨(R u74 Z2171 74),Z6326,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3321,(R Z7198 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4774 u78 78),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1471,(R Z5557 u126 126),Z1471,Z1471⟩,⟨Z2345,(R Z6514 u92 92),Z2345,Z2345⟩,⟨Z3583,(R Z7379 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4893 u78 78) u127 127),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u66 66),(R (R Z5816 u126 126) u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2667,Z6678,Z2667,Z2667⟩,⟨Z3795,(R (R Z7518 u46 46) u92 92),Z3795,Z3795⟩⟩,⟨⟨(R u4 Z973 4),(R Z5172 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1964,Z6064,Z1964,Z1964⟩,⟨(R Z2881 u64 64),(R Z6878 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨(R (R Z4035 u78 78) u120 120),(R Z7669 u46 46),(R (R Z4035 u78 78) u120 120),(R (R Z4035 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4184 u126 126),(R Z7703 u92 92),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5218 u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2014 103),Z6194,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u121 Z2940 121),Z6962,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z264,(R Z4613 u126 126),Z264,Z264⟩,⟨Z1186,(R Z5473 u91 91),Z1186,Z1186⟩,⟨Z2224,(R Z6386 u46 46),Z2224,Z2224⟩,⟨Z3388,Z7259,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z551 4),(R Z4814 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1553,(R (R Z5583 u120 120) u127 127),Z1553,Z1553⟩,⟨Z2463,(R Z6553 u46 46),Z2463,Z2463⟩,⟨Z3641,Z7426,Z3641,Z3641⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5090 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u4 Z1827 4),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6761,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3854,Z7576,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4251 u127 127),Z7745,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z5256 u126 126),Z1098,Z1098⟩,⟨Z2047,Z6246,Z2047,Z2047⟩,⟨(R u57 Z3015 57),Z6992,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u103 Z323 103),Z4673,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1248 57),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2263 u60 60),Z6438,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3472,(R Z7287 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4848 u78 78) u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5703 u120 120) u126 126),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2575,Z6590,Z2575,Z2575⟩,⟨Z3719,(R Z7449 u46 46),Z3719,Z3719⟩⟩,⟨⟨Z887,Z5110,Z887,Z887⟩,⟨(R u68 Z1863 68),Z5970,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z6803,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3885,Z7602,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4376,Z7784,(R u68 Z161 68)⟩,⟨Z1125,(R Z5290 u126 126),Z1125,Z1125⟩,⟨(R u121 Z2121 121),Z6300,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3180 u64 64),(R Z7031 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4758 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,(R Z5528 u120 120),Z1358,Z1358⟩,⟨Z2313,(R Z6480 u46 46),Z2313,Z2313⟩,⟨Z3540,(R Z7344 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R Z4878 u78 78),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨Z1735,(R Z5792 u120 120),Z1735,Z1735⟩,⟨Z2639,(R Z6638 u46 46),Z2639,Z2639⟩,⟨Z3761,Z7481,Z3761,Z3761⟩⟩,⟨⟨Z938,(R Z5158 u112 112),Z938,Z938⟩,⟨Z1924,(R Z6016 u46 46),Z1924,Z1924⟩,⟨Z2806,Z6839,Z2806,Z2806⟩,⟨(R Z4013 u78 78),(R Z7648 u46 46),(R Z4013 u78 78),(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4417 u127 127),(R Z7838 u46 46),(R u65 Z206 65)⟩,⟨Z1155,(R Z5423 u91 91),Z1155,Z1155⟩,⟨(R u74 Z2180 74),Z6332,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3339,Z7219,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1495,(R Z5562 u120 120),Z1495,Z1495⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6522 u92 92),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3589,(R Z7392 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1773,(R (R Z5822 u112 112) u127 127),Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z6692 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3801,Z7528,Z3801,Z3801⟩⟩,⟨⟨(R u4 Z982 4),(R Z5179 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1970,Z6072,Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z6910,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z4044 u78 78) u126 126),(R Z7678 u46 46),(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4136,Z7685,(R u1 Z10 1)⟩,⟨(R u4 Z990 4),(R (R Z5188 u120 120) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,(R Z6086 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z6928 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4499 u120 120),(R Z7849 u46 46),(R u65 Z219 65)⟩,⟨Z1162,(R (R Z5429 u91 91) u126 126),Z1162,Z1162⟩,⟨Z2198,Z6342,Z2198,Z2198⟩,⟨Z3355,(R Z7234 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R (R Z4799 u78 78) u91 91),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨Z1500,(R (R Z5568 u112 112) u120 120),Z1500,Z1500⟩,⟨Z2402,Z6536,Z2402,Z2402⟩,⟨Z3596,Z7405,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),Z5061,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1793,(R Z5831 u127 127),Z1793,Z1793⟩,⟨(R u124 Z2701 124),Z6716,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3827,Z7541,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4197,(R Z7721 u92 92),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5226,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6972,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z4632,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R Z1207 u32 32),(R (R Z5479 u91 91) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,Z6409,Z2235,Z2235⟩,⟨Z3427,Z7269,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z566 4),(R Z4820 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5670 u126 126),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2479 u64 64),Z6561,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3649,Z7432,Z3649,Z3649⟩⟩,⟨⟨Z811,(R Z5096 u91 91),Z811,Z811⟩,⟨(R u4 Z1836 4),(R (R Z5859 u120 120) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6781,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3874,(R (R Z7584 u46 46) u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4340 u91 91),Z7756,(R u4 Z145 4)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R u103 Z2057 103),Z6256,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7003,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4705 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5499 u91 91) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2268 u60 60),Z6456,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3495,(R Z7303 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z644,(R (R Z4866 u78 78) u126 126),Z644,Z644⟩,⟨(R u1 Z1672 1),(R Z5767 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,Z6606,Z2598,Z2598⟩,⟨Z3730,Z7458,Z3730,Z3730⟩⟩,⟨⟨(R u90 Z895 90),Z5129,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1888 53),Z5989,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),Z6820,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R Z3981 u78 78),Z7620,(R Z3981 u78 78),(R Z3981 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4393 u112 112),(R Z7792 u46 46),(R u68 Z170 68)⟩,⟨Z1131,(R (R Z5297 u112 112) u127 127),Z1131,Z1131⟩,⟨Z2136,Z6309,Z2136,Z2136⟩,⟨(R Z3232 u64 64),Z7190,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4763 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5546,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2321,(R Z6494 u92 92),Z2321,Z2321⟩,⟨Z3548,Z7357,Z3548,Z3548⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4884 u78 78) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1746,(R (R Z5800 u112 112) u126 126),Z1746,Z1746⟩,⟨Z2658,(R Z6658 u46 46),Z2658,Z2658⟩,⟨Z3780,Z7492,Z3780,Z3780⟩⟩,⟨⟨Z956,(R Z5164 u127 127),Z956,Z956⟩,⟨(R Z1949 u46 46),Z6044,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R Z6852 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7656 u46 46),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4167,(R (R Z7693 u46 46) u92 92),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z5210 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2007 103),Z6172,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2928 57),(R Z6935 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z248,Z4569,Z248,Z248⟩,⟨Z1176,(R (R Z5450 u91 91) u120 120),Z1176,Z1176⟩,⟨Z2214,Z6361,Z2214,Z2214⟩,⟨Z3375,(R Z7243 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4805 u78 78) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1520,(R Z5573 u120 120),Z1520,Z1520⟩,⟨(R (R Z2423 u15 15) u39 39),Z6544,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z756 79),(R Z5066 u112 112),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u103 Z1803 103),(R (R Z5839 u112 112) u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2721 53),Z6725,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3831,(R Z7561 u46 46),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4220,Z7733,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z5230,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2026 103),(R Z6220 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2972 u26 26) u60 60),Z6979,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4653 u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1211,(R (R Z5484 u91 91) u120 120),Z1211,Z1211⟩,⟨Z2239,Z6416,Z2239,Z2239⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4825 u78 78) u127 127),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u79 Z1593 79),(R Z5678 u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6574,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3677,(R Z7439 u92 92),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5101 u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R (R Z5868 u126 126) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6788,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3878,Z7592,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4361 u91 91) u126 126),(R Z7764 u46 46),(R u4 Z153 4)⟩,⟨Z1115,(R Z5278 u112 112),Z1115,Z1115⟩,⟨(R u57 Z2086 57),Z6274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7013,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4716 u120 120) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u124 Z2278 124),Z6466,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3503,(R Z7328 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z655,(R Z4870 u78 78),Z655,Z655⟩,⟨(R u65 Z1698 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R Z6614 u46 46),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3737,Z7468,Z3737,Z3737⟩⟩,⟨⟨Z903,Z5149,Z903,Z903⟩,⟨(R u117 Z1905 117),Z6000,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),Z6826,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7638 u92 92),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z4401,Z7806,(R u68 (R Z174 u66 66) 68)⟩,⟨Z1138,(R Z5306 u127 127),Z1138,Z1138⟩,⟨Z2163,Z6318,Z2163,Z2163⟩,⟨Z3237,Z7195,Z3237,Z3237⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4769 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5552 u112 112),Z1461,Z1461⟩,⟨Z2330,(R Z6506 u92 92),Z2330,Z2330⟩,⟨Z3579,Z7367,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z740 79),(R Z4889 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1755,(R Z5807 u120 120),Z1755,Z1755⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3792,Z7509,Z3792,Z3792⟩⟩,⟨⟨(R Z968 u91 91),(R Z5168 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1961,(R Z6058 u92 92),Z1961,Z1961⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6870 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,⟨(R Z4029 u78 78),Z7662,(R Z4029 u78 78),(R Z4029 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4173 u120 120),(R Z7700 u92 92),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5215 u91 91) u112 112),Z1023,Z1023⟩,⟨(R u103 Z2011 103),Z6186,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u121 Z2937 121),(R Z6942 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z254,(R Z4588 u127 127),Z254,Z254⟩,⟨Z1180,(R (R Z5466 u91 91) u112 112),Z1180,Z1180⟩,⟨Z2221,Z6378,Z2221,Z2221⟩,⟨Z3384,Z7252,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1528 96),(R Z5579 u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6549,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3635,Z7421,Z3635,Z3635⟩⟩,⟨⟨Z773,(R Z5071 u126 126),Z773,Z773⟩,⟨Z1818,(R (R Z5845 u112 112) u126 126),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6755,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3841,Z7572,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4240 u120 120),Z7738,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨(R u57 Z3012 57),(R Z6986 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z4668 u112 112) u126 126),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1222 96),(R (R Z5489 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2243,Z6430,Z2243,Z2243⟩,⟨Z3469,Z7281,Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4843 u78 78),Z609,Z609⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5689 u112 112) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6584,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3707,Z7444,Z3707,Z3707⟩⟩,⟨⟨Z864,Z5107,Z864,Z864⟩,⟨(R u68 Z1859 68),Z5954,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6798,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3882,Z7599,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4367 u91 91) u127 127),(R Z7778 u46 46),(R u4 Z157 4)⟩,⟨Z1121,(R Z5285 u112 112),Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6286,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7024,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4751 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1346,(R Z5525 u112 112),Z1346,Z1346⟩,⟨Z2295,Z6474,Z2295,Z2295⟩,⟨Z3531,(R Z7339 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R (R Z675 u10 10) u46 46),(R (R Z4875 u78 78) u127 127),(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨Z1726,(R (R Z5785 u120 120) u127 127),Z1726,Z1726⟩,⟨Z2623,Z6622,Z2623,Z2623⟩,⟨Z3756,(R Z7475 u46 46),Z3756,Z3756⟩⟩,⟨⟨Z917,(R Z5155 u126 126),Z917,Z917⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6010,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2786 117),(R Z6834 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z4003 u78 78),Z7645,(R Z4003 u78 78),(R Z4003 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4408 u120 120),(R Z7833 u46 46),(R u1 Z186 1)⟩,⟨Z1152,(R Z5419 u91 91),Z1152,Z1152⟩,⟨Z2173,Z6328,Z2173,Z2173⟩,⟨Z3327,Z7199,Z3327,Z3327⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4775 u78 78),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1472,(R Z5558 u127 127),Z1472,Z1472⟩,⟨Z2346,(R Z6516 u92 92),Z2346,Z2346⟩,⟨Z3585,Z7383,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4894 u78 78) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u66 66),(R Z5817 u112 112),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2670,Z6680,Z2670,Z2670⟩,⟨Z3797,Z7522,Z3797,Z3797⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5174 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,Z6066,Z1965,Z1965⟩,⟨(R Z2883 u64 64),(R Z6879 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨(R (R Z4036 u78 78) u120 120),Z7673,(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4185 u127 127),(R (R Z7714 u46 46) u92 92),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),(R (R Z5220 u91 91) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2016 103),Z6196,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u121 Z2941 121),Z6965,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z270,(R Z4616 u126 126),Z270,Z270⟩,⟨Z1189,(R (R Z5474 u91 91) u112 112),Z1189,Z1189⟩,⟨Z2225,(R Z6388 u46 46),Z2225,Z2225⟩,⟨Z3390,Z7260,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z554 4),(R Z4816 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R (R Z5586 u126 126) u127 127),Z1564,Z1564⟩,⟨Z2472,(R Z6554 u46 46),Z2472,Z2472⟩,⟨Z3642,Z7428,Z3642,Z3642⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5092 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6767,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3861,(R Z7578 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4252 u127 127),(R Z7750 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R Z5257 u127 127),Z1099,Z1099⟩,⟨Z2050,(R Z6250 u92 92),Z2050,Z2050⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6995,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4679 u120 120),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u57 Z1253 57),(R Z5494 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2264,Z6442,Z2264,Z2264⟩,⟨Z3473,Z7290,Z3473,Z3473⟩⟩,⟨⟨(R u79 Z638 79),(R Z4860 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5704 u120 120) u127 127),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,⟨Z3725,Z7450,Z3725,Z3725⟩⟩,⟨⟨(R Z888 u26 26),(R Z5111 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1864 68),Z5974,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z6809,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3886,Z7603,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4384,Z7785,(R u68 Z162 68)⟩,⟨Z1126,(R Z5291 u127 127),Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7177 u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4759 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,(R Z5530 u126 126),Z1363,Z1363⟩,⟨(R Z2316 u46 46),Z6482,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3543,(R Z7347 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4879 u78 78) u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1736,(R Z5794 u126 126),Z1736,Z1736⟩,⟨Z2645,Z6642,Z2645,Z2645⟩,⟨Z3762,(R Z7483 u46 46),Z3762,Z3762⟩⟩,⟨⟨Z940,Z5159,Z940,Z940⟩,⟨Z1925,Z6018,Z1925,Z1925⟩,⟨(R u53 Z2807 53),Z6842,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4016 u78 78),Z7649,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4419 u127 127),Z7840,(R u65 Z207 65)⟩,⟨Z1156,(R (R Z5424 u91 91) u112 112),Z1156,Z1156⟩,⟨(R Z2183 u122 122),(R Z6334 u46 46),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3341,Z7221,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4779 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1496,(R Z5564 u126 126),Z1496,Z1496⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6524 u92 92),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3591,(R Z7393 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1787 u39 39),(R Z5824 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2691 u60 60),(R Z6694 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3806,Z7529,Z3806,Z3806⟩⟩,⟨⟨(R u4 Z984 4),(R Z5181 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z6074,Z1971,Z1971⟩,⟨(R u57 Z2916 57),(R Z6913 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7679,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4141,(R Z7688 u92 92),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R (R Z5189 u120 120) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,(R Z6088 u46 46),Z1976,Z1976⟩,⟨(R u57 Z2922 57),Z6929,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z225,(R Z4505 u126 126),Z225,Z225⟩,⟨Z1165,(R (R Z5430 u91 91) u127 127),Z1165,Z1165⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3357,Z7235,Z3357,Z3357⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R Z4801 u78 78) u91 91),(R (R u74 (R Z488 u66 66) 74) u78 78),(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨Z1508,(R (R Z5570 u112 112) u126 126),Z1508,Z1508⟩,⟨Z2404,Z6537,Z2404,Z2404⟩,⟨Z3601,(R Z7407 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z753 79),Z5063,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u103 Z1796 103),(R (R Z5833 u120 120) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2706 124),Z6719,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3828,(R Z7542 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4199,(R (R Z7723 u46 46) u92 92),(R (R u65 Z34 65) u66 66)⟩,⟨(R u117 Z1064 117),Z5227,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2023 103),Z6212,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4636 u120 120),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5480 u91 91) u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,Z6410,Z2236,Z2236⟩,⟨Z3428,Z7272,Z3428,Z3428⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4821 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u96 Z1581 96),(R Z5671 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6562,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,(R Z7434 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5097 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R Z5862 u126 126) u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R Z6782 u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3875,(R Z7586 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4349 u91 91),(R Z7759 u46 46),(R u4 Z146 4)⟩,⟨Z1108,(R Z5273 u120 120),Z1108,Z1108⟩,⟨(R u103 Z2060 103),Z6262,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3086 124),Z7004,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4708 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z5502 u91 91) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2270,Z6460,Z2270,Z2270⟩,⟨Z3498,(R Z7316 u46 46),Z3498,Z3498⟩⟩,⟨⟨Z645,(R (R Z4867 u78 78) u127 127),Z645,Z645⟩,⟨(R u65 Z1689 65),(R Z5768 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6608,Z2599,Z2599⟩,⟨Z3732,Z7462,Z3732,Z3732⟩⟩,⟨⟨Z897,Z5132,Z897,Z897⟩,⟨(R u53 Z1891 53),Z5990,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R Z3983 u78 78),Z7624,(R Z3983 u78 78),(R Z3983 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4396 u112 112),Z7794,(R u68 Z171 68)⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨(R (R Z2158 u10 10) u46 46),Z6310,(R (R Z2158 u10 10) u46 46),(R (R Z2158 u10 10) u46 46)⟩,⟨(R Z3233 u64 64),(R Z7191 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4764 u78 78) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5547 u120 120),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨Z2322,(R Z6496 u92 92),Z2322,Z2322⟩,⟨Z3550,(R Z7358 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1749,(R (R Z5801 u112 112) u127 127),Z1749,Z1749⟩,⟨Z2660,(R Z6660 u46 46),Z2660,Z2660⟩,⟨Z3786,Z7503,Z3786,Z3786⟩⟩,⟨⟨(R Z964 u91 91),(R Z5165 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1950 u46 46),Z6046,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2821 53),Z6853,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4025 u78 78),Z7657,(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4168,(R Z7694 u92 92),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5212 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2008 103),Z6174,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2929 57),Z6938,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z249,(R Z4576 u120 120),Z249,Z249⟩,⟨Z1177,(R (R Z5452 u91 91) u126 126),Z1177,Z1177⟩,⟨Z2215,Z6370,Z2215,Z2215⟩,⟨Z3378,(R (R Z7244 u46 46) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1522 u26 26) u32 32),(R Z5575 u126 126),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u103 Z2438 103),Z6545,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3620,Z7417,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),Z5067,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1805,(R (R Z5841 u112 112) u126 126),Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z6726,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3833,(R Z7567 u92 92),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,Z4224,Z7735,Z88⟩,⟨Z1070,(R Z5231 u120 120),Z1070,Z1070⟩,⟨(R u103 Z2027 103),Z6222,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2999,Z6980,Z2999,Z2999⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4657 u112 112) u120 120),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1213 96),(R (R Z5486 u91 91) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨Z3451,Z7278,Z3451,Z3451⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R Z4839 u78 78),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R u96 Z1634 96),(R Z5679 u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6578,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3679,(R (R Z7440 u46 46) u92 92),Z3679,Z3679⟩⟩,⟨⟨(R u65 Z851 65),Z5103,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R Z6789 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3879,(R Z7593 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4363 u91 91) u126 126),Z7766,(R u4 Z154 4)⟩,⟨Z1116,Z5279,Z1116,Z1116⟩,⟨(R u57 Z2089 57),(R Z6278 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4719 u120 120) u127 127),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5522,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u124 Z2282 124),Z6468,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3505,Z7329,Z3505,Z3505⟩⟩,⟨⟨Z660,(R Z4871 u78 78),Z660,Z660⟩,⟨(R u65 Z1700 65),(R Z5775 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u122 122),(R Z6616 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3739,Z7469,Z3739,Z3739⟩⟩,⟨⟨(R u90 Z905 90),(R Z5150 u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1907 117),Z6002,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z6829 u92 92),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3993 u78 78),(R (R Z7639 u46 46) u92 92),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨Z175,Z4403,Z7810,Z175⟩,⟨Z1146,(R (R Z5308 u120 120) u126 126),Z1146,Z1146⟩,⟨(R u74 Z2166 74),Z6320,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3317,Z7196,Z3317,Z3317⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4770 u78 78),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1469,Z5554,Z1469,Z1469⟩,⟨Z2342,(R Z6510 u92 92),Z2342,Z2342⟩,⟨Z3581,Z7371,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4890 u78 78) u120 120),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1760 u66 66),(R (R Z5812 u120 120) u126 126),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2665,(R Z6674 u46 46),Z2665,Z2665⟩,⟨Z3793,Z7510,Z3793,Z3793⟩⟩,⟨⟨(R Z969 u91 91),(R Z5170 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1962,Z6061,Z1962,Z1962⟩,⟨Z2878,(R Z6874 u46 46),Z2878,Z2878⟩,⟨(R Z4031 u78 78),(R Z7663 u46 46),(R Z4031 u78 78),(R Z4031 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4175 u120 120),(R (R Z7701 u46 46) u92 92),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z5216 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2012 103),(R Z6190 u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u121 Z2938 121),Z6944,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z257,(R Z4596 u112 112),Z257,Z257⟩,⟨Z1181,(R (R Z5469 u91 91) u120 120),Z1181,Z1181⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨Z3385,(R Z7253 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u90 Z1531 90),(R Z5580 u127 127),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2459,Z6550,Z2459,Z2459⟩,⟨Z3637,(R Z7423 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5072 u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R (R Z5846 u112 112) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6759,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3843,(R Z7574 u46 46),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4248 u126 126),Z7739,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5249,Z1090,Z1090⟩,⟨Z2044,Z6238,Z2044,Z2044⟩,⟨(R u57 Z3013 57),(R Z6987 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4671 u112 112) u127 127),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1231 u120 120),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2247,(R Z6434 u46 46),Z2247,Z2247⟩,⟨Z3470,(R Z7283 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z619,(R (R Z4845 u78 78) u120 120),Z619,Z619⟩,⟨(R u96 Z1646 96),(R (R Z5692 u112 112) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6586 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3710,Z7447,Z3710,Z3710⟩⟩,⟨⟨Z871,(R Z5108 u112 112),Z871,Z871⟩,⟨(R u68 Z1860 68),Z5962,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6800,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3883,Z7600,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4368 u91 91) u127 127),Z7782,(R u4 Z158 4)⟩,⟨Z1123,Z5286,Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6294,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4753 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨Z2308,Z6476,Z2308,Z2308⟩,⟨Z3533,Z7340,Z3533,Z3533⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4876 u78 78) u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1729,(R Z5789 u112 112),Z1729,Z1729⟩,⟨Z2634,Z6634,Z2634,Z2634⟩,⟨Z3758,Z7476,Z3758,Z3758⟩⟩,⟨⟨Z926,(R Z5156 u127 127),Z926,Z926⟩,⟨(R u117 Z1914 117),Z6012,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),(R (R Z6835 u46 46) u92 92),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R Z4004 u78 78),Z7646,(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4413 u126 126),Z7835,(R u1 Z193 1)⟩,⟨Z1153,(R Z5421 u91 91),Z1153,Z1153⟩,⟨(R u74 Z2175 74),Z6329,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z3331,Z7212,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),(R Z4776 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1473,(R Z5559 u112 112),Z1473,Z1473⟩,⟨Z2347,(R (R Z6518 u46 46) u92 92),Z2347,Z2347⟩,⟨Z3586,(R Z7384 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4896 u78 78) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1764 u66 66),(R (R Z5819 u112 112) u120 120),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2673,Z6682,Z2673,Z2673⟩,⟨Z3799,Z7525,Z3799,Z3799⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5176 u112 112) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,Z6068,Z1966,Z1966⟩,⟨(R Z2884 u64 64),Z6902,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨(R (R Z4041 u78 78) u126 126),(R Z7674 u46 46),(R (R Z4041 u78 78) u126 126),(R (R Z4041 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4187 u127 127),(R Z7718 u92 92),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R (R Z5221 u91 91) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2018 103),Z6200,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u121 Z2942 121),Z6966,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4624 u112 112),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1192,(R Z5475 u91 91),Z1192,Z1192⟩,⟨Z2228,Z6394,Z2228,Z2228⟩,⟨Z3422,(R Z7261 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z555 4),(R Z4817 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,Z5666,Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6556 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3644,Z7429,Z3644,Z3644⟩⟩,⟨⟨(R Z784 u32 32),(R Z5093 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),(R Z5853 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z6768 u92 92),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3866,(R Z7579 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4313 u91 91),Z7751,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5268,Z1100,Z1100⟩,⟨(R Z2052 u39 39),(R Z6252 u92 92),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6996,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z334,(R Z4693 u120 120),Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z5495 u91 91) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2265 u60 60),(R Z6450 u92 92),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3488,Z7295,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4861 u78 78) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R Z5757 u120 120),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2581,Z6594,Z2581,Z2581⟩,⟨Z3726,Z7455,Z3726,Z3726⟩⟩,⟨⟨(R Z890 u26 26),(R Z5113 u126 126),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6813,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3977 u78 78),Z7609,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4388,(R Z7787 u46 46),(R u68 Z163 68)⟩,⟨Z1127,(R Z5292 u112 112),Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6304,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7179,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4760 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1367,(R Z5531 u127 127),Z1367,Z1367⟩,⟨(R Z2318 u46 46),Z6484,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3545,(R (R Z7349 u46 46) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4881 u78 78) u126 126),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1738,(R Z5796 u112 112),Z1738,Z1738⟩,⟨Z2646,Z6646,Z2646,Z2646⟩,⟨Z3763,(R Z7484 u46 46),Z3763,Z3763⟩⟩,⟨⟨Z941,Z5160,Z941,Z941⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6843,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R Z4020 u78 78),Z7650,(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4420 u127 127),(R Z7843 u46 46),(R u65 Z208 65)⟩,⟨Z1158,(R Z5425 u91 91),Z1158,Z1158⟩,⟨Z2189,(R Z6336 u46 46),Z2189,Z2189⟩,⟨Z3351,(R Z7223 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4780 u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1497,(R Z5565 u127 127),Z1497,Z1497⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6526 u92 92),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3593,Z7399,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u39 39),(R Z5827 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2692 u60 60),(R Z6696 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3809,(R Z7535 u46 46),Z3809,Z3809⟩⟩,⟨⟨(R u4 Z986 4),(R Z5182 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z6078,Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z6914,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4124,Z7680,Z4124,Z4124⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32692 ok32692)
